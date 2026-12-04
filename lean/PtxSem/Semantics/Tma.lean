module

public import PtxSem.Semantics.Float

@[expose] public section

/-! TMA tensor maps (`CUtensorMap`): a tiled tensor in global memory, the box a tensor copy moves,
and the box's swizzled layout in shared memory. A map is given by the binding: its 128-byte
encoding is NVIDIA's and opaque. -/

namespace PtxSem.Semantics

/-- Shared-memory swizzle: within spans of 256, 512 or 1024 bytes, the 16-byte chunk index is XORed
with the 128-byte line index mod 2, 4 or 8 (the ISA's tables, 16-byte atomicity). -/
inductive Swizzle | none | b32 | b64 | b128
  deriving Repr, DecidableEq

namespace Swizzle

/-- The widest box row the mode allows, in bytes (`none`: no limit). -/
def bytes : Swizzle → Nat
  | .none => 0 | .b32 => 32 | .b64 => 64 | .b128 => 128

/-- Alignment of a box in shared memory: the span the pattern repeats over (the ISA's tables), or
128 bytes without swizzle (the CUDA programming guide). -/
def align : Swizzle → Nat
  | .none => 128 | .b32 => 256 | .b64 => 512 | .b128 => 1024

/-- Where byte `a` of a box lands: address bits [4, 4+k) are XORed with bits [7, 7+k). -/
def apply : Swizzle → Nat → Nat
  | .none, a => a
  | .b32, a => a ^^^ ((a >>> 7 &&& 1) <<< 4)
  | .b64, a => a ^^^ ((a >>> 7 &&& 3) <<< 4)
  | .b128, a => a ^^^ ((a >>> 7 &&& 7) <<< 4)

end Swizzle

/-- A tiled tensor map. Dimensions are listed innermost first; dimension 0 is contiguous. -/
structure TensorMap where
  base    : Addr
  elem    : Width
  dims    : List Nat
  /-- byte strides of dimensions 1, 2, … -/
  strides : List Nat
  box     : List Nat
  swizzle : Swizzle
  deriving Repr, DecidableEq

namespace TensorMap
variable {𝕜 : Type}

/-- The CUDA driver's requirements on a tiled map that the semantics relies on (`cuTensorMapEncodeTiled`, CUDA's
`cuda.h`): rank 1–5, a box of positive sizes whose rows are a multiple of 16 bytes and fit the swizzle; each stride a
multiple of 16 bytes below 2^40 that includes the dimensions before it (`globalStrides[0] = globalDim[0] ·
elementSize + padding[0]`, `globalStrides[i] = globalStrides[i-1] · (globalDim[i] + padding[i])`): no two of its
elements at one address. -/
def wellFormed (m : TensorMap) : Bool :=
  let row := m.box.headD 0 * m.elem.bytes
  -- (each stride's least: the bytes of the dimensions before it)
  let least := (m.dims.headD 0 * m.elem.bytes) :: (m.strides.zip (m.dims.drop 1)).map fun (s, d) => s * d
  1 ≤ m.dims.length && m.dims.length ≤ 5 && m.box.length == m.dims.length &&
    m.strides.length + 1 == m.dims.length && m.box.all (0 < ·) && row % 16 == 0 &&
    (m.swizzle == .none || row ≤ m.swizzle.bytes) &&
    m.strides.all (fun s => s % 16 == 0 && s < 2 ^ 40) && (m.strides.zip least).all fun (s, b) => b ≤ s

def boxElems (m : TensorMap) : Nat := m.box.foldl (· * ·) 1

def boxBytes (m : TensorMap) : Nat := m.boxElems * m.elem.bytes

/-- A 2D tensor map with box `[b0, 1]` widened to `[b0, 4]` for `tile::gather4` (PTX ISA §9.7.9.25.5.1):
4 independent rows gathered into one contiguous 4-row shared-memory tile. -/
def gather4Map (m : TensorMap) : TensorMap :=
  match m.box with
  | [b0, _] => { m with box := [b0, 4] }
  | _ => m

def wellFormedGather4 (m : TensorMap) : Bool :=
  m.wellFormed && m.dims.length == 2 && match m.box with | [_, 1] => true | _ => false

def gather4Elems (m : TensorMap) : Nat := 4 * m.boxElems

def gather4Bytes (m : TensorMap) : Nat := 4 * m.boxBytes

/-- Box element `i` (row-major, dimension 0 fastest) as offsets per dimension. -/
def unflatten (m : TensorMap) (i : Nat) : List Nat :=
  (m.box.foldl (fun (acc, r) b => (acc ++ [r % b], r / b)) ([], i)).1

/-- The global address of the element at coordinates `c`, or `none` outside the tensor. -/
def gaddr? (m : TensorMap) (c : List Int) : Option Addr :=
  if c.length = m.dims.length ∧ (c.zip m.dims).all (fun (x, d) => 0 ≤ x ∧ x < d) then
    some (m.base + (c.headD 0).toNat * m.elem.bytes +
      ((c.drop 1).zip m.strides).foldl (fun a (x, s) => a + x.toNat * s) 0)
  else none

/-- Element `i` of the box at `xs`: its global address (`none` outside the tensor) and its swizzled
shared address in the box at `s`. -/
def place (m : TensorMap) (xs : List Int) (s : Addr) (i : Nat) : Option Addr × Addr :=
  (m.gaddr? ((xs.zip (m.unflatten i)).map fun (x, o) => x + o), m.swizzle.apply (s + i * m.elem.bytes))

/-- Element `i` of a `tile::gather4` load at `xs = [c0, r0, r1, r2, r3]`: row `i / box[0]` takes
coordinate `xs[1 + row]`, column `xs[0] + i % box[0]`, placed into shared memory as a 4-row tile. -/
def placeGather4 (m : TensorMap) (xs : List Int) (s : Addr) (i : Nat) : Option Addr × Addr :=
  let b0 := m.box.headD 1
  let col := i % b0
  let row := i / b0
  (m.gaddr? [xs.headD 0 + col, xs[1 + row]?.getD 0], m.swizzle.apply (s + i * m.elem.bytes))

/-- Load the box at `xs` from global `g` into shared `sm` at `dst`: elements outside the tensor are
0; an unwritten element stays unwritten. -/
def load (m : TensorMap) (xs : List Int) (dst : Addr) (g sm : Mem 𝕜) : Mem 𝕜 :=
  (List.range m.boxElems).foldl (init := sm) fun sm i =>
    let (ga, sa) := m.place xs dst i
    match ga.map (g.load · m.elem) with
    | some (some v) => sm.store sa m.elem v
    | some none => sm.clear sa m.elem.bytes
    | none => sm.store sa m.elem (.int 0)

/-- Load 4 gathered rows (`tile::gather4`) at `xs = [c0, r0, r1, r2, r3]` from global `g` into shared `sm`. -/
def loadGather4 (m : TensorMap) (xs : List Int) (dst : Addr) (g sm : Mem 𝕜) : Mem 𝕜 :=
  (List.range m.gather4Elems).foldl (init := sm) fun sm i =>
    let (ga, sa) := m.placeGather4 xs dst i
    match ga.map (g.load · m.elem) with
    | some (some v) => sm.store sa m.elem v
    | some none => sm.clear sa m.elem.bytes
    | none => sm.store sa m.elem (.int 0)

/-- Store the box at `xs` from shared `sm` at `src` into global `g`: elements outside the tensor
are not written; an unwritten element leaves its destination unwritten. -/
def store (m : TensorMap) (xs : List Int) (src : Addr) (sm g : Mem 𝕜) : Mem 𝕜 :=
  (List.range m.boxElems).foldl (init := g) fun g i =>
    let (ga, sa) := m.place xs src i
    match ga with
    | some a =>
      match sm.load sa m.elem with
      | some v => g.store a m.elem v
      | none => g.clear a m.elem.bytes
    | none => g

/-- Add the box at `xs` from shared `sm` at `src` into global `g` (`cp.reduce.async.bulk.tensor….add`):
each element inside the tensor the sum of the two, integers modulo `2^w`, floats of one format
exactly (`FP.add`); an element unwritten, or of another kind than its destination, leaves the
destination unwritten. -/
def reduceAdd [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (m : TensorMap) (xs : List Int) (src : Addr) (sm g : Mem 𝕜) : Mem 𝕜 :=
  (List.range m.boxElems).foldl (init := g) fun g i =>
    let (ga, sa) := m.place xs src i
    match ga with
    | some a =>
      let sum : Option (Val 𝕜) := match g.load a m.elem, sm.load sa m.elem with
        | some (.int x), some (.int y) => some (.int ((x + y) % 2 ^ m.elem.bits))
        | some (.num f x), some (.num f' y) => if f = f' then (FP.add x y).map (.num f) else none
        | _, _ => none
      match sum with
      | some v => g.store a m.elem v
      | none => g.clear a m.elem.bytes
    | none => g

end TensorMap

end PtxSem.Semantics
