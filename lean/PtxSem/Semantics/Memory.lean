module

public import Mathlib.Order.WithBot
public import Std.Data.HashMap.Lemmas
public import Spec.Numerics.FloatFormat
public import PtxSem.Semantics.Types

@[expose] public section

/-! Values and element-granular memory. Integer data is an integer, float data is an exact value
(`⊥` = `-inf`, `⊤` = `+inf`) with its format (the spec library's `FloatFormat`), and two half-width values can be packed into one word. Memory is an
abstract array from addresses to cells: only `empty`, `rd` and `wr` see its representation, and
their laws (`rd_empty`, `rd_wr_eq`, `rd_wr_ne`) are all that reasoning about it needs. Reading (`load`)
is over any `MemRead`, cells by address, of which `Mem` is one. -/

namespace PtxSem.Semantics

/-- Byte address within one state space. -/
abbrev Addr := Nat

open Spec.Numerics (FloatFormat)

/-- IEEE binary64. -/
def _root_.Spec.Numerics.FloatFormat.fp64 : FloatFormat := ⟨11, 52, 1023, .ieee⟩

/-- The width of a register holding one code of format `F` (`1 + ebits + mbits` bits), where a
register has that width. -/
def _root_.Spec.Numerics.FloatFormat.regWidth? (F : FloatFormat) : Option Width :=
  match 1 + F.ebits + F.mbits with
  | 8 => some .w8 | 16 => some .w16 | 32 => some .w32 | 64 => some .w64 | _ => none

/-- A float's exact value: `-inf` (`⊥`), a real, or `+inf` (`⊤`); NaN has none. -/
abbrev ExtReal (𝕜 : Type) := WithBot (WithTop 𝕜)

/-- The real of a finite value; none for `±inf`. -/
def ExtReal.toReal? {𝕜 : Type} (x : ExtReal 𝕜) : Option 𝕜 :=
  match (x : Option (Option 𝕜)) with
  | some (some y) => some y
  | _ => none

@[simp] theorem ExtReal.toReal?_coe {𝕜 : Type} (y : 𝕜) : ExtReal.toReal? ((y : 𝕜) : ExtReal 𝕜) = some y := rfl
@[simp] theorem ExtReal.toReal?_bot {𝕜 : Type} : ExtReal.toReal? (⊥ : ExtReal 𝕜) = none := rfl
@[simp] theorem ExtReal.toReal?_top {𝕜 : Type} : ExtReal.toReal? (⊤ : ExtReal 𝕜) = none := rfl

/-- `f` on a finite value; an infinity stays. -/
def ExtReal.map {𝕜 : Type} (f : 𝕜 → 𝕜) (x : ExtReal 𝕜) : ExtReal 𝕜 := WithBot.map (WithTop.map f) x

@[simp] theorem ExtReal.map_coe {𝕜 : Type} (f : 𝕜 → 𝕜) (y : 𝕜) :
    ExtReal.map f ((y : 𝕜) : ExtReal 𝕜) = ((f y : 𝕜) : ExtReal 𝕜) := rfl
@[simp] theorem ExtReal.map_bot {𝕜 : Type} (f : 𝕜 → 𝕜) : ExtReal.map f ⊥ = ⊥ := rfl
@[simp] theorem ExtReal.map_top {𝕜 : Type} (f : 𝕜 → 𝕜) : ExtReal.map f ⊤ = ⊤ := rfl

theorem ExtReal.coe_injective {𝕜 : Type} : Function.Injective (fun y : 𝕜 => ((y : 𝕜) : ExtReal 𝕜)) :=
  fun _ _ h => WithTop.coe_injective (WithBot.coe_injective h)

theorem ExtReal.toReal?_eq_some {𝕜 : Type} {x : ExtReal 𝕜} {y : 𝕜} :
    x.toReal? = some y ↔ x = ((y : 𝕜) : ExtReal 𝕜) :=
  match x with
  | none => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some none => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some (some _) => ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- The content of a register or memory element. -/
inductive Val (𝕜 : Type) where
  /-- integer data: the unsigned representative in `[0, 2^w)` of its width -/
  | int (z : ℤ)
  /-- floating-point data of format `f`, read exactly (f32 values of ideal arithmetic need not be
  representable in it) -/
  | num (f : FloatFormat) (v : ExtReal 𝕜)
  /-- two half-width values packed into one word (`f16x2`, `bf16x2`, …) -/
  | pair (lo hi : Val 𝕜)
  deriving DecidableEq

/-- Half `hi` of a packed value with `w`-wide halves: a `pair` component, or `w` bits of an
integer; `none` for a single float. -/
def Val.half {𝕜 : Type} (w : Width) (hi : Bool) : Val 𝕜 → Option (Val 𝕜)
  | .pair lo h => some (if hi then h else lo)
  | .int z => some (.int (if hi then z / 2 ^ w.bits % 2 ^ w.bits else z % 2 ^ w.bits))
  | .num _ _ => none

/-- Part `k` of the `2^d` parts of a value of pairs `d` deep: the value itself at depth 0 (part 0),
else part `k` within the half holding it. -/
def Val.partAt {𝕜 : Type} : Nat → Nat → Val 𝕜 → Option (Val 𝕜)
  | 0, k, v => if k = 0 then some v else none
  | d + 1, k, .pair lo hi => if k < 2 ^ d then partAt d k lo else partAt d (k - 2 ^ d) hi
  | _ + 1, _, _ => none

/-- Little-endian `w`-wide integer slice `k` of a `c`-wide value (`2^d` parts of width `w`):
descends into `.pair` halves and extracts little-endian `w`-bit slices from `.int` cells;
`none` for floats. -/
def Val.intSliceAt {𝕜 : Type} : Nat → Width → Width → Nat → Val 𝕜 → Option (Val 𝕜)
  | 0, _, _, k, .int z => if k = 0 then some (.int z) else none
  | d + 1, c, w, k, .pair lo hi =>
    match c.half? with
    | some h => if k < 2 ^ d then intSliceAt d h w k lo else intSliceAt d h w (k - 2 ^ d) hi
    | none => none
  | _ + 1, c, w, k, .int z =>
    if k * w.bits < c.bits then
      some (.int ((z % (2 ^ c.bits : ℤ)) / (2 ^ (k * w.bits) : ℤ) % (2 ^ w.bits : ℤ)))
    else none
  | _, _, _, _, _ => none

/-- One memory element: its width and its value. -/
structure Cell (𝕜 : Type) where
  w : Width
  v : Val 𝕜
  deriving DecidableEq

/-- A memory to read: the cell starting at each address. The semantics' `Mem` is one; anything
that gives cells by address (a kernel's composed final memory) can be another. -/
class MemRead (μ : Type) (𝕜 : outParam Type) where
  rd : μ → Addr → Option (Cell 𝕜)

namespace MemRead
variable {μ 𝕜 : Type} [MemRead μ 𝕜]

/-- The value of the cell starting at `a`, if it has width `w`. -/
def cellAt? (m : μ) (a : Addr) (w : Width) : Option (Val 𝕜) :=
  match rd m a with
  | some c => if c.w = w then some c.v else none
  | none => none

/-- `[a, a + n)` made only of zero cells (each an integer 0 lying inside it). -/
def zeroAt (m : μ) (a n : Addr) : Bool := go (n + 1) 0
where
  /-- From offset `k` on, with `fuel` cells at most (each is at least a byte). -/
  go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, k =>
      if n ≤ k then true
      else match rd m (a + k) with
        | some ⟨cw, .int 0⟩ => k + cw.bytes ≤ n && go fuel (k + cw.bytes)
        | _ => false

/-- A `w`-wide value at `a` of narrower cells: its two halves, each a cell or, `fuel` times further,
made of its own halves the same way, as a `pair` (a 64-bit load of four 16-bit cells, a pair of
pairs). -/
def loadParts (m : μ) : Nat → Addr → Width → Option (Val 𝕜)
  | 0, _, _ => none
  | fuel + 1, a, w => do
    let h ← w.half?
    let part (b : Addr) : Option (Val 𝕜) := cellAt? m b h <|> loadParts m fuel b h
    pure (.pair (← part a) (← part (a + h.bytes)))

/-- Load a `w`-wide value at `a`: the cell of that width; 0 where the bytes are all zero cells
(zero is zero at every width, as a masked copy's fill; integer halves make an integer); two
adjacent half-width cells as a `pair`; the part at `a` of a wider cell of pairs (a half of a
double-width `pair` cell, a quarter of a pair of pairs), the narrowest holding it, aligned to its
width; or, of narrower cells, its halves each loaded so, as a pair of pairs (`loadParts`: a vector
load of 16-bit elements, each its own cell). Anything else is `none`: unwritten or reinterpreted
memory (UB). -/
def load (m : μ) (a : Addr) (w : Width) : Option (Val 𝕜) :=
  (cellAt? m a w) <|>
  (if zeroAt m a w.bytes then some (.int 0) else none) <|>
  (do let h ← w.half?
      let lo ← cellAt? m a h
      let hi ← cellAt? m (a + h.bytes) h
      pure (.pair lo hi)) <|>
  (w.wider.findSome? fun (d, c) =>
    if a % c.bytes % w.bytes = 0 then
      (cellAt? m (a - a % c.bytes) c).bind fun v =>
        Val.partAt d (a % c.bytes / w.bytes) v <|> Val.intSliceAt d c w (a % c.bytes / w.bytes) v
    else none) <|>
  loadParts m 4 a w

/-- The integer at `a`, if a `w`-wide integer is stored there. -/
def intAt? (m : μ) (a : Addr) (w : Width) : Option ℤ :=
  match load m a w with
  | some (.int z) => some z
  | _ => none

end MemRead

/-- Memory of one state space: an array from addresses to cells, each cell keyed by its start
address; `none` = never written. -/
structure Mem (𝕜 : Type) where
  /-- the representation (a hash map, so that a read does not walk every earlier write): only
  `empty`, `rd` and `wr` use it -/
  cells : Std.HashMap Addr (Cell 𝕜)

namespace Mem
variable {𝕜 : Type}

/-- Nothing written. -/
def empty : Mem 𝕜 := ⟨{}⟩

/-- The cell starting at `a`. -/
def rd (m : Mem 𝕜) (a : Addr) : Option (Cell 𝕜) := m.cells[a]?

/-- `m` with the cell starting at `a` replaced by `c`. -/
def wr (m : Mem 𝕜) (a : Addr) (c : Option (Cell 𝕜)) : Mem 𝕜 :=
  match c with
  | some c => ⟨m.cells.insert a c⟩
  | none => ⟨m.cells.erase a⟩

theorem rd_empty (a : Addr) : (empty : Mem 𝕜).rd a = none := by
  simp [empty, rd, Std.HashMap.getElem?_empty]

theorem rd_wr_eq (m : Mem 𝕜) (a : Addr) (c : Option (Cell 𝕜)) : (m.wr a c).rd a = c := by
  cases c <;> simp [rd, wr, Std.HashMap.getElem?_insert_self, Std.HashMap.getElem?_erase_self]

theorem rd_wr_ne (m : Mem 𝕜) {a b : Addr} (c : Option (Cell 𝕜)) (h : a ≠ b) :
    (m.wr a c).rd b = m.rd b := by
  cases c <;> simp [rd, wr, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, h]

instance : MemRead (Mem 𝕜) 𝕜 := ⟨rd⟩

@[simp] theorem memRead_rd (m : Mem 𝕜) (a : Addr) : MemRead.rd m a = m.rd a := rfl

/-! Reading, through `MemRead`. -/

abbrev cellAt? (m : Mem 𝕜) (a : Addr) (w : Width) : Option (Val 𝕜) := MemRead.cellAt? m a w
abbrev zeroAt (m : Mem 𝕜) (a n : Addr) : Bool := MemRead.zeroAt m a n
abbrev load (m : Mem 𝕜) (a : Addr) (w : Width) : Option (Val 𝕜) := MemRead.load m a w
abbrev intAt? (m : Mem 𝕜) (a : Addr) (w : Width) : Option ℤ := MemRead.intAt? m a w

/-! Everything below uses only `rd` and `wr`. -/

/-- Does a cell at `y` of width `w` overlap `[a, a + n)`? -/
def overlaps (y : Addr) (w : Width) (a n : Nat) : Bool := decide (y < a + n ∧ a < y + w.bytes)

/-- `m` without the cells that overlap `[a, a + n)`. They start in `[a - 7, a + n)`: no cell is
wider than 8 bytes. -/
def clear (m : Mem 𝕜) (a n : Addr) : Mem 𝕜 :=
  (List.range (n + 7)).foldl (init := m) fun m k =>
    let y := a + k - 7
    match m.rd y with
    | some c => if overlaps y c.w a n then m.wr y none else m
    | none => m

/-- Before a `w`-wide store at `a`: split the double-width `pair` cell containing it, if any, so
that its other half survives. -/
def splitPair (m : Mem 𝕜) (a : Addr) (w : Width) : Mem 𝕜 :=
  match w.double? with
  | none => m
  | some d =>
    let base := a - a % d.bytes
    match m.rd base with
    | some ⟨d', .pair lo hi⟩ =>
      if d' = d then (m.wr base (some ⟨w, lo⟩)).wr (base + w.bytes) (some ⟨w, hi⟩) else m
    | _ => m

/-- Store a `w`-wide value at `a`: it becomes the cell at `a`; other cells overlapping it go. -/
def store (m : Mem 𝕜) (a : Addr) (w : Width) (v : Val 𝕜) : Mem 𝕜 :=
  ((m.splitPair a w).clear a w.bytes).wr a (some ⟨w, v⟩)

/-- `[a, a + n)` filled with zero bytes. -/
def zero (m : Mem 𝕜) (a n : Addr) : Mem 𝕜 :=
  (List.range n).foldl (init := m.clear a n) fun m k => m.wr (a + k) (some ⟨.w8, .int 0⟩)

/-- `dst` with `[d, d + n)` replaced by the cells of `src` in `[s, s + n)`. Cells that do not lie
entirely inside the range are not copied, and cells of `dst` overlapping the range go. -/
def copy (dst : Mem 𝕜) (d : Addr) (src : Mem 𝕜) (s n : Addr) : Mem 𝕜 :=
  (List.range n).foldl (init := dst.clear d n) fun m k =>
    match src.rd (s + k) with
    | some c => if k + c.w.bytes ≤ n then m.wr (d + k) (some c) else m
    | none => m

end Mem

/-- A memory given by its cells: any memory read as its cells (`of`), or the one a kernel's writes
compose to (`KernelEvents.finalMem`). -/
structure CellFnMem (𝕜 : Type) where
  cell : Addr → Option (Cell 𝕜)

instance {𝕜 : Type} : MemRead (CellFnMem 𝕜) 𝕜 := ⟨CellFnMem.cell⟩

/-- A memory as its cells. -/
def CellFnMem.of {μ 𝕜 : Type} [MemRead μ 𝕜] (m : μ) : CellFnMem 𝕜 := ⟨MemRead.rd m⟩

@[simp] theorem CellFnMem.memRead_rd {𝕜 : Type} (m : CellFnMem 𝕜) (a : Addr) : MemRead.rd m a = m.cell a := rfl

end PtxSem.Semantics
