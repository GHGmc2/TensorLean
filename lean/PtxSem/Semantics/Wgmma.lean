module

public import PtxSem.Semantics.Float
public import PtxSem.Semantics.CTAState

@[expose] public section

/-! wgmma (§9.7.17.5): where a matrix descriptor puts a multiplicand's elements in shared memory,
which elements of D a thread's accumulators hold, and the product an async agent performs. -/

namespace PtxSem.Semantics

/-- A shared-memory matrix descriptor (§9.7.17.5.1.2.2): the start address, the leading and the
stride dimension byte offsets, the base offset, the swizzle mode. -/
structure WgDesc where
  start   : Nat
  lbo     : Nat
  sbo     : Nat
  base    : Nat
  swizzle : Swizzle
  deriving Repr, DecidableEq

namespace WgDesc

/-- A descriptor's 64 bits: the address and the offsets are stored `>> 4`. -/
def ofBits (z : Nat) : WgDesc where
  start := z % 2 ^ 14 * 16
  lbo := z / 2 ^ 16 % 2 ^ 14 * 16
  sbo := z / 2 ^ 32 % 2 ^ 14 * 16
  base := z / 2 ^ 49 % 8
  swizzle := match z / 2 ^ 62 % 4 with
    | 1 => .b128 | 2 => .b64 | 3 => .b32 | _ => .none

/-- The bytes of a line: the swizzle's width, 16 without swizzle. -/
def line (d : WgDesc) : Nat := if d.swizzle = .none then 16 else d.swizzle.bytes

/-- The byte offset of element `(mn, k)` of `e`-byte elements before swizzling: the ISA's canonical
layouts (§9.7.17.5.1.2.1.3). K-major: `mn` in groups of 8 lines, `sbo` apart, a line holding `k`
(without swizzle, 16 bytes of `k` a line, the next 16 `lbo` further). MN-major: `k` in groups of 8
lines, a line holding `mn` (with swizzle, the next line's worth of `mn` `lbo` further and the groups
`sbo` apart; without, the next 16 bytes of `mn` `sbo` further and the groups `lbo` apart). -/
def offset (d : WgDesc) (kMajor : Bool) (e mn k : Nat) : Nat :=
  match kMajor, d.swizzle with
  | true, .none => mn % 8 * 16 + mn / 8 * d.sbo + k * e / 16 * d.lbo + k * e % 16
  | true, _ => mn % 8 * d.line + mn / 8 * d.sbo + k * e
  | false, .none => mn * e % 16 + mn * e / 16 * d.sbo + k % 8 * 16 + k / 8 * d.lbo
  | false, _ => mn * e % d.line + mn * e / d.line * d.lbo + k % 8 * d.line + k / 8 * d.sbo

/-- Element `(mn, k)`'s address: the start plus its offset, swizzled as an address (as a TMA copy
swizzles the tile it writes). -/
def addr (d : WgDesc) (kMajor : Bool) (e mn k : Nat) : Nat :=
  d.swizzle.apply (d.start + d.offset kMajor e mn k)

end WgDesc

/-- The element of D that accumulator `i` of the warpgroup's thread `t` holds (§9.7.17.5.1.1): row
and column. Warp `t / 32` holds rows `16 (t / 32)` to `16 (t / 32) + 15`. -/
def wgAccumAt (t i : Nat) : Nat × Nat :=
  (16 * (t / 32) + t % 32 / 4 + 8 * (i / 2 % 2), 8 * (i / 4) + 2 * (t % 4) + i % 2)

/-- Where A's element `(row, k)` is when A is in registers (§9.7.17.5.1.1, the figures of the A
fragments for K 8, 16 and 32), `e` elements to a register and `K` the shape's: the warpgroup's thread
`32 (row / 16) + 4 (row % 8) + c / e` (`c = k % (K / 2)`), its register `2 (k / (K / 2)) + row % 16 / 8`
of A's four, part `c % e` of it (the lowest first). -/
def wgARegAt (e K row k : Nat) : Nat × Nat × Nat :=
  let c := k % (K / 2)
  (32 * (row / 16) + 4 * (row % 8) + c / e, 2 * (k / (K / 2)) + row % 16 / 8, c % e)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- A float multiplicand's element at `a`, exactly (`none`: unwritten, or not a value of its type); a
`.tf32` element is its f32 value, the hardware's dropping of its low 13 bits being the error
analysis's. -/
def wgFloatAt (m : Mem 𝕜) (a : Nat) : WgElem → Option (ExtReal 𝕜)
  | .f16 => (m.load a .w16).bind (FP.ofVal .fp16)
  | .bf16 => (m.load a .w16).bind (FP.ofVal .bf16)
  | .tf32 => (m.load a .w32).bind (FP.ofVal .fp32)
  | .e4m3 => (m.load a .w8).bind (FP.ofVal .e4m3fn)
  | .e5m2 => (m.load a .w8).bind (FP.ofVal .e5m2)
  | .s8 | .u8 => none

/-- An integer multiplicand's element at `a` (signed for `s8`). -/
def wgIntAt (m : Mem 𝕜) (a : Nat) : WgElem → Option ℤ
  | .s8 => ((m.load a .w8).bind (·.bits? .w8)).map fun z => if 128 ≤ z then z - 256 else z
  | .u8 => (m.load a .w8).bind (·.bits? .w8)
  | _ => none

/-- Part `part` of a register of A's of `el` elements, a float exactly: tf32 the register's f32 value,
f16 and bf16 a half, 8-bit floats a byte (the lowest first). -/
def wgRegFloat (el : WgElem) (part : Nat) (v : Val 𝕜) : Option (ExtReal 𝕜) :=
  let byte : Option (Val 𝕜) := (v.half .w16 (part ≥ 2)).bind (·.half .w8 (part % 2 == 1))
  match el with
  | .tf32 => FP.ofVal .fp32 v
  | .f16 => (v.half .w16 (part == 1)).bind (FP.ofVal .fp16)
  | .bf16 => (v.half .w16 (part == 1)).bind (FP.ofVal .bf16)
  | .e4m3 => byte.bind (FP.ofVal .e4m3fn)
  | .e5m2 => byte.bind (FP.ofVal .e5m2)
  | .s8 | .u8 => none

/-- Part `part` of a register of A's of 8-bit integers: its byte (signed for `s8`). -/
def wgRegInt (el : WgElem) (part : Nat) (v : Val 𝕜) : Option ℤ := do
  let b ← ((v.half .w16 (part ≥ 2)).bind (·.half .w8 (part % 2 == 1))).bind (·.bits? .w8)
  match el with
  | .s8 => pure (if 128 ≤ b then b - 256 else b)
  | .u8 => pure b
  | _ => none

/-- A in registers as the product reads it: element `(row, k)` for `row < 64`, `k < K` from the
warpgroup's thread and register `wgARegAt` gives (`aRegs`, A's registers by index; `rf t`, thread
`t`'s registers). -/
def wgRegMatrix {α : Type} (read : Nat → Val 𝕜 → Option α) (rf : Nat → Option (RegFile 𝕜)) (aRegs : List Nat)
    (el : WgElem) (K : Nat) : Option (Array (Array α)) :=
  (List.range 64).toArray.mapM fun row => (List.range K).toArray.mapM fun k => do
    let (t, j, part) := wgARegAt (4 / el.bytes) K row k
    read part ((← rf t).b32 (← aRegs[j]?))

/-- A multiplicand as the product reads it: element `(mn, k)` for `mn < rows`, `k < K`. -/
def wgMatrix {α : Type} (read : Nat → Option α) (d : WgDesc) (kMajor : Bool) (e rows K : Nat) :
    Option (Array (Array α)) :=
  (List.range rows).toArray.mapM fun mn => (List.range K).toArray.mapM fun k => read (d.addr kMajor e mn k)

/-- Perform wgmma `spec` of warpgroup `wg`, with descriptors and scale-d `p`, on shared memory `m`:
each of the warpgroup's threads gets its accumulators `D + A·B` (`A·B` without scale-d), A from the
threads' registers where `spec` names them (unchanged since the issue: an access before the wait
is UB). Floats exactly: f32 is ideal, and the ISA leaves the accumulation's order and rounding open;
integers modulo `2^32`. -/
def performWgmma (spec : WgSpec) (p : WgPart) (wg : Nat) (regs : Nat → Option (RegFile 𝕜)) (m : Mem 𝕜) :
    Except String (List (Nat × RegFile 𝕜)) := do
  let (da, db) := (WgDesc.ofBits p.aDesc, WgDesc.ofBits p.bDesc)
  if da.base ≠ 0 ∨ db.base ≠ 0 then throw "wgmma: a matrix base offset is not modelled"
  let (N, K) := (spec.shape.n, spec.shape.k)
  let unread := "wgmma: a multiplicand element is unwritten or not of its type"
  let files ← (List.range 128).mapM fun t => match regs (128 * wg + t) with
    | some rf => pure (128 * wg + t, t, rf)
    | none => throw "wgmma: a thread of the warpgroup does not exist"
  let put (rf : RegFile 𝕜) (vs : List (Nat × Val 𝕜)) : RegFile 𝕜 :=
    vs.foldl (fun rf (r, v) => rf.set (⟨r⟩ : Reg B32) v) rf
  match spec.ty.d with
  | .f32 =>
    let some A := if spec.aRegs.isEmpty then wgMatrix (wgFloatAt m · spec.ty.a) da (!spec.transA) spec.ty.a.bytes 64 K
        else wgRegMatrix (wgRegFloat spec.ty.a) (fun t => regs (128 * wg + t)) spec.aRegs spec.ty.a K | throw unread
    let some B := wgMatrix (wgFloatAt m · spec.ty.b) db (!spec.transB) spec.ty.b.bytes N K | throw unread
    let neg (b : Bool) (x : ExtReal 𝕜) : Option (ExtReal 𝕜) := if b then FP.sub ((0 : 𝕜) : ExtReal 𝕜) x else some x
    files.mapM fun (tid, t, rf) => do
      let vs ← spec.d.zipIdx.mapM fun (r, i) => do
        let (row, col) := wgAccumAt t i
        let acc ← if p.scaleD then match FP.ofVal .fp32 (rf.b32 r) with
            | some x => pure x
            | none => throw "wgmma: an accumulator holds no f32 value"
          else pure ((0 : 𝕜) : ExtReal 𝕜)
        let some s := (List.range K).foldlM (init := acc) fun s k => do
            FP.add s (← FP.mul (← neg spec.negA (A[row]!)[k]!) (← neg spec.negB (B[col]!)[k]!))
          | throw "wgmma: an infinite or NaN product or sum"
        pure (r, Val.num .fp32 s)
      pure (tid, put rf vs)
  | .s32 =>
    let some A := if spec.aRegs.isEmpty then wgMatrix (wgIntAt m · spec.ty.a) da (!spec.transA) spec.ty.a.bytes 64 K
        else wgRegMatrix (wgRegInt spec.ty.a) (fun t => regs (128 * wg + t)) spec.aRegs spec.ty.a K | throw unread
    let some B := wgMatrix (wgIntAt m · spec.ty.b) db (!spec.transB) spec.ty.b.bytes N K | throw unread
    files.mapM fun (tid, t, rf) => do
      let vs ← spec.d.zipIdx.mapM fun (r, i) => do
        let (row, col) := wgAccumAt t i
        let acc ← if p.scaleD then match (rf.b32 r).bits? .w32 with
            | some z => pure z
            | none => throw "wgmma: an accumulator holds no integer"
          else pure 0
        pure (r, Val.int (((List.range K).foldl (fun s k => s + (A[row]!)[k]! * (B[col]!)[k]!) acc) % 2 ^ 32))
      pure (tid, put rf vs)

end PtxSem.Semantics
