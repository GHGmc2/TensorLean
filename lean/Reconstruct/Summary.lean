import Spec.Lowering.MemSpec
import Spec.Lowering.LoweredSimp
import PtxSem.Semantics.MemoryCells
import PtxSem.Symbolic.MetaTheory.ValueEval
import PtxSem.Symbolic.MetaTheory.GridSoundVal
import Reconstruct.Bridge

/-!
# Release-Clean Kernel Summary & Concrete Launch Contract (`Reconstruct.Summary`)

Pure, zero-`Check`, zero-SMT, zero-symbolic-execution-engine core definitions for proof-checking
compiled PTX kernels against lowered memory specifications (`Spec.Lowering.MemSpec`):

1. **Concrete Launch Contract (`ConcreteLaunchFits`)**: stated purely in terms of
   `PtxSem.Semantics.Launch` and `Spec.Lowering` (`Param`, `Binding`, `MemSpec`) — zero reference
   to `SymTerm`, `KernelSummary`, or `Check/`. Used directly in public top-level theorems.
2. **Static `SymTerm` Summary Records (`ViewElem`, `ValueRead`, `WriteSummary`, `KernelSummary`)**:
   pure data records representing a kernel's global writes/reads and spec-view lifts as `SymTerm`s,
   with **no** symbolic execution engine (`GroupRun`, `Loop`, `Check.KernelEvents.ofInputs`) and
   **no** solver dependencies.
3. **Pure Declarative Proof Obligations & Arithmetic/Memory Lemmas**: `ViewForms`, `WritesLand`,
   `ReadsLand`, `OutputPlaces`, `ElementsWritten`, `OneWriter`, `FinalValues`, `run_places`,
   `load_of_same_float`, `oneWriter_of_elems`, `finalValuesAt_of_over`.

Transitive imports stay strictly within `PtxSem.Semantics`, `Spec`, `Frontend`, `PtxSem.Symbolic`
expression/metatheory core (`SymTerm`, `ValueEval`, `StepSoundVal`), and `Reconstruct`. -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend

/-! ## 1. Pure Run / Width / Value-Part Helpers -/

/-- Indices `idx` moved `k` along the last coordinate. -/
def bumpLast : List ℤ → ℕ → List ℤ
  | [], _ => []
  | [x], k => [x + k]
  | x :: y :: rest, k => x :: bumpLast (y :: rest) k

/-- Place of element `idx` in a run of `span` elements along the last coordinate. -/
def runPos (idx : List ℤ) (span : ℕ) : ℕ := (idx.getLastD 0 % span).toNat

/-- The `k`-th of the `span` elements a cell holds, lower first (`span ∈ {1, 2, 4, 8, 16}`). -/
def valElementOf {𝕜 : Type} (span k : ℕ) (v : Val 𝕜) : Option (Val 𝕜) :=
  match span with
  | 1 => v.partAt 0 k
  | 2 => v.partAt 1 k
  | 4 => v.partAt 2 k
  | 8 => v.partAt 3 k
  | 16 => v.partAt 4 k
  | _ => none

abbrev _root_.PtxSem.Semantics.Val.elemOf {𝕜 : Type} (span k : ℕ) (v : Val 𝕜) : Option (Val 𝕜) :=
  valElementOf span k v

theorem valElementOf_one {𝕜 : Type} (v : Val 𝕜) : valElementOf 1 0 v = some v := rfl

theorem valElementOf_pair {𝕜 : Type} (k : ℕ) (lo hi : Val 𝕜) :
    valElementOf 2 k (Val.pair lo hi) = if k = 0 then some lo else if k = 1 then some hi else none := by
  rcases k with _ | _ | k <;> simp [valElementOf, Val.partAt]

theorem valElementOf_eq_partAt {𝕜 : Type} {w_t W : Width} {d span : ℕ} (k : ℕ)
    (v : Val 𝕜) (hmem : (d, W) ∈ w_t.wider) (hW : W.bytes = span * w_t.bytes) :
    valElementOf span k v = v.partAt d k := by
  obtain rfl : span = W.bytes / w_t.bytes := by rw [hW, Nat.mul_div_cancel _ w_t.bytes_pos]
  rcases Width.mem_wider hmem with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl

/-- Pack a run of 1 or 2 element values into a single cell value. -/
def valOfElements {𝕜 : Type} : List (Option (Val 𝕜)) → Option (Val 𝕜)
  | [u] => u
  | [some u₀, some u₁] => some (.pair u₀ u₁)
  | _ => none

/-- Width corresponding to `n` bytes (for 1, 2, 4, 8 byte scalar/packed cells). -/
def widthOfBytes : Nat → Option Width
  | 1 => some .w8
  | 2 => some .w16
  | 4 => some .w32
  | 8 => some .w64
  | _ => none

theorem widthOfBytes_bytes {w : Width} (hw : w.bytes ≤ 8) : widthOfBytes w.bytes = some w := by
  cases w <;> simp [Width.bytes] at hw ⊢ <;> rfl

theorem bytes_cases_of_widthOfBytes {n : Nat} (h : (widthOfBytes n).isSome) :
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  match n with
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr (Or.inl rfl)
  | 4 => exact Or.inr (Or.inr (Or.inl rfl))
  | 8 => exact Or.inr (Or.inr (Or.inr rfl))
  | 0 | 3 | 5 | 6 | 7 | _ + 9 => simp [widthOfBytes] at h

theorem bytes_of_widthOfBytes {n : Nat} {w : Width} (h : widthOfBytes n = some w) : w.bytes = n := by
  unfold widthOfBytes at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem widthOfBytes_bytes_le8 {n : Nat} {w : Width} (h : widthOfBytes n = some w) : w.bytes ≤ 8 := by
  unfold widthOfBytes at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> decide

theorem wider_of_run {w_t W : Width} {span : ℕ} (hspan : 1 < span) (hW : W.bytes = span * w_t.bytes) :
    ∃ d, (d, W) ∈ w_t.wider ∧ 2 ^ d = span := by
  cases w_t <;> cases W <;> simp only [Width.bytes] at hW <;>
    first | omega | exact ⟨1, by decide, by omega⟩ | exact ⟨2, by decide, by omega⟩ | exact ⟨3, by decide, by omega⟩ |
      exact ⟨4, by decide, by omega⟩

theorem width_eq_of_bytes {w w' : Width} (h : w.bytes = w'.bytes) : w = w' := by
  cases w <;> cases w' <;> simp_all [Width.bytes]

theorem double_of_bytes {w d : Width} (h : 2 * w.bytes = d.bytes) : w.double? = some d := by
  cases w <;> cases d <;> simp_all [Width.bytes, Width.double?]

theorem toNat_emod_eq_zero {a : ℤ} {m : ℕ} (ha : 0 ≤ a) (h : a % (m : ℤ) = 0) : a.toNat % m = 0 := by
  have : ((a.toNat % m : ℕ) : ℤ) = 0 := by rw [Int.natCast_mod, Int.toNat_of_nonneg ha]; exact h
  exact_mod_cast this

theorem run_places {span k : ℕ} {w_t : Width} {bytes : ℕ} {start p₀ p : ℤ} (hspan : 0 < span)
    (hbw : (widthOfBytes bytes).isSome) (hk : k < span) (hbytes : span * w_t.bytes = bytes)
    (h₀ : 0 ≤ p₀ ∧ p₀ + w_t.bytes ≤ 2 ^ 64)
    (hp : 0 ≤ p ∧ p + w_t.bytes ≤ 2 ^ 64) (hs₀ : start = (p₀ - (0 : ℕ) * w_t.bytes) % 2 ^ 64)
    (hs : start = (p - k * w_t.bytes) % 2 ^ 64) (halign : span = 1 ∨ (p₀ - (0 : ℕ) * w_t.bytes) % bytes = 0) :
    start = p₀ ∧ p = p₀ + k * w_t.bytes := by
  obtain rfl : span = bytes / w_t.bytes := (Nat.div_eq_of_eq_mul_left w_t.bytes_pos hbytes.symm).symm
  rcases bytes_cases_of_widthOfBytes hbw with rfl | rfl | rfl | rfl <;> cases w_t <;>
    simp only [Width.bytes, Nat.reduceDiv] at * <;> push_cast at * <;> (try simp only [false_or] at *) <;> omega

theorem run_places_of_width {span k : ℕ} {w w_t : Width} {start p₀ p : ℤ} (hspan : 0 < span)
    (hk : k < span) (hbytes : span * w_t.bytes = w.bytes)
    (h₀ : 0 ≤ p₀ ∧ p₀ + w_t.bytes ≤ 2 ^ 64)
    (hp : 0 ≤ p ∧ p + w_t.bytes ≤ 2 ^ 64) (hs₀ : start = (p₀ - (0 : ℕ) * w_t.bytes) % 2 ^ 64)
    (hs : start = (p - k * w_t.bytes) % 2 ^ 64) (halign : span = 1 ∨ (p₀ - (0 : ℕ) * w_t.bytes) % w.bytes = 0) :
    start = p₀ ∧ p = p₀ + k * w_t.bytes := by
  obtain rfl : span = w.bytes / w_t.bytes := (Nat.div_eq_of_eq_mul_left w_t.bytes_pos hbytes.symm).symm
  cases w <;> cases w_t <;>
    simp only [Width.bytes, Nat.reduceDiv] at * <;> push_cast at * <;> (try simp only [false_or] at *) <;> omega

theorem forall_lt_one_iff {P : ℕ → Prop} : (∀ k < 1, P k) ↔ P 0 :=
  ⟨fun h => h 0 (by decide), fun h k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; exact h⟩

theorem forall_lt_two_iff {P : ℕ → Prop} : (∀ k < 2, P k) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ k hk => by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption⟩

theorem forall_lt_three_iff {P : ℕ → Prop} : (∀ k < 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩, fun ⟨h0, h1, h2⟩ k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> assumption⟩

theorem forall_lt_four_iff {P : ℕ → Prop} : (∀ k < 4, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩,
   fun ⟨h0, h1, h2, h3⟩ k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> assumption⟩

/-! ## 2. Pure Launch Environment & Concrete Launch Contract -/

section LaunchEnv
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- The integer parameter `off` of width `w` holds in launch `L` (`0` if absent/non-int). -/
def paramInt {𝕜 : Type} (L : Launch 𝕜) (off : Nat) (w : Width) : ℤ :=
  (L.param.intAt? off w).getD 0

/-- Launch `L` holds an integer of width `w` at parameter offset `off`. -/
def ParamFits {𝕜 : Type} (L : Launch 𝕜) (off : Nat) (w : Width) : Prop :=
  (MemRead.intAt? L.param off w).isSome

theorem intAt?_param {𝕜 : Type} {L : Launch 𝕜} {off : Nat} {w : Width}
    (h : ParamFits L off w) : MemRead.intAt? L.param off w = some (paramInt L off w) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
  simp [paramInt, Mem.intAt?, hz]

theorem load_param_of_fits {𝕜 : Type} {L : Launch 𝕜} {off : Nat} {w : Width}
    (h : ParamFits L off w) : MemRead.load L.param off w = some (.int (paramInt L off w)) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
  simp only [MemRead.intAt?] at hz
  cases hl : MemRead.load L.param off w with
  | none => simp [hl] at hz
  | some v =>
    cases v with
    | int k =>
      simp only [hl, Option.some.injEq] at hz
      subst hz
      simp [paramInt, MemRead.intAt?, hl]
    | num _ _ => simp [hl] at hz
    | pair _ _ => simp [hl] at hz

theorem not_paramFits_of_num {𝕜 : Type} {L : Launch 𝕜} {off : Nat} {w : Width}
    {fmt : Spec.Numerics.FloatFormat} {x : ExtReal 𝕜}
    (h : MemRead.load L.param off w = some (.num fmt x)) : ¬ ParamFits L off w := by
  simp [ParamFits, MemRead.intAt?, h]

theorem not_num_of_intAt? {𝕜 : Type} {L : Launch 𝕜} {off : Nat} {w : Width} {z : ℤ}
    (h : MemRead.intAt? L.param off w = some z) :
    ¬ ∃ fmt x, MemRead.load L.param off w = some (.num fmt x) := by
  rintro ⟨fmt, x, hl⟩
  simp [MemRead.intAt?, hl] at h

/-- Value-level thread environment for thread `t` of CTA `cid` in launch `L`. -/
def threadEnv (L : Launch 𝕜) (cid : Dim3) (t : Nat) : Var → Option (Val 𝕜)
  | .tid => some (.int t)
  | .sreg .ctaidX => some (.int cid.x)
  | .sreg .ctaidY => some (.int cid.y)
  | .sreg .ctaidZ => some (.int cid.z)
  | .sreg s => ({ L with ctaid := cid }.sreg t s).map fun n => .int n
  | .param off w => MemRead.load L.param off w
  | .tmapBase a => (L.tmaps a).map fun m => .int m.base
  | .tmapDim a i => ((L.tmaps a).bind (·.dims[i]?)).map fun n => .int n
  | .tmapStride a i => ((L.tmaps a).bind (·.strides[i - 1]?)).map fun n => .int n
  | .tmapBox a i => ((L.tmaps a).bind (·.box[i]?)).map fun n => .int n
  | .tmapElem a => (L.tmaps a).map fun m => .int (match m.elem with | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3 | .w128 => 4)
  | .tmapSwizzle a => (L.tmaps a).map fun m => .int (match m.swizzle with | .none => 0 | .b32 => 1 | .b64 => 2 | .b128 => 3)
  | .tmapRank a => (L.tmaps a).map fun m => .int m.dims.length
  | .tmapBytes a => (L.tmaps a).map fun m => .int (m.box.foldl (· * ·) 1 * m.elem.bytes : Nat)
  | .sharedWindowHigh => some (.int L.sharedWindowHigh)
  | _ => none

/-- Launch-level variables (parameters, grid dimensions, tensor maps). -/
def launchEnv (L : Launch 𝕜) : Var → Option (Val 𝕜) := threadEnv L ⟨0, 0, 0⟩ 0

/-- `env` extended with an output element's indices `idx` (`Var.outIndex k`). -/
def atIndices (env : Var → Option (Val 𝕜)) (idx : List ℤ) : Var → Option (Val 𝕜)
  | .outIndex k => idx[k]?.map .int
  | v => env v

/-- Integer value of `SymTerm` `x` in `(env, M₀)`. -/
def evalInt (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : SymTerm) : Option ℤ :=
  match x.evalVal env M₀ with
  | some (.int z) => some z
  | _ => none

abbrev _root_.PtxSem.Symbolic.SymTerm.evalIntS (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : SymTerm) : Option ℤ :=
  evalInt env M₀ x

/-- Boolean guard `c` holds in `(env, M₀)` (evaluates to `some (.int 1)`). -/
def HoldsIn (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (c : SymTerm) : Prop :=
  c.evalVal env M₀ = some (.int 1)

abbrev _root_.PtxSem.Symbolic.SymTerm.holdsIn (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (c : SymTerm) : Prop :=
  HoldsIn env M₀ c

/-- Thread `t` of CTA `cid` lies within launch `L`'s grid (CTAs of `ntid` threads). -/
def InGrid {𝕜 : Type} (L : Launch 𝕜) (ntid : Nat) (cid : Dim3) (t : Nat) : Prop :=
  cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z ∧ t < ntid

/-- **Pure Concrete Launch Contract** for a lowered memory spec `S` (stated strictly over
`PtxSem.Semantics.Launch` and `Spec.Lowering.MemSpec`, with zero `SymTerm` or `Check/`):
- CTA dimensions match `S.block` and grid dimensions satisfy CUDA limits (`< 2^31`, `< 2^16`, `< 2^16`);
- Every declared `.param` in `S.params` holds either an unsigned `w`-bit integer in `[0, 2^w)` or,
  if bound in `S.binding` as a scalar float `.param p.name 0 (.float fmt)`, a `Val.num fmt x`. -/
def ConcreteLaunchFits {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (S : MemSpec 𝕜) (L : Launch 𝕜) : Prop :=
  L.ntid = some S.block ∧ L.nctaid.x < 2 ^ 31 ∧ L.nctaid.y < 2 ^ 16 ∧ L.nctaid.z < 2 ^ 16 ∧
  ∀ p ∈ S.params, ∀ w : Width, w.bytes = p.size →
    (ParamFits L p.offset w ∧ 0 ≤ paramInt L p.offset w ∧ paramInt L p.offset w < 2 ^ w.bits) ∨
    (∃ srcName fmt, S.binding srcName = some (.param p.name 0 (.float fmt)) ∧
      ∃ x, MemRead.load L.param p.offset w = some (.num fmt x))

theorem load_of_same_float {M : Mem 𝕜} {p : ℤ} {f : Spec.Numerics.FloatFormat} {w : Width} {x : ExtReal 𝕜}
    (hw : (SrcType.float f).ptxWidth = some w) (h : SrcValue.Same (read M p (.float f)) (some (.real x))) :
    0 ≤ p ∧ MemRead.load M p.toNat w = some (.num f x) := by
  rw [SrcValue.same_real] at h
  rcases h with h | ⟨k, h, -⟩
  · exact (read_eq_real hw).mp h
  · exfalso
    rw [read_eq] at h
    split at h
    · simp at h
    · rw [hw, Option.bind_some, bind_decode_float_int] at h; exact h

end LaunchEnv

/-! ## 3. Pure Static `SymTerm` Summary Records (Zero Symbolic Execution Generator) -/

/-- A view element identified by output/input view index and symbolic index expressions. -/
structure ViewElem where
  view : Nat
  indices : List SymTerm
  deriving Repr, Inhabited

/-- A global read referenced by a write's symbolic value expression. -/
structure ValueRead where
  addr : SymTerm
  cond : SymTerm
  width : Width
  span : Nat
  elem : ViewElem
  deriving Repr

instance : Inhabited ValueRead :=
  ⟨⟨.unknown, .unknown, .w32, 1, ⟨0, []⟩⟩⟩

/-- A static summary of one global write event in a kernel. -/
structure WriteSummary where
  guard : SymTerm
  addr : SymTerm
  bytes : Nat
  span : Nat
  value : SymTerm
  elem : ViewElem
  reads : List ValueRead
  writerCta : List (Var × SymTerm)
  writerThread : SymTerm
  deriving Repr, Inhabited

/-- Pure static kernel summary: CTA thread count, accessed parameter `(offset, width)` list,
and list of global write summaries. Contains zero symbolic-execution or solver code. -/
structure KernelSummary where
  ntid : Nat
  params : List (Nat × Width)
  writes : List WriteSummary
  deriving Repr, Inhabited

/-- Whether `t` uses `.param off w` in an integer/address/index position (`asInt = true` at root). -/
def usesParamAsInt (off : Nat) (w : Width) (asInt : Bool := true) : SymTerm → Bool
  | .var (.param o w') => asInt && o == off && w' == w
  | .app1 f a =>
    match f with
    | .fun1 .. | .cvtFromF8x2 _ | .real _ | .roundInt _ | .decodeFloat _ =>
      usesParamAsInt off w false a
    | .cvtData _ _ _ st _ _ => usesParamAsInt off w st.isInt a
    | .lo _ | .hi _ => usesParamAsInt off w asInt a
    | _ => usesParamAsInt off w true a
  | .app2 f a b =>
    match f with
    | .fbin .. | .fsetp .. | .cvtPack _ | .cvtToF8x2 _ | .mmaAcc | .mmaSum | .real _ | .realCmp _ =>
      usesParamAsInt off w false a || usesParamAsInt off w false b
    | .initElem (.ptr p ss) _ =>
      (p == off && w == .w64) || ss.any (fun s => s == off && w == .w32) ||
      usesParamAsInt off w true a || usesParamAsInt off w true b
    | _ => usesParamAsInt off w true a || usesParamAsInt off w true b
  | .app3 f a b c =>
    match f with
    | .ffma .. | .ffmaMix .. =>
      usesParamAsInt off w false a || usesParamAsInt off w false b || usesParamAsInt off w false c
    | .selp =>
      usesParamAsInt off w true a || usesParamAsInt off w asInt b || usesParamAsInt off w asInt c
    | .reduce _ _ =>
      usesParamAsInt off w true a || usesParamAsInt off w true b || usesParamAsInt off w asInt c
    | _ =>
      usesParamAsInt off w true a || usesParamAsInt off w true b || usesParamAsInt off w true c
  | _ => false

/-- Whether parameter `(off, w)` is used in an integer/address/index position in summary `E`. -/
def KernelSummary.isIntParam (E : KernelSummary) (off : Nat) (w : Width) : Bool :=
  E.writes.any fun wr =>
    usesParamAsInt off w true wr.guard || usesParamAsInt off w true wr.addr ||
    wr.elem.indices.any (usesParamAsInt off w true) ||
    wr.reads.any fun r =>
      usesParamAsInt off w true r.addr || usesParamAsInt off w true r.cond ||
      r.elem.indices.any (usesParamAsInt off w true)

/-- Summary-level launch well-formedness. -/
def KernelSummary.LaunchFits {𝕜 : Type} (E : KernelSummary) (block : Dim3) (L : Launch 𝕜) : Prop :=
  L.ntid = some block ∧ block.size = E.ntid ∧ L.nctaid.x < 2 ^ 31 ∧ L.nctaid.y < 2 ^ 16 ∧ L.nctaid.z < 2 ^ 16 ∧
  ∀ p ∈ E.params,
    (ParamFits L p.1 p.2 ∧ 0 ≤ paramInt L p.1 p.2 ∧ paramInt L p.1 p.2 < 2 ^ p.2.bits) ∨
    (E.isIntParam p.1 p.2 = false ∧ ∃ fmt x, MemRead.load L.param p.1 p.2 = some (.num fmt x))

theorem KernelSummary.LaunchFits.param_int_of_true {𝕜 : Type} {E : KernelSummary} {L : Launch 𝕜}
    {off : Nat} {w : Width}
    (h : (ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits) ∨
      (E.isIntParam off w = false ∧ ∃ fmt x, MemRead.load L.param off w = some (.num fmt x)))
    (ht : E.isIntParam off w = true) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits :=
  h.resolve_right fun h' => by rw [ht] at h'; exact Bool.noConfusion h'.1

theorem KernelSummary.LaunchFits.param_drop_isInt {𝕜 : Type} {E : KernelSummary} {L : Launch 𝕜}
    {off : Nat} {w : Width}
    (h : (ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits) ∨
      (E.isIntParam off w = false ∧ ∃ fmt x, MemRead.load L.param off w = some (.num fmt x))) :
    (ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits) ∨
      (∃ fmt x, MemRead.load L.param off w = some (.num fmt x)) :=
  h.imp_right (·.2)

/-- Bridge from pure concrete `ConcreteLaunchFits S L` (zero `SymTerm`) to `E.LaunchFits S.block L`. -/
theorem launchFits_of_concrete {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {S : MemSpec 𝕜} {E : KernelSummary} {L : Launch 𝕜}
    (hntid : S.block.size = E.ntid)
    (hparams : ∀ p ∈ E.params,
      ∃ fp ∈ S.params, fp.offset = p.1 ∧ p.2.bytes = fp.size ∧
        (E.isIntParam p.1 p.2 = true →
          ∀ srcName fmt, S.binding srcName ≠ some (.param fp.name 0 (.float fmt))))
    (hL : ConcreteLaunchFits S L) :
    E.LaunchFits S.block L := by
  obtain ⟨hnt, hcx, hcy, hcz, hps⟩ := hL
  refine ⟨hnt, hntid, hcx, hcy, hcz, ?_⟩
  intro p hp
  obtain ⟨fp, hfp_mem, hfp_off, hfp_bytes, hno_flt⟩ := hparams p hp
  rcases hps fp hfp_mem p.2 hfp_bytes with hint | ⟨srcName, fmt, hbind, x, hload⟩
  · rw [hfp_off] at hint; exact Or.inl hint
  · by_cases hi : E.isIntParam p.1 p.2 = true
    · exact absurd hbind (hno_flt hi srcName fmt)
    · have hfalse : E.isIntParam p.1 p.2 = false := Bool.eq_false_iff.mpr hi
      rw [hfp_off] at hload
      exact Or.inr ⟨hfalse, fmt, x, hload⟩

/-! ## 4. Read-Cell Substitution (`replaceReads`, Pure Kernel-Reducible) -/

def hasReadCell : SymTerm → Bool
  | .var (.readCell _) => true
  | .app1 _ a => hasReadCell a
  | .app2 _ a b => hasReadCell a || hasReadCell b
  | .app3 _ a b c => hasReadCell a || hasReadCell b || hasReadCell c
  | _ => false

def readPlace (rs : List (Width × SymTerm)) : Fn1 → SymTerm → Option Nat
  | .initCell w, a => rs.findIdx? fun r => decide (r = (w, a))
  | _, _ => none

def replaceReads (rs : List (Width × SymTerm)) : SymTerm → SymTerm
  | .app1 f a => match readPlace rs f a with
    | some j => .var (.readCell j)
    | none => .app1 f (replaceReads rs a)
  | .app2 f a b => .app2 f (replaceReads rs a) (replaceReads rs b)
  | .app3 (.familyReadOf g site f) a b c => .app3 (.familyReadOf g site f) (replaceReads rs a) (replaceReads rs b) c
  | .app3 (.reduce op k) lo hi body => .app3 (.reduce op k) (replaceReads rs lo) (replaceReads rs hi) body
  | .app3 f a b c => .app3 f (replaceReads rs a) (replaceReads rs b) (replaceReads rs c)
  | x => x

def readEnv {𝕜 : Type} (env : Var → Option (Val 𝕜)) (cell : ℕ → Option (Val 𝕜)) : Var → Option (Val 𝕜)
  | .readCell j => cell j
  | v => env v

theorem readPlace_some {rs : List (Width × SymTerm)} {f : Fn1} {a : SymTerm} {j : ℕ}
    (h : readPlace rs f a = some j) : ∃ hj : j < rs.length, f = .initCell rs[j].1 ∧ a = rs[j].2 := by
  cases f <;> simp only [readPlace, reduceCtorEq] at h
  obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [decide_eq_true_eq] at hp
  exact ⟨hj, by rw [hp], by rw [hp]⟩

section ReplaceReadsProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem tensorRef_cell_readEnv (env : Var → Option (Val 𝕜)) (cell : ℕ → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (t : TensorRef) (w : Width) (i j : ℤ) : t.cell (readEnv env cell) M₀ w i j = t.cell env M₀ w i j := by
  cases t <;> rfl

private theorem fn2_evalVal_readEnv (env : Var → Option (Val 𝕜)) (cell : ℕ → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (f : Fn2) (u v : Val 𝕜) : f.evalVal (readEnv env cell) M₀ u v = f.evalVal env M₀ u v := by
  unfold Fn2.evalVal
  split <;> rfl

private theorem eval_readEnv (env : Var → Option (Val 𝕜)) (cell : ℕ → Option (Val 𝕜)) :
    ∀ x : SymTerm, hasReadCell x = false →
      x.eval (fun v => match readEnv env cell v with | some (.int z) => some z | _ => none) =
        x.eval (fun v => match env v with | some (.int z) => some z | _ => none)
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by cases v <;> simp_all [hasReadCell, SymTerm.eval, readEnv]
  | .app1 f a, h => by
    simp only [hasReadCell] at h
    simp only [SymTerm.eval, eval_readEnv env cell a h]
    cases f <;> rfl
  | .app2 f a b, h => by
    simp only [hasReadCell, Bool.or_eq_false_iff] at h
    simp only [SymTerm.eval, eval_readEnv env cell a h.1, eval_readEnv env cell b h.2]
  | .app3 f a b c, h => by
    simp only [hasReadCell, Bool.or_eq_false_iff] at h
    cases f <;> simp only [SymTerm.eval, eval_readEnv env cell a h.1.1, eval_readEnv env cell b h.1.2,
      eval_readEnv env cell c h.2]

private theorem indexInts_readEnv (env : Var → Option (Val 𝕜)) (cell : ℕ → Option (Val 𝕜)) :
    ∀ c : SymTerm, hasReadCell c = false → c.indexInts (readEnv env cell) = c.indexInts env
  | .app2 f x rest, h => by
    simp only [hasReadCell, Bool.or_eq_false_iff] at h
    cases f <;> simp only [SymTerm.indexInts, indexInts_readEnv env cell rest h.2]
    congr 1
    exact eval_readEnv env cell x h.1
  | .const z, _ => by by_cases hz : z = 0 <;> simp [SymTerm.indexInts, hz]
  | .var _, _ | .unknown, _ | .app1 _ _, _ | .app3 _ _ _ _, _ => by simp [SymTerm.indexInts]

private theorem readEnv_update (env : Var → Option (Val 𝕜)) (cell : ℕ → Option (Val 𝕜)) (k : ℕ) (X : Option (Val 𝕜)) :
    (fun v => if v == Var.bound k then X else readEnv env cell v) =
      readEnv (fun v => if v == Var.bound k then X else env v) cell := by
  funext v
  cases v <;> simp [readEnv]

theorem evalVal_readEnv (cell : ℕ → Option (Val 𝕜)) (M₀ : Mem 𝕜) :
    ∀ (x : SymTerm) (env : Var → Option (Val 𝕜)), hasReadCell x = false →
      x.evalVal (readEnv env cell) M₀ = x.evalVal env M₀
  | .const _, _, _ => rfl
  | .unknown, _, _ => rfl
  | .var v, env, h => by cases v <;> simp_all [hasReadCell, SymTerm.evalVal, readEnv]
  | .app1 f a, env, h => by
    simp only [hasReadCell] at h
    simp only [SymTerm.evalVal, evalVal_readEnv cell M₀ a env h]
  | .app2 f a b, env, h => by
    simp only [hasReadCell, Bool.or_eq_false_iff] at h
    simp only [SymTerm.evalVal, evalVal_readEnv cell M₀ a env h.1, evalVal_readEnv cell M₀ b env h.2,
      fn2_evalVal_readEnv]
  | .app3 f a b c, env, h => by
    simp only [hasReadCell, Bool.or_eq_false_iff] at h
    have ha := evalVal_readEnv cell M₀ a env h.1.1
    have hb := evalVal_readEnv cell M₀ b env h.1.2
    have hc := evalVal_readEnv cell M₀ c env h.2
    have hbody : ∀ env' : Var → Option (Val 𝕜), c.evalVal (readEnv env' cell) M₀ = c.evalVal env' M₀ :=
      fun env' => evalVal_readEnv cell M₀ c env' h.2
    cases f with
    | reduce op k =>
      cases op <;> simp only [SymTerm.evalVal, ha, hb, hc, readEnv_update, hbody, fn2_evalVal_readEnv]
    | _ => simp only [SymTerm.evalVal, ha, hb, hc, readEnv, indexInts_readEnv env cell c h.2]

theorem evalVal_replaceReads {env : Var → Option (Val 𝕜)} {cell : ℕ → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {rs : List (Width × SymTerm)}
    (hcell : ∀ j (hj : j < rs.length), cell j = (SymTerm.app1 (.initCell rs[j].1) rs[j].2).evalVal env M₀) :
    ∀ x : SymTerm, hasReadCell x = false → (replaceReads rs x).evalVal (readEnv env cell) M₀ = x.evalVal env M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by cases v <;> simp_all [hasReadCell, replaceReads, SymTerm.evalVal, readEnv]
  | .app1 f a, h => by
    simp only [hasReadCell] at h
    simp only [replaceReads]
    split
    · rename_i j hj
      obtain ⟨hlt, rfl, rfl⟩ := readPlace_some hj
      simp only [SymTerm.evalVal, readEnv] at hcell ⊢
      exact hcell j hlt
    · simp only [SymTerm.evalVal, evalVal_replaceReads hcell a h]
  | .app2 f a b, h => by
    simp only [hasReadCell, Bool.or_eq_false_iff] at h
    simp only [replaceReads, SymTerm.evalVal, evalVal_replaceReads hcell a h.1,
      evalVal_replaceReads hcell b h.2, fn2_evalVal_readEnv]
  | .app3 f a b c, h => by
    simp only [hasReadCell, Bool.or_eq_false_iff] at h
    have ha := evalVal_replaceReads hcell a h.1.1
    have hb := evalVal_replaceReads hcell b h.1.2
    have hc := evalVal_replaceReads hcell c h.2
    have hbody : ∀ env' : Var → Option (Val 𝕜), c.evalVal (readEnv env' cell) M₀ = c.evalVal env' M₀ :=
      fun env' => evalVal_readEnv cell M₀ c env' h.2
    cases f with
    | reduce op k =>
      cases op <;> simp only [replaceReads, SymTerm.evalVal, ha, hb, readEnv_update, hbody, fn2_evalVal_readEnv]
    | familyReadOf g site fn =>
      simp only [replaceReads, SymTerm.evalVal, ha, hb, indexInts_readEnv env cell c h.2, readEnv]
    | _ => simp only [replaceReads, SymTerm.evalVal, ha, hb, hc, readEnv]

end ReplaceReadsProofs

/-! ## 5. Declarative Structural & Value Proof Obligations on `KernelSummary` -/

section SummaryGoals
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Evaluate the symbolic indices of a `ViewElem`. -/
def ViewElem.indicesAt (e : ViewElem) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Option (List ℤ) :=
  e.indices.mapM (evalInt env M₀)

/-- Derived `(CTA, thread)` writer of `w` for output element `idx`. -/
def WriteSummary.writerAt (w : WriteSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜) (idx : List ℤ) : Option (Dim3 × Nat) := do
  let env := atIndices (launchEnv L) idx
  let c (v : Var) : Option ℕ := match w.writerCta.lookup v with
    | some x => (evalInt env M₀ x).map Int.toNat
    | none => some 0
  pure (⟨← c (.sreg .ctaidX), ← c (.sreg .ctaidY), ← c (.sreg .ctaidZ)⟩, (← evalInt env M₀ w.writerThread).toNat)

/-- Spec views are well-formed: layout present, inputs exact, outputs have `f_layout` and reflexive tolerance. -/
def ViewForms (S : MemSpec 𝕜) : Prop :=
  ∀ sz : S.Sizes, ∃ layout, (S.spec sz).Layout = some layout ∧
    (∀ view ∈ layout.inputs, view.tolerance = none) ∧
    ∀ view ∈ layout.outputs, view.f_layout.isSome ∧ view.tolerance.all Tolerance.MetByEqual = true

abbrev _root_.Spec.Lowering.MemSpec.HasViewForms (S : MemSpec 𝕜) : Prop := ViewForms S

namespace KernelSummary
variable (S : MemSpec 𝕜) (E : KernelSummary)

/-- Write `w` lands on its run of output elements (or disjoint padding buffer cells). -/
def WriteLands (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz) (w : WriteSummary) : Prop :=
  ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    HoldsIn (threadEnv L cid t) M₀ w.guard →
    ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.outputs[w.elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, w.elem.indicesAt (threadEnv L cid t) M₀ = some idx ∧
      ∃ start, evalInt (threadEnv L cid t) M₀ w.addr = some start ∧ 0 < w.span ∧
        (widthOfBytes w.bytes).isSome ∧
        ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
            (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
        (view.hasBuffer S.binding S.params L ∧ ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
          ∃ p w_t, view.BufferCell S.params S.binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
            start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
            ∀ (k' : ℕ) (o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o →
              ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt S.params S.binding L M₀ e q wo →
                p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))

def WritesLand : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    ∀ w ∈ E.writes, WriteLands S E L M₀ sz s i w

def WritesLandAt (w : WriteSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    WriteLands S E L M₀ sz s i w

def WriteReadsLand (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (w : WriteSummary) : Prop :=
  ∀ r ∈ w.reads, ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
    HoldsIn (threadEnv L cid t) M₀ w.guard → HoldsIn (threadEnv L cid t) M₀ r.cond →
    ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.inputs[r.elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, r.elem.indicesAt (threadEnv L cid t) M₀ = some idx ∧
      ∃ start, evalInt (threadEnv L cid t) M₀ r.addr = some start ∧ (r.span = 1 ∨ r.span = 2) ∧
        ∀ k < r.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ r.span * w_t.bytes = r.width.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
            (r.span = 1 ∨ (p - k * w_t.bytes) % r.width.bytes = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x))

def ReadsLand : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    ∀ w ∈ E.writes, WriteReadsLand S E L M₀ sz s i w

def ReadsLandAt (w : WriteSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    WriteReadsLand S E L M₀ sz s i w

def ReadOfWriteLands (w : WriteSummary) (r : ValueRead) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
      HoldsIn (threadEnv L cid t) M₀ w.guard → HoldsIn (threadEnv L cid t) M₀ r.cond →
      ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.inputs[r.elem.view]? = some view ∧
        ∃ f_layout, view.f_layout = some f_layout ∧
        ∃ idx, r.elem.indicesAt (threadEnv L cid t) M₀ = some idx ∧
        ∃ start, evalInt (threadEnv L cid t) M₀ r.addr = some start ∧ (r.span = 1 ∨ r.span = 2) ∧
          ∀ k < r.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
            ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ r.span * w_t.bytes = r.width.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (r.span = 1 ∨ (p - k * w_t.bytes) % r.width.bytes = 0 ∧ (∃ f, target = .float f) ∧
                ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x))

def OutputPlaces : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval S.binding S.params L M₁ (view.var[idx] + f_layout[idx]) = eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx])

def ElementsWritten : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ k view, layout.outputs[k]? = some view →
      ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t,
        w.writerAt L M₀ idx.toInts = some (cid, t) ∧ InGrid L E.ntid cid t ∧
        HoldsIn (threadEnv L cid t) M₀ w.guard ∧ runPos idx.toInts w.span < w.span ∧
        (w.elem.indicesAt (threadEnv L cid t) M₀).map (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts

def WritesPlaced (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) : Prop :=
  ViewsInMemory (S.spec sz) S.params S.binding L M₀ ∧
    OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀ ∧
    OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀ ∧ ∀ w ∈ E.writes, WriteLands S E L M₀ sz s i w

def RunsOverPadding (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (w : WriteSummary) (cid : Dim3) (t : Nat) : Prop :=
  ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
    ∀ idx, w.elem.indicesAt (threadEnv L cid t) M₀ = some idx → ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)

def OneWriterWith (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (_s : S.State sz) (_i : S.In sz) (w₁ : WriteSummary) : Prop :=
  ∀ w₂ ∈ E.writes, ∀ (cid cid' : Dim3) (t t' : Nat) (a₁ a₂ : ℤ),
    InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    HoldsIn (threadEnv L cid t) M₀ w₁.guard → HoldsIn (threadEnv L cid' t') M₀ w₂.guard →
    evalInt (threadEnv L cid t) M₀ w₁.addr = some a₁ → evalInt (threadEnv L cid' t') M₀ w₂.addr = some a₂ →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes ∧
      ((w₂.span = w₁.span ∧ w₂.elem.view = w₁.elem.view ∧
        w₂.elem.indicesAt (threadEnv L cid' t') M₀ = w₁.elem.indicesAt (threadEnv L cid t) M₀) ∨
       (RunsOverPadding S L M₀ sz w₁ cid t ∧ RunsOverPadding S L M₀ sz w₂ cid' t'))

def OneWriter : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    WritesPlaced S E L M₀ sz s i → ∀ w₁ ∈ E.writes, OneWriterWith S E L M₀ sz s i w₁

def OneWriterElems (w₁ w₂ : WriteSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w₁.elem.view]? = some o →
    w₂.elem.view = w₁.elem.view → ∀ (cid cid' : Dim3) (t t' : Nat), InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    HoldsIn (threadEnv L cid t) M₀ w₁.guard → HoldsIn (threadEnv L cid' t') M₀ w₂.guard →
    ∀ idx₁, w₁.elem.indicesAt (threadEnv L cid t) M₀ = some idx₁ → (∀ k < w₁.span, o.shape.InShape (bumpLast idx₁ k)) →
    ∀ idx₂, w₂.elem.indicesAt (threadEnv L cid' t') M₀ = some idx₂ → (∀ k < w₂.span, o.shape.InShape (bumpLast idx₂ k)) →
    ∀ k₁ < w₁.span, ∀ k₂ < w₂.span, bumpLast idx₁ k₁ = bumpLast idx₂ k₂ →
    idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes

def OneWriterPadding (w₁ w₂ : WriteSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    WritesPlaced S E L M₀ sz s i → ∀ layout, (S.spec sz).Layout = some layout →
    ∀ o₁, layout.outputs[w₁.elem.view]? = some o₁ → ∀ o₂, layout.outputs[w₂.elem.view]? = some o₂ →
    ∀ (cid cid' : Dim3) (t t' : Nat) (a₁ a₂ : ℤ), InGrid L E.ntid cid t → InGrid L E.ntid cid' t' →
    HoldsIn (threadEnv L cid t) M₀ w₁.guard → HoldsIn (threadEnv L cid' t') M₀ w₂.guard →
    evalInt (threadEnv L cid t) M₀ w₁.addr = some a₁ → evalInt (threadEnv L cid' t') M₀ w₂.addr = some a₂ →
    ∀ idx₁, w₁.elem.indicesAt (threadEnv L cid t) M₀ = some idx₁ → (∀ k < w₁.span, ¬ o₁.shape.InShape (bumpLast idx₁ k)) →
    ∀ idx₂, w₂.elem.indicesAt (threadEnv L cid' t') M₀ = some idx₂ → (∀ k < w₂.span, ¬ o₂.shape.InShape (bumpLast idx₂ k)) →
    a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes) →
    a₂.toNat = a₁.toNat ∧ w₂.bytes = w₁.bytes

def WriteValues (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (w : WriteSummary) : Prop :=
  ∀ layout, (S.spec sz).Layout = some layout →
    ∀ view, layout.outputs[w.elem.view]? = some view →
    ∀ f_layout, view.f_layout = some f_layout → ∀ (idx : view.shape.Index) (cid : Dim3) (t : Nat),
      InGrid L E.ntid cid t →
      HoldsIn (threadEnv L cid t) M₀ w.guard →
      (w.elem.indicesAt (threadEnv L cid t) M₀).map (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts →
      (∀ r ∈ w.reads, HoldsIn (threadEnv L cid t) M₀ r.cond →
        ∃ view', layout.inputs[r.elem.view]? = some view' ∧ ∃ f', view'.f_layout = some f' ∧
        ∃ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' ∧
        ∃ a, evalInt (threadEnv L cid t) M₀ r.addr = some a ∧ 0 ≤ a ∧ a < 2 ^ 64 ∧
        ∃ us : List (Option (Val 𝕜)), us.length = r.span ∧ MemRead.load M₀ a.toNat r.width = valOfElements us ∧
        ∀ k < r.span, ∃ e : view'.shape.Index, e.toInts = bumpLast idx' k ∧ ∃ p target,
          eval S.binding S.params L M₀ (view'.var[e] + f'[e]) = some (.pointer p target) ∧
          SrcValue.Same ((us[k]?.bind id).bind target.decode) ⌞(view'.tensor (s, i))[e]⌟) →
      ∀ p target, eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        0 ≤ p → p < 2 ^ 64 →
        ∃ v, w.value.evalVal (threadEnv L cid t) M₀ = some v ∧
          ∃ u, valElementOf w.span (runPos idx.toInts w.span) v = some u ∧
          SrcValue.Same (target.decode u) ⌞(view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx]⌟

def FinalValues : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    TypeRanges (S.spec sz) S.params S.binding L M₀ s i → ∀ w ∈ E.writes, WriteValues S E L M₀ sz s i w

def FinalValuesAt (w : WriteSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    TypeRanges (S.spec sz) S.params S.binding L M₀ s i → WriteValues S E L M₀ sz s i w

def WriteValuesOver (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz) (w : WriteSummary) : Prop :=
  ∀ layout, (S.spec sz).Layout = some layout →
    ∀ view, layout.outputs[w.elem.view]? = some view →
    ∀ f_layout, view.f_layout = some f_layout → ∀ (idx : view.shape.Index) (cid : Dim3) (t : Nat),
      InGrid L E.ntid cid t →
      HoldsIn (threadEnv L cid t) M₀ w.guard →
      (w.elem.indicesAt (threadEnv L cid t) M₀).map (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts →
      ∀ (cells : ℕ → ℕ → Option (Val 𝕜)) (cell : ℕ → Option (Val 𝕜)),
      (∀ j < w.reads.length, ∀ r, w.reads[j]? = some r → HoldsIn (threadEnv L cid t) M₀ r.cond →
        cell j = valOfElements ((List.range r.span).map (cells j)) ∧ ∃ view', layout.inputs[r.elem.view]? = some view' ∧
        ∃ f', view'.f_layout = some f' ∧ ∃ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' ∧
        ∀ k < r.span, ∃ e : view'.shape.Index, e.toInts = bumpLast idx' k ∧ ∃ p target,
          eval S.binding S.params L M₀ (view'.var[e] + f'[e]) = some (.pointer p target) ∧
          SrcValue.Same ((cells j k).bind target.decode) ⌞(view'.tensor (s, i))[e]⌟) →
      ∀ p target, eval S.binding S.params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        0 ≤ p → p < 2 ^ 64 →
        ∃ v, (replaceReads (w.reads.map fun r => (r.width, r.addr)) w.value).evalVal
            (readEnv (threadEnv L cid t) cell) M₀ = some v ∧
          ∃ u, valElementOf w.span (runPos idx.toInts w.span) v = some u ∧
          SrcValue.Same (target.decode u) ⌞(view.tensor ⟨s, i, (S.spec sz).f_machine s i, (S.spec sz).f_math s i⟩)[idx]⌟

def FinalValuesOverAt (w : WriteSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    TypeRanges (S.spec sz) S.params S.binding L M₀ s i → WriteValuesOver S E L M₀ sz s i w

/-! ## 6. Composition & Disjointness Lemmas -/

theorem writesLand_of_at (h : ∀ w ∈ E.writes, WritesLandAt S E w) : WritesLand S E :=
  fun L M₀ sz s i hL hs hp w hw => h w hw L M₀ sz s i hL hs hp

theorem readsLand_of_at (h : ∀ w ∈ E.writes, ReadsLandAt S E w) : ReadsLand S E :=
  fun L M₀ sz s i hL hs hp w hw => h w hw L M₀ sz s i hL hs hp

theorem readsLandAt_of_reads {w : WriteSummary} (h : ∀ r ∈ w.reads, ReadOfWriteLands S E w r) :
    ReadsLandAt S E w :=
  fun L M₀ sz s i hL hs hp r hr => h r hr L M₀ sz s i hL hs hp

theorem finalValues_of_at (h : ∀ w ∈ E.writes, FinalValuesAt S E w) : FinalValues S E :=
  fun L M₀ sz s i hL hs hp hr w hw => h w hw L M₀ sz s i hL hs hp hr

private theorem range_map_getElem?_bind {α : Type} (l : List (Option α)) :
    (List.range l.length).map (fun k => l[k]?.bind id) = l := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp [List.getElem?_eq_getElem h₂]

theorem finalValuesAt_of_over {w : WriteSummary} (hno : hasReadCell w.value = false)
    (h : FinalValuesOverAt S E w) : FinalValuesAt S E w := by
  intro L M₀ sz s i hL hs hp hr layout hl view hv f_layout hf idx cid t hg hgd hidx hreads p target heval hp0 hp1
  let rs := w.reads.map fun r => (r.width, r.addr)
  let cell : ℕ → Option (Val 𝕜) := fun j =>
    (rs[j]?).bind fun r => (SymTerm.app1 (.initCell r.1) r.2).evalVal (threadEnv L cid t) M₀
  have hread := fun j (hj : j < w.reads.length) (hc : HoldsIn (threadEnv L cid t) M₀ w.reads[j].cond) =>
    hreads _ (List.getElem_mem hj) hc
  choose! view' hview' f' hf' idx' hidx' a ha ha0 ha1 us hus hload hel using hread
  obtain ⟨v, hv', u, hu, hsame⟩ := h L M₀ sz s i hL hs hp hr layout hl view hv f_layout hf idx cid t hg hgd hidx
    (fun j k => (us j)[k]?.bind id) cell
    (fun j hj r hr hc => by
      obtain rfl : w.reads[j] = r := by rw [List.getElem?_eq_getElem hj] at hr; exact Option.some.inj hr
      refine ⟨?_, view' j hj hc, hview' j hj hc, f' j hj hc, hf' j hj hc, idx' j, hidx' j hj hc, hel j hj hc⟩
      have hai := ha j hj hc
      simp only [evalInt] at hai
      split at hai
      · rename_i z hz
        cases hai
        simp only [cell, rs, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.bind_some,
          SymTerm.evalVal, hz]
        rw [← hus j hj hc, range_map_getElem?_bind]
        simp [Fn1.evalVal, ha0 j hj hc, hload j hj hc]
      · cases hai) p target heval hp0 hp1
  refine ⟨v, ?_, u, hu, hsame⟩
  rw [← hv', evalVal_replaceReads _ _ hno]
  intro j hj
  have hj' : j < w.reads.length := by simpa [rs] using hj
  simp [cell, rs, List.getElem?_eq_getElem hj']

private theorem run_addr_range {span bytes : ℕ} {a : ℤ} {cell : ℕ → ℤ → Width → Prop}
    (hrun : ∀ j < span, ∃ p wt, cell j p wt ∧ span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧
      0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64) (hspan : 0 < span) : 0 ≤ a ∧ a < 2 ^ 64 ∧ 0 < bytes := by
  obtain ⟨p, wt, -, hw, ha, -, -⟩ := hrun 0 hspan
  simp only [Nat.cast_zero, zero_mul, sub_zero] at ha
  exact ⟨by omega, by omega, hw ▸ Nat.mul_pos hspan (Width.bytes_pos wt)⟩

private theorem elem_of_byte {span bytes : ℕ} {a m : ℤ} {cell : ℕ → ℤ → Width → Prop}
    (hrun : ∀ j < span, ∃ p wt, cell j p wt ∧ span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧
      0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64) (hspan : 0 < span) (ham : a ≤ m) (hm : m < a + bytes)
    (hm64 : m < 2 ^ 64) : ∃ j < span, ∃ p wt, cell j p wt ∧ p ≤ m ∧ m < p + wt.bytes := by
  obtain ⟨-, W, -, hW, -, -, -⟩ := hrun 0 hspan
  have hWpos := Width.bytes_pos W
  obtain ⟨j, hj, hjlo, hjhi⟩ : ∃ j < span, (j : ℤ) * W.bytes ≤ m - a ∧ m - a < (j : ℤ) * W.bytes + W.bytes := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = m - a := ⟨(m - a).toNat, by omega⟩
    have h₃ : d / W.bytes < span := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hW]; omega)
    have h₄ := Nat.div_mul_le_self d W.bytes
    have h₅ := Nat.lt_div_mul_add (a := d) hWpos
    generalize d / W.bytes = j at h₃ h₄ h₅
    exact ⟨j, h₃, by omega, by omega⟩
  obtain ⟨p, wt, hcell, hwt, ha, hp0, hp1⟩ := hrun j hj
  have hwW : wt.bytes = W.bytes := Nat.eq_of_mul_eq_mul_left hspan (hwt.trans hW.symm)
  refine ⟨j, hj, p, wt, hcell, ?_⟩
  rw [hwW] at ha hp1 ⊢
  generalize (j : ℤ) * W.bytes = Q at ha hjlo hjhi
  omega

private theorem run_cells {L : Launch 𝕜} {M₀ : Mem 𝕜} {T : Type} {v : TensorLayout T}
    {fv : v.shape.Tensor Layout.Expr} (hfv : v.f_layout = some fv) (hin : v.InMemory S.params S.binding L M₀)
    {idx : List ℤ} {span bytes : ℕ} {a : ℤ} {R : v.shape.Index → ℕ → ℤ → SrcType → Width → Prop}
    (hrun : ∀ j < span, v.shape.InShape (bumpLast idx j) ∧ ∀ e : v.shape.Index, e.toInts = bumpLast idx j →
      ∃ p target w_t, eval S.binding S.params L M₀ (v.var[e] + fv[e]) = some (.pointer p target) ∧
        target.ptxWidth = some w_t ∧ span * w_t.bytes = bytes ∧ a = (p - j * w_t.bytes) % 2 ^ 64 ∧
        R e j p target w_t) :
    ∀ j < span, ∃ p wt, (∃ e : v.shape.Index, e.toInts = bumpLast idx j ∧ v.CellAt S.params S.binding L M₀ e p wt) ∧
      span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
  intro j hj
  obtain ⟨e, he⟩ := (hrun j hj).1.exists_toInts
  obtain ⟨p, target, wt, hev, ht, hw, ha, -⟩ := (hrun j hj).2 e he
  obtain ⟨h0, h1⟩ := hin fv hfv e p target wt hev ht
  exact ⟨p, wt, ⟨e, he, fv, hfv, target, hev, ht⟩, hw, ha, h0, h1⟩

private theorem pad_cells {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {layout} (hl : (S.spec sz).Layout = some layout)
    (hobuf : OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀) {k₀ : ℕ}
    {o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))} (ho : layout.outputs[k₀]? = some o)
    {idx : List ℤ} {span bytes : ℕ} {a : ℤ}
    (hpad : ∀ k < span, ¬ o.shape.InShape (bumpLast idx k) ∧ ∃ p w_t, o.BufferCell S.params S.binding L p w_t ∧
      span * w_t.bytes = bytes ∧ a = (p - k * w_t.bytes) % 2 ^ 64 ∧ (span = 1 ∨ (p - k * w_t.bytes) % bytes = 0) ∧
      ∀ (k' : ℕ) (o' : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o' →
        ∀ (e : o'.shape.Index) (q : ℤ) (wo : Width), o'.CellAt S.params S.binding L M₀ e q wo →
          p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p) :
    ∀ j < span, ∃ p wt, (o.BufferCell S.params S.binding L p wt ∧
      ∀ (k' : ℕ) (o' : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))), layout.outputs[k']? = some o' →
        ∀ (e : o'.shape.Index) (q : ℤ) (wo : Width), o'.CellAt S.params S.binding L M₀ e q wo →
          p + wt.bytes ≤ q ∨ q + wo.bytes ≤ p) ∧
      span * wt.bytes = bytes ∧ a = (p - j * wt.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + wt.bytes ≤ 2 ^ 64 := by
  intro j hj
  obtain ⟨-, p, wt, hcell, hw, ha, -, hfar⟩ := hpad j hj
  obtain ⟨h0, h1⟩ := ((hobuf layout hl k₀ o ho).1 p wt hcell).1
  exact ⟨p, wt, ⟨hcell, hfar⟩, hw, ha, h0, h1⟩

private theorem writes_share_element {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz}
    {w₁ w₂ : WriteSummary} (hw₁ : WriteLands S E L M₀ sz s i w₁) (hw₂ : WriteLands S E L M₀ sz s i w₂)
    (hmem : ViewsInMemory (S.spec sz) S.params S.binding L M₀)
    (hapart : OutputsApart (S.spec sz) S.params S.binding S.stateViews L M₀)
    (hobuf : OutputBuffersPlaced (S.spec sz) S.params S.binding S.stateViews L M₀)
    {cid cid' : Dim3} {t t' : ℕ} {a₁ a₂ : ℤ} (hg : InGrid L E.ntid cid t) (hg' : InGrid L E.ntid cid' t')
    (hg₁ : HoldsIn (threadEnv L cid t) M₀ w₁.guard) (hg₂ : HoldsIn (threadEnv L cid' t') M₀ w₂.guard)
    (ha₁ : evalInt (threadEnv L cid t) M₀ w₁.addr = some a₁)
    (ha₂ : evalInt (threadEnv L cid' t') M₀ w₂.addr = some a₂)
    (hmeet : a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + w₂.bytes ∧ a₂.toNat < a₁.toNat + w₁.bytes))
    {layout} (hl : (S.spec sz).Layout = some layout) :
    (∃ o, layout.outputs[w₁.elem.view]? = some o ∧ w₂.elem.view = w₁.elem.view ∧
      ∃ idx₁, w₁.elem.indicesAt (threadEnv L cid t) M₀ = some idx₁ ∧ (∀ k < w₁.span, o.shape.InShape (bumpLast idx₁ k)) ∧
      ∃ idx₂, w₂.elem.indicesAt (threadEnv L cid' t') M₀ = some idx₂ ∧ (∀ k < w₂.span, o.shape.InShape (bumpLast idx₂ k)) ∧
      ∃ k₁ < w₁.span, ∃ k₂ < w₂.span, bumpLast idx₁ k₁ = bumpLast idx₂ k₂) ∨
    (∃ o₁, layout.outputs[w₁.elem.view]? = some o₁ ∧ ∃ o₂, layout.outputs[w₂.elem.view]? = some o₂ ∧
      ∃ idx₁, w₁.elem.indicesAt (threadEnv L cid t) M₀ = some idx₁ ∧ (∀ k < w₁.span, ¬ o₁.shape.InShape (bumpLast idx₁ k)) ∧
      ∃ idx₂, w₂.elem.indicesAt (threadEnv L cid' t') M₀ = some idx₂ ∧ (∀ k < w₂.span, ¬ o₂.shape.InShape (bumpLast idx₂ k))) := by
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hw₁ cid t hg hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hw₂ cid' t' hg' hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁
  rw [ha₂, Option.some.injEq] at hs₂
  subst hs₁ hs₂
  obtain ⟨m, hma, hmb, hm⟩ : ∃ m, a₁ ≤ m ∧ a₂ ≤ m ∧ (m = a₁ ∨ m = a₂) :=
    ⟨max a₁ a₂, le_max_left _ _, le_max_right _ _, max_choice a₁ a₂⟩
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩ <;> rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  · left
    have hc₁ := run_cells S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
    have hc₂ := run_cells S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_range hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_range hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := elem_of_byte hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := elem_of_byte hc₂ hspan₂ hmb (by omega) (by omega)
    have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
      by_contra hne
      have := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p wv hcv).2.1 w₂.elem.view o₂ ho₂ e₂ q wo hco
        (fun hk hh => hne ⟨hk, hh⟩)
      omega
    obtain ⟨hview, hheq⟩ := hone
    rw [← hview, ho₁, Option.some.injEq] at ho₂
    subst ho₂
    refine ⟨o₁, ho₁, hview.symm, idx₁, hidx₁, fun k hk => (hrun₁ k hk).1, idx₂, hidx₂, fun k hk => (hrun₂ k hk).1,
      k₁, hk₁, k₂, hk₂, ?_⟩
    rw [← he₁, ← he₂, eq_of_heq hheq]
  · exfalso
    have hc₁ := run_cells S hf₁ ((hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)) hrun₁
    have hc₂ := pad_cells S hl hobuf ho₂ hpad₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_range hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_range hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨e₁, he₁, hcv⟩, hp⟩ := elem_of_byte hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨-, hfar⟩, hq⟩ := elem_of_byte hc₂ hspan₂ hmb (by omega) (by omega)
    have := hfar w₁.elem.view o₁ ho₁ e₁ p wv hcv
    omega
  · exfalso
    have hc₁ := pad_cells S hl hobuf ho₁ hpad₁
    have hc₂ := run_cells S hf₂ ((hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂)) hrun₂
    obtain ⟨h0₁, h64₁, hpos₁⟩ := run_addr_range hc₁ hspan₁
    obtain ⟨h0₂, h64₂, hpos₂⟩ := run_addr_range hc₂ hspan₂
    obtain ⟨k₁, hk₁, p, wv, ⟨-, hfar⟩, hp⟩ := elem_of_byte hc₁ hspan₁ hma (by omega) (by omega)
    obtain ⟨k₂, hk₂, q, wo, ⟨e₂, he₂, hco⟩, hq⟩ := elem_of_byte hc₂ hspan₂ hmb (by omega) (by omega)
    have := hfar w₂.elem.view o₂ ho₂ e₂ q wo hco
    omega
  · exact .inr ⟨o₁, ho₁, o₂, ho₂, idx₁, hidx₁, fun k hk => (hpad₁ k hk).1, idx₂, hidx₂, fun k hk => (hpad₂ k hk).1⟩

private theorem oneWriterElems_symm {w₁ w₂ : WriteSummary} (h : OneWriterElems S E w₂ w₁) :
    OneWriterElems S E w₁ w₂ := by
  intro L M₀ sz s i hL hs hp layout hl o ho hv cid cid' t t' hg hg' hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂
    k₁ hk₁ k₂ hk₂ he
  obtain ⟨hi, hsp, hb⟩ := h L M₀ sz s i hL hs hp layout hl o (by rw [hv]; exact ho) hv.symm cid' cid t' t hg' hg
    hg₂ hg₁ idx₂ hi₂ hsh₂ idx₁ hi₁ hsh₁ k₂ hk₂ k₁ hk₁ he.symm
  exact ⟨hi.symm, hsp.symm, hb.symm⟩

private theorem writes_same_first {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz}
    {w₁ w₂ : WriteSummary} (hw₁ : WriteLands S E L M₀ sz s i w₁) (hw₂ : WriteLands S E L M₀ sz s i w₂)
    {cid cid' : Dim3} {t t' : ℕ} {a₁ a₂ : ℤ} (hg : InGrid L E.ntid cid t) (hg' : InGrid L E.ntid cid' t')
    (hg₁ : HoldsIn (threadEnv L cid t) M₀ w₁.guard) (hg₂ : HoldsIn (threadEnv L cid' t') M₀ w₂.guard)
    (ha₁ : evalInt (threadEnv L cid t) M₀ w₁.addr = some a₁)
    (ha₂ : evalInt (threadEnv L cid' t') M₀ w₂.addr = some a₂) (hview : w₂.elem.view = w₁.elem.view)
    (hidx : w₂.elem.indicesAt (threadEnv L cid' t') M₀ = w₁.elem.indicesAt (threadEnv L cid t) M₀)
    {layout} (hl : (S.spec sz).Layout = some layout)
    (hsh : ∀ o, layout.outputs[w₁.elem.view]? = some o → ∀ idx, w₁.elem.indicesAt (threadEnv L cid t) M₀ = some idx →
      o.shape.InShape (bumpLast idx 0)) : a₂ = a₁ := by
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, hspan₁, -, hrun₁⟩ := hw₁ cid t hg hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, hspan₂, -, hrun₂⟩ := hw₂ cid' t' hg' hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁
  rw [ha₂, Option.some.injEq] at hs₂
  subst hs₁ hs₂
  rw [hview, ho₁, Option.some.injEq] at ho₂
  subst ho₂
  rw [hf₁, Option.some.injEq] at hf₂
  subst hf₂
  rw [hidx, hidx₁, Option.some.injEq] at hidx₂
  subst hidx₂
  have hin := hsh o₁ ho₁ idx₁ hidx₁
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩
  swap; · exact absurd hin (hpad₁ 0 hspan₁).1
  rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  swap; · exact absurd hin (hpad₂ 0 hspan₂).1
  obtain ⟨e, he⟩ := (hrun₁ 0 hspan₁).1.exists_toInts
  obtain ⟨p, target, wt, hev, -, -, hs, -⟩ := (hrun₁ 0 hspan₁).2 e he
  obtain ⟨p', target', wt', hev', -, -, hs', -⟩ := (hrun₂ 0 hspan₂).2 e he
  rw [hev, Option.some.injEq] at hev'
  cases hev'
  rw [hs, hs']
  simp

private theorem runsOverPadding_of {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {layout}
    (hl : (S.spec sz).Layout = some layout)
    {w : WriteSummary} {cid : Dim3} {t : ℕ}
    {o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))} {idx : List ℤ}
    (ho : layout.outputs[w.elem.view]? = some o) (hi : w.elem.indicesAt (threadEnv L cid t) M₀ = some idx)
    (hp : ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)) : RunsOverPadding S L M₀ sz w cid t := by
  intro layout' hl' o' ho' idx' hi'
  rw [hl, Option.some.injEq] at hl'; subst hl'
  rw [ho, Option.some.injEq] at ho'; subst ho'
  rw [hi, Option.some.injEq] at hi'; subst hi'
  exact hp

theorem oneWriter_of_elems (hlayout : ∀ sz, ∃ layout, (S.spec sz).Layout = some layout)
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      OneWriterElems S E E.writes[n₁] E.writes[n₂])
    (hpad : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      OneWriterPadding S E E.writes[n₁] E.writes[n₂]) : OneWriter S E := by
  intro L M₀ sz s i hL hs hp hplaced w₁ hw₁ w₂ hw₂ cid cid' t t' a₁ a₂ hg hg' hg₁ hg₂ ha₁ ha₂ hmeet
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨layout, hl⟩ := hlayout sz
  rcases writes_share_element S E (hwl w₁ hw₁) (hwl w₂ hw₂) hmem hapart hobuf hg hg' hg₁ hg₂ ha₁ ha₂ hmeet hl with
    ⟨o, ho, hview, idx₁, hi₁, hsh₁, idx₂, hi₂, hsh₂, k₁, hk₁, k₂, hk₂, he⟩ |
    ⟨o₁, ho₁, o₂, ho₂, idx₁, hi₁, hpad₁, idx₂, hi₂, hpad₂⟩
  · have hrun : idx₂ = idx₁ ∧ w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes := by
      obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
      obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
      rcases Nat.le_total n₁ n₂ with hle | hle
      · exact hpair n₁ n₂ h₁ h₂ hle L M₀ sz s i hL hs hp layout hl o ho hview cid cid' t t' hg hg' hg₁ hg₂
          idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
      · exact oneWriterElems_symm S E (hpair n₂ n₁ h₂ h₁ hle) L M₀ sz s i hL hs hp layout hl o ho hview cid cid' t t'
          hg hg' hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
    obtain ⟨hidx, hsp, hb⟩ := hrun
    have hind : w₂.elem.indicesAt (threadEnv L cid' t') M₀ = w₁.elem.indicesAt (threadEnv L cid t) M₀ := by
      rw [hi₁, hi₂, hidx]
    refine ⟨?_, hb, .inl ⟨hsp, hview, hind⟩⟩
    have hsh : ∀ o', layout.outputs[w₁.elem.view]? = some o' → ∀ idx, w₁.elem.indicesAt (threadEnv L cid t) M₀ = some idx →
        o'.shape.InShape (bumpLast idx 0) := by
      intro o' ho' idx hidx'
      rw [ho, Option.some.injEq] at ho'; subst ho'
      rw [hi₁, Option.some.injEq] at hidx'; subst hidx'
      exact hsh₁ 0 (by omega)
    rw [writes_same_first S E (hwl w₁ hw₁) (hwl w₂ hw₂) hg hg' hg₁ hg₂ ha₁ ha₂ hview hind hl hsh]
  · have hplaced : WritesPlaced S E L M₀ sz s i := ⟨hmem, hapart, hobuf, hwl⟩
    have hrp₁ := runsOverPadding_of S hl ho₁ hi₁ hpad₁
    have hrp₂ := runsOverPadding_of S hl ho₂ hi₂ hpad₂
    obtain ⟨n₁, h₁, rfl⟩ := List.getElem_of_mem hw₁
    obtain ⟨n₂, h₂, rfl⟩ := List.getElem_of_mem hw₂
    rcases Nat.le_total n₁ n₂ with hle | hle
    · obtain ⟨ha, hb⟩ := hpad n₁ n₂ h₁ h₂ hle L M₀ sz s i hL hs hp hplaced layout hl o₁ ho₁ o₂ ho₂
        cid cid' t t' a₁ a₂ hg hg' hg₁ hg₂ ha₁ ha₂ idx₁ hi₁ hpad₁ idx₂ hi₂ hpad₂ hmeet
      exact ⟨ha, hb, .inr ⟨hrp₁, hrp₂⟩⟩
    · obtain ⟨ha, hb⟩ := hpad n₂ n₁ h₂ h₁ hle L M₀ sz s i hL hs hp hplaced layout hl o₂ ho₂ o₁ ho₁
        cid' cid t' t a₂ a₁ hg' hg hg₂ hg₁ ha₂ ha₁ idx₂ hi₂ hpad₂ idx₁ hi₁ hpad₁
        (hmeet.elim (fun h => .inl h.symm) fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩)
      exact ⟨ha.symm, hb.symm, .inr ⟨hrp₁, hrp₂⟩⟩

/-- Two aligned runs of length `s` (`s ∣ last₁`, `s ∣ last₂`) that share any bumped element
(`bumpLast idx₁ k₁ = bumpLast idx₂ k₂` with `k₁, k₂ < s`) must start at the exact same index. -/
theorem eq_of_bumpLast_aligned {s : Nat} :
    ∀ {idx₁ idx₂ : List ℤ} {k₁ k₂ : Nat},
      idx₁ ≠ [] → idx₂ ≠ [] →
      (s : ℤ) ∣ idx₁.getLastD 0 → (s : ℤ) ∣ idx₂.getLastD 0 →
      k₁ < s → k₂ < s →
      bumpLast idx₁ k₁ = bumpLast idx₂ k₂ →
      idx₂ = idx₁
  | [], _, _, _, h₁, _, _, _, _, _, _ => absurd rfl h₁
  | _, [], _, _, _, h₂, _, _, _, _, _ => absurd rfl h₂
  | [x], [y], k₁, k₂, _, _, hd₁, hd₂, hk₁, hk₂, he => by
    simp only [bumpLast, List.cons.injEq, and_true] at he
    simp only [List.getLastD_cons, List.getLastD_nil] at hd₁ hd₂
    obtain ⟨q₁, hq₁⟩ := hd₁
    obtain ⟨q₂, hq₂⟩ := hd₂
    have hq : q₁ = q₂ := by
      by_contra hne
      rcases (show q₁ ≤ q₂ - 1 ∨ q₂ ≤ q₁ - 1 by omega) with h | h <;> nlinarith
    rw [hq] at hq₁
    have hxy : y = x := by omega
    rw [hxy]
  | [x], _ :: _ :: ds, _, _, _, _, _, _, _, _, he => by cases ds <;> simp [bumpLast] at he
  | _ :: _ :: bs, [y], _, _, _, _, _, _, _, _, he => by cases bs <;> simp [bumpLast] at he
  | a :: b :: bs, c :: d :: ds, k₁, k₂, _, _, hd₁, hd₂, hk₁, hk₂, he => by
    simp only [bumpLast, List.cons.injEq] at he
    have hrest := eq_of_bumpLast_aligned (idx₁ := b :: bs) (idx₂ := d :: ds)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hd₁ hd₂ hk₁ hk₂ he.2
    rw [he.1, hrest]

/-- General zero-`LoweredSpec` `OneWriterElems` for any pair of writes whose starting element
indices are aligned to their common `span = s` and have common `bytes = b`. -/
theorem oneWriterElems_of_aligned_runs {w₁ w₂ : WriteSummary} {s b : Nat}
    (hsp₁ : w₁.span = s) (hsp₂ : w₂.span = s) (hb₁ : w₁.bytes = b) (hb₂ : w₂.bytes = b)
    (h₁ : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cid : Dim3) (t : Nat) (idx : List ℤ),
      InGrid L E.ntid cid t → w₁.elem.indicesAt (threadEnv L cid t) M₀ = some idx →
      idx ≠ [] ∧ (s : ℤ) ∣ idx.getLastD 0)
    (h₂ : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cid : Dim3) (t : Nat) (idx : List ℤ),
      InGrid L E.ntid cid t → w₂.elem.indicesAt (threadEnv L cid t) M₀ = some idx →
      idx ≠ [] ∧ (s : ℤ) ∣ idx.getLastD 0) :
    OneWriterElems S E w₁ w₂ := by
  intro L M₀ sz s_st i hL hS hpre layout hlay o ho hview cid cid' t t' hg hg' _ _
    idx₁ hi₁ _ idx₂ hi₂ _ k₁ hk₁ k₂ hk₂ he
  obtain ⟨hne₁, hd₁⟩ := h₁ L M₀ cid t idx₁ hg hi₁
  obtain ⟨hne₂, hd₂⟩ := h₂ L M₀ cid' t' idx₂ hg' hi₂
  refine ⟨eq_of_bumpLast_aligned hne₁ hne₂ hd₁ hd₂ (hsp₁ ▸ hk₁) (hsp₂ ▸ hk₂) he,
    by omega, by omega⟩

/-- General `OneWriter` composition when every guarded write lands on at least one in-shape
output element (so the padding branch is vacuously impossible across all write pairs). -/
theorem oneWriter_of_elems_noPadding (hlayout : ∀ sz, ∃ layout, (S.spec sz).Layout = some layout)
    (hpair : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < E.writes.length) (h₂ : n₂ < E.writes.length), n₁ ≤ n₂ →
      OneWriterElems S E E.writes[n₁] E.writes[n₂])
    (hnopad : ∀ w ∈ E.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
      E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
      ∀ layout, (S.spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t → HoldsIn (threadEnv L cid t) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (threadEnv L cid t) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k)) :
    OneWriter S E := by
  refine oneWriter_of_elems S E hlayout hpair ?_
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i hL hS hpre _ layout hlay o₁ ho₁ _ _ cid _ t _ _ _ hg _ hg₁ _ _ _
    idx₁ hi₁ hpad₁ _ _ _ _
  obtain ⟨k, hk, hsh⟩ :=
    hnopad E.writes[n₁] (List.getElem_mem h₁) L M₀ sz s i hL hS hpre layout hlay o₁ ho₁ cid t hg hg₁ idx₁ hi₁
  exact absurd hsh (hpad₁ k hk)

end KernelSummary

theorem KernelSummary.LaunchFits.intParam_facts {E : KernelSummary} {block : Dim3} {L : Launch 𝕜}
    {off : Nat} {w : Width}
    (hL : E.LaunchFits block L) (hmem : (off, w) ∈ E.params) (hint : E.isIntParam off w = true) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  obtain ⟨hpf, h0, hlt⟩ := KernelSummary.LaunchFits.param_int_of_true (hL.2.2.2.2.2 (off, w) hmem) hint
  exact ⟨load_param_of_fits hpf, intAt?_param hpf, h0, hlt⟩

omit [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem eval_add_ptr_int {binding : Binding} {params : List Frontend.Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {base off : Spec.Layout.Expr} {p k : ℤ} {target : SrcType} {w_t : Width}
    (hb : eval binding params L M₀ base = some (.pointer p target))
    (ho : eval binding params L M₀ off = some (.int k))
    (hw : target.ptxWidth = some w_t) :
    eval binding params L M₀ (base + off) = some (.pointer (p + k * w_t.bytes) target) := by
  change eval binding params L M₀ (.add base off) = _
  simp only [eval, hb, ho, Option.bind_eq_bind, Option.bind_some, SrcValue.add, hw]

omit [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem eval_add_int {binding : Binding} {params : List Frontend.Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Spec.Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M₀ a = some (.int x))
    (hb : eval binding params L M₀ b = some (.int y)) :
    eval binding params L M₀ (a + b) = some (.int (x + y)) := by
  change eval binding params L M₀ (.add a b) = _
  simp only [eval, ha, hb, Option.bind_eq_bind, Option.bind_some, SrcValue.add]

omit [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem eval_mul_int {binding : Binding} {params : List Frontend.Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Spec.Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M₀ a = some (.int x))
    (hb : eval binding params L M₀ b = some (.int y)) :
    eval binding params L M₀ (a * b) = some (.int (x * y)) := by
  change eval binding params L M₀ (.mul a b) = _
  simp only [eval, ha, hb, Option.bind_eq_bind, Option.bind_some, SrcValue.mul]

end SummaryGoals

section ToleranceHelpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

private theorem srcValue_same_toReal_eq {stored exact : Option (SrcValue 𝕜)}
    (h : SrcValue.Same stored exact) : stored.bind SrcValue.toReal? = exact.bind SrcValue.toReal? := by
  unfold SrcValue.Same at h
  split at h
  · subst h; rfl
  · subst h; rfl
  · rw [h]

private theorem lookup_elementMetByEqual :
    ∀ {choices : List (Numerics.FloatFormat × Tolerance)} {format : Numerics.FloatFormat} {choice : Tolerance},
      List.lookup format choices = some choice → (choices.all fun c => c.2.elementMetByEqual) = true →
      choice.elementMetByEqual = true
  | [], _, _, h, _ => by simp [List.lookup] at h
  | (_, _) :: rest, _, _, h, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold List.lookup at h
    split at h
    · cases h; exact hall.1
    · exact lookup_elementMetByEqual (choices := rest) h hall.2

/-- Elements equal to the spec's (`SrcValue.Same`) meet any tolerance with `MetByEqual`. -/
theorem tolerance_holds_of_same {ι : Type} [Fintype ι] {tol : Option Tolerance}
    (htol : tol.all Tolerance.MetByEqual = true) {stored exact scale : ι → Option (SrcValue 𝕜)}
    {format : ι → Option Numerics.FloatFormat}
    (h : ∀ i, SrcValue.Same (stored i) (exact i)) : Tolerance.Holds tol stored exact scale format := by
  have hr : ∀ i, (stored i).bind SrcValue.toReal? = (exact i).bind SrcValue.toReal? :=
    fun i => srcValue_same_toReal_eq (h i)
  have hreals : ∀ i, if ((exact i).bind SrcValue.toReal?).isSome then ((stored i).bind SrcValue.toReal?).isSome = true
      else SrcValue.Same (stored i) (exact i) := by
    intro i
    split
    · rwa [hr i]
    · exact h i
  rcases tol with _ | t
  · exact h
  simp only [Option.all_some] at htol
  cases t with
  | allclose atol rtol =>
    simp only [Tolerance.MetByEqual, Tolerance.elementMetByEqual, Bool.and_eq_true, decide_eq_true_eq] at htol
    simp only [Tolerance.Holds]
    refine ⟨hreals, fun i => ?_⟩
    simp only [hr, sub_self, abs_zero]
    exact add_nonneg (by exact_mod_cast htol.1) (mul_nonneg (by exact_mod_cast htol.2) (abs_nonneg _))
  | relMax maxtol rmstol =>
    simp only [Tolerance.Holds]
    refine ⟨hreals, fun i => ?_, ?_⟩
    · simp only [hr, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (sq_nonneg _) (le_max_of_le_right (sq_nonneg _))
    · simp only [hr, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        Finset.sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  | calcDiff δ =>
    simp only [Tolerance.MetByEqual, decide_eq_true_eq] at htol
    simp only [Tolerance.Holds]
    refine ⟨hreals, ?_⟩
    simp only [hr, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (by exact_mod_cast htol) (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  | scaled tol floor =>
    simp only [Tolerance.MetByEqual, Tolerance.elementMetByEqual, Bool.and_eq_true, decide_eq_true_eq] at htol
    simp only [Tolerance.Holds]
    refine ⟨hreals, fun i => ?_⟩
    simp only [hr, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (by exact_mod_cast htol.1) (abs_nonneg _)) (by exact_mod_cast htol.2)
  | intermediate => exact h
  | byFormat choices =>
    simp only [Tolerance.MetByEqual] at htol
    simp only [Tolerance.Holds]
    refine ⟨hreals, fun i => ?_⟩
    rcases hf : format i with _ | f
    · simp only [Option.bind_none, hr]
    · simp only [Option.bind_some]
      rcases hl : List.lookup f choices with _ | choice
      · simp only [hr]
      · have hc := lookup_elementMetByEqual hl htol
        cases choice with
        | allclose atol rtol =>
          simp only [Tolerance.elementMetByEqual, Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [hr, sub_self, abs_zero]
          exact add_nonneg (by exact_mod_cast hc.1) (mul_nonneg (by exact_mod_cast hc.2) (abs_nonneg _))
        | scaled tol floor =>
          simp only [Tolerance.elementMetByEqual, Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [hr, sub_self, abs_zero]
          exact add_nonneg (mul_nonneg (by exact_mod_cast hc.1) (abs_nonneg _)) (by exact_mod_cast hc.2)
        | intermediate => simp only [hr]
        | relMax _ _ | calcDiff _ | byFormat _ => simp [Tolerance.elementMetByEqual] at hc

end ToleranceHelpers

/-! ## 7. Value-Stripped Structural Skeletons (`KernelSummary.stripValues`) & `finalMem` Composition -/

/-- Drop value and read-list payloads from a `WriteSummary`, keeping all structural fields intact. -/
def WriteSummary.stripValues (w : WriteSummary) : WriteSummary :=
  { w with value := .unknown, reads := [] }

/-- Drop value and read-list payloads from a `KernelSummary`, keeping `ntid`, `params`,
and all structural write fields intact. -/
def KernelSummary.stripValues (E : KernelSummary) : KernelSummary :=
  { E with writes := E.writes.map WriteSummary.stripValues }

theorem isIntParam_stripValues_of_false {E : KernelSummary} {off : Nat} {w : Width}
    (h : E.isIntParam off w = false) : E.stripValues.isIntParam off w = false := by
  unfold KernelSummary.isIntParam at h ⊢
  simp only [KernelSummary.stripValues, List.any_eq_false, List.mem_map] at h ⊢
  rintro _ ⟨wr, hwr, rfl⟩
  have hw := h wr hwr
  simp only [WriteSummary.stripValues, List.any_nil, Bool.or_false]
  exact fun ha => hw (Bool.or_eq_true_iff.mpr (Or.inl ha))

theorem launchFits_stripValues {𝕜 : Type} {E : KernelSummary} {block : Dim3} {L : Launch 𝕜}
    (h : E.LaunchFits block L) : E.stripValues.LaunchFits block L := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  intro p hp
  rcases h.2.2.2.2.2 p hp with hint | ⟨hfalse, hnum⟩
  · exact Or.inl hint
  · exact Or.inr ⟨isIntParam_stripValues_of_false hfalse, hnum⟩

/-- Minimal single-read skeleton keeping `E.ntid`, `E.params`, and a single read `r` so every
integer parameter used by `r` remains `isIntParam = true` without unfolding `E.writes`. -/
def KernelSummary.stripToReadOnly (E : KernelSummary) (r : ValueRead) : KernelSummary :=
  { E with writes := [{
      guard := .const 1, addr := .unknown, bytes := 0, span := 0, value := .unknown,
      elem := { view := 0, indices := [] }, reads := [r], writerCta := [], writerThread := .unknown }] }

theorem isIntParam_stripToReadOnly_of_false {E : KernelSummary} {w : WriteSummary} {r : ValueRead}
    (hw : w ∈ E.writes) (hr : r ∈ w.reads) {off : Nat} {wid : Width}
    (h : E.isIntParam off wid = false) :
    (E.stripToReadOnly r).isIntParam off wid = false := by
  unfold KernelSummary.isIntParam at h ⊢
  simp only [KernelSummary.stripToReadOnly, List.any_eq_false, List.mem_singleton] at h ⊢
  rintro _ rfl
  have hwf := h w hw
  simp only [usesParamAsInt, Bool.false_or, List.any_nil, Bool.or_false,
    List.any_eq_true, List.mem_singleton]
  rintro ⟨r', hr', huse⟩
  rw [hr'] at huse
  exact hwf (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r, hr, huse⟩)))

theorem launchFits_stripToReadOnly {𝕜 : Type} {E : KernelSummary} {w : WriteSummary} {r : ValueRead}
    {block : Dim3} {L : Launch 𝕜}
    (hw : w ∈ E.writes) (hr : r ∈ w.reads)
    (h : E.LaunchFits block L) : (E.stripToReadOnly r).LaunchFits block L := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  intro p hp
  rcases h.2.2.2.2.2 p hp with hint | ⟨hfalse, hnum⟩
  · exact Or.inl hint
  · exact Or.inr ⟨isIntParam_stripToReadOnly_of_false hw hr hfalse, hnum⟩

section StripAndFinalMem
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

omit [IsStrictOrderedRing 𝕜] in
theorem writesLandAt_of_stripValues {S : MemSpec 𝕜} {E : KernelSummary} {w : WriteSummary}
    (h : E.stripValues.WritesLandAt S w.stripValues) : E.WritesLandAt S w :=
  fun L M₀ sz s i hL hS hpre => h L M₀ sz s i (launchFits_stripValues hL) hS hpre

omit [IsStrictOrderedRing 𝕜] in
theorem writesLand_of_stripValues {S : MemSpec 𝕜} {E : KernelSummary}
    (h : E.stripValues.WritesLand S) : E.WritesLand S :=
  fun L M₀ sz s i hL hS hpre w hw =>
    h L M₀ sz s i (launchFits_stripValues hL) hS hpre w.stripValues (List.mem_map_of_mem hw)

omit [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem outputPlaces_of_stripValues {S : MemSpec 𝕜} {E : KernelSummary}
    (h : E.stripValues.OutputPlaces S) : E.OutputPlaces S :=
  fun L M₀ M₁ sz s i hL hS hpre => h L M₀ M₁ sz s i (launchFits_stripValues hL) hS hpre

omit [IsStrictOrderedRing 𝕜] in
theorem elementsWritten_of_stripValues {S : MemSpec 𝕜} {E : KernelSummary}
    (h : E.stripValues.ElementsWritten S) : E.ElementsWritten S := by
  intro L M₀ sz s i hL hS hpre layout hlay k view hview idx
  obtain ⟨w', hw', hrest⟩ :=
    h L M₀ sz s i (launchFits_stripValues hL) hS hpre layout hlay k view hview idx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  exact ⟨w, hw, hrest⟩

omit [IsStrictOrderedRing 𝕜] in
theorem oneWriter_of_stripValues {S : MemSpec 𝕜} {E : KernelSummary}
    (h : E.stripValues.OneWriter S) : E.OneWriter S := by
  intro L M₀ sz s i hL hS hpre hwp w₁ hw₁ w₂ hw₂ cid cid' t t' a₁ a₂
  have hwp' : KernelSummary.WritesPlaced S E.stripValues L M₀ sz s i :=
    ⟨hwp.1, hwp.2.1, hwp.2.2.1, fun w' hw' => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
      exact hwp.2.2.2 w hw⟩
  exact h L M₀ sz s i (launchFits_stripValues hL) hS hpre hwp'
    w₁.stripValues (List.mem_map_of_mem hw₁) w₂.stripValues (List.mem_map_of_mem hw₂) cid cid' t t' a₁ a₂

omit [IsStrictOrderedRing 𝕜] in
/-- Write summary `w` runs in thread `t` of CTA `cid` at launch `L` from `M₀` and stores at `a`. -/
def WriteSummary.RunsAt (w : WriteSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜) (ntid : Nat)
    (cid : Dim3) (t : Nat) (a : Addr) : Prop :=
  InGrid L ntid cid t ∧ HoldsIn (threadEnv L cid t) M₀ w.guard ∧
    (evalInt (threadEnv L cid t) M₀ w.addr).map Int.toNat = some a

omit [IsStrictOrderedRing 𝕜] in
/-- Cell stored by write summary `w` in thread `t` of CTA `cid`. -/
def WriteSummary.cellAt (w : WriteSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜) (cid : Dim3) (t : Nat) :
    Option (Cell 𝕜) := do
  pure ⟨← widthOfBytes w.bytes, ← w.value.evalVal (threadEnv L cid t) M₀⟩

omit [IsStrictOrderedRing 𝕜] in
/-- Write summary `w` runs in thread `t` of CTA `cid` and overlaps bytes `[a, a + n)`. -/
def WriteSummary.Overlaps (w : WriteSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜) (ntid : Nat)
    (cid : Dim3) (t : Nat) (a n : Nat) : Prop :=
  ∃ b : Nat, w.RunsAt L M₀ ntid cid t b ∧ b < a + n ∧ a < b + w.bytes

open Classical in
omit [IsStrictOrderedRing 𝕜] in
/-- Composed memory of a `KernelSummary` at launch `L` from initial memory `M₀`. -/
noncomputable def KernelSummary.finalMem (E : KernelSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜) : CellFnMem 𝕜 where
  cell a :=
    if h : ∃ x : WriteSummary × Dim3 × Nat, x.1 ∈ E.writes ∧ x.1.RunsAt L M₀ E.ntid x.2.1 x.2.2 a then
      let x := Classical.choose h
      x.1.cellAt L M₀ x.2.1 x.2.2
    else match M₀.rd a with
      | some c =>
        if ∃ x : WriteSummary × Dim3 × Nat, x.1 ∈ E.writes ∧ x.1.Overlaps L M₀ E.ntid x.2.1 x.2.2 a c.w.bytes then none
        else some c
      | none => none

omit [IsStrictOrderedRing 𝕜] in
theorem KernelSummary.finalMem_cell_of_runs {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {w : WriteSummary} {cid : Dim3} {t : Nat} {a : Addr}
    (hw : w ∈ E.writes) (hruns : w.RunsAt L M₀ E.ntid cid t a) :
    ∃ w' ∈ E.writes, ∃ cid' t', w'.RunsAt L M₀ E.ntid cid' t' a ∧
      (E.finalMem L M₀).cell a = w'.cellAt L M₀ cid' t' := by
  have hex : ∃ x : WriteSummary × Dim3 × Nat, x.1 ∈ E.writes ∧ x.1.RunsAt L M₀ E.ntid x.2.1 x.2.2 a :=
    ⟨(w, cid, t), hw, hruns⟩
  obtain ⟨hxw, hxruns⟩ := Classical.choose_spec hex
  exact ⟨_, hxw, _, _, hxruns, by simp only [KernelSummary.finalMem, dite_eq_left_of_eq_true (eq_true hex)]⟩

omit [IsStrictOrderedRing 𝕜] in
theorem KernelSummary.finalMem_inside {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {w : WriteSummary} {cid : Dim3} {t : Nat} {a n : Nat}
    (hw : w ∈ E.writes) (hruns : w.RunsAt L M₀ E.ntid cid t a) (hn : 0 < n) (hnb : n < w.bytes)
    (honly : ∀ w' ∈ E.writes, ∀ cid' t' (b : Nat), w'.RunsAt L M₀ E.ntid cid' t' b →
      b < a + w.bytes → a < b + w'.bytes → b = a) :
    (E.finalMem L M₀).cell (a + n) = none := by
  simp only [KernelSummary.finalMem]
  split
  · rename_i hex
    obtain ⟨hxw, hxruns⟩ := Classical.choose_spec hex
    have := honly _ hxw _ _ (a + n) hxruns (by omega) (by omega)
    omega
  · split
    · rename_i c _
      split
      · rfl
      · rename_i hnot
        exact absurd ⟨(w, cid, t), hw, a, hruns, (by omega : a < a + n + c.w.bytes),
          (by omega : a + n < a + w.bytes)⟩ hnot
    · rfl

theorem absent_eq_false_of_isSome {α : Type} [Spec.HasSpecEntryType α] {x : α}
    (h : (⌞x⌟ : Option (SrcValue 𝕜)).isSome = true) :
    Spec.Lowering.absent (𝕜 := 𝕜) x = false := by
  unfold Spec.Lowering.absent
  cases h' : (⌞x⌟ : Option (SrcValue 𝕜)) <;> simp [h'] at h ⊢

theorem srcValue_eq_none_of_absent {α : Type} [Spec.HasSpecEntryType α] {x : α}
    (h : Spec.Lowering.absent (𝕜 := 𝕜) x = true) :
    (⌞x⌟ : Option (SrcValue 𝕜)) = none := by
  unfold Spec.Lowering.absent at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.2

set_option maxHeartbeats 1200000 in
/-- Sorry-free, zero-`Check` summary-level composition: `E.finalMem L M₀` meets `post` and `frame`
whenever all `KernelSummary` goals hold and every `span = 1` read targets a non-absent element. -/
theorem KernelSummary.post_of_goals_complete
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)} {E : KernelSummary}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hplaces : E.OutputPlaces (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hall : E.ElementsWritten (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hone : E.OneWriter (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hval : E.FinalValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hspan1_present : ∀ L M₀ sz s i, E.LaunchFits block L →
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).Specialized L →
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, ∀ r ∈ w.reads, r.span = 1 →
        ∀ cid t, InGrid L E.ntid cid t → HoldsIn (threadEnv L cid t) M₀ w.guard →
          HoldsIn (threadEnv L cid t) M₀ r.cond →
          ∀ layout, (spec sz).Layout = some layout →
            ∀ view', layout.inputs[r.elem.view]? = some view' →
              ∀ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' →
                ∀ e : view'.shape.Index, e.toInts = bumpLast idx' 0 →
                  Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false)
    (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (hL : E.LaunchFits block L) (hcells : MemRead.CellsDisjoint M₀) (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post L M₀ (E.finalMem L M₀) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame L M₀ (E.finalMem L M₀) := by
  dsimp only [MemSpec.of, MemSpec.HasViewForms, ViewForms, KernelSummary.WritesLand, KernelSummary.WriteLands,
    KernelSummary.ReadsLand, KernelSummary.WriteReadsLand, KernelSummary.OutputPlaces,
    KernelSummary.ElementsWritten, KernelSummary.OneWriter, KernelSummary.OneWriterWith,
    KernelSummary.FinalValues, KernelSummary.WriteValues]
    at hforms hland hreads hplaces hall hone hval hpre ⊢
  obtain ⟨-, -, hspec, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  have hsameCell : ∀ (sz : Sizes) (s : State sz) (i : In sz), (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, ∀ cid t a, w.RunsAt L M₀ E.ntid cid t a →
      ∀ w' ∈ E.writes, ∀ cid' t' (b : Nat), w'.RunsAt L M₀ E.ntid cid' t' b → b = a ∨ (b < a + w.bytes ∧ a < b + w'.bytes) →
        b = a ∧ w'.bytes = w.bytes ∧
          ((w'.span = w.span ∧ w'.elem.view = w.elem.view ∧
            w'.elem.indicesAt (threadEnv L cid' t') M₀ = w.elem.indicesAt (threadEnv L cid t) M₀) ∨
           (KernelSummary.RunsOverPadding (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) L M₀ sz w cid t ∧
            KernelSummary.RunsOverPadding (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) L M₀ sz w' cid' t')) := by
    intro sz s i hp w hw cid t a ⟨hg, hgd, ha⟩ w' hw' cid' t' b ⟨hg', hgd', hb⟩ hmeet
    obtain ⟨a₁, ha₁, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨a₂, ha₂, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨he, hrest⟩ := hone L M₀ sz s i hL hspec hp ⟨(hmem sz s i hp).1, (hmem sz s i hp).2.1,
      (hmem sz s i hp).2.2.2.2.2.2, hland L M₀ sz s i hL hspec hp⟩ w hw w' hw' cid cid' t t' a₁ a₂ hg hg' hgd hgd' ha₁ ha₂
      (hmeet.elim (fun h => .inl h.symm) fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩)
    exact ⟨he, hrest⟩
  refine ⟨fun sz s i hp => ?_, fun (a : ℕ) ha => ?_⟩
  · obtain ⟨layout, hlayout, hins, houts⟩ := hforms sz
    have hlayout' : (spec sz).Layout = some layout := hlayout
    have hp' := hp
    simp only [LoweredSpec.of, hlayout'] at hp' ⊢
    simp only [lower]
    intro view hview'
    have hview := (List.mem_filter.mp hview').1
    obtain ⟨hfs, htol⟩ := houts view hview
    obtain ⟨f_layout, hf⟩ := Option.isSome_iff_exists.mp hfs
    refine tolerance_holds_of_same htol fun idx => ?_
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hview
    obtain ⟨w, hw, hwk, cid, t, -, hgrid, hguard, hjlt, hidx⟩ := hall L M₀ sz s i hL hspec hp layout hlayout k view hk idx
    obtain ⟨first, hfirst, hbump⟩ := Option.map_eq_some_iff.mp hidx
    obtain ⟨view', hview', f', hf', first', hfirst', start, hstart, hspan, hcellw, hrun⟩ :=
      hland L M₀ sz s i hL hspec hp w hw cid t hgrid hguard layout hlayout
    rw [hwk, hk, Option.some.injEq] at hview'
    subst hview'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hfirst, Option.some.injEq] at hfirst'
    subst hfirst'
    rcases hrun with hrun | ⟨-, hpad⟩
    swap
    · exact absurd (by rw [hbump]; exact Spec.Shape.inShape_toInts idx) (hpad _ hjlt).1
    obtain ⟨-, hat⟩ := hrun _ hjlt
    obtain ⟨p, target, w_t, heval, hw_t, hbytes, hstartj, -⟩ := hat idx hbump.symm
    obtain ⟨hshape₀, hat₀⟩ := hrun 0 (by omega)
    obtain ⟨idx₀, hidx₀⟩ := hshape₀.exists_toInts
    obtain ⟨p₀, target₀, w_t₀, heval₀, hw_t₀, hbytes₀, hstart₀, halign₀⟩ := hat₀ idx₀ hidx₀
    have hwt : w_t₀ = w_t := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan (hbytes₀.trans hbytes.symm))
    subst hwt
    have hin := ((hmem sz s i hp).1 layout hlayout).2 view hview f_layout hf
    obtain ⟨h0, hlt⟩ := hin idx p target w_t₀ heval hw_t
    obtain ⟨h0₀, hlt₀⟩ := hin idx₀ p₀ target₀ w_t₀ heval₀ hw_t₀
    obtain ⟨hs, hpk⟩ := run_places hspan hcellw hjlt hbytes ⟨h0₀, hlt₀⟩ ⟨h0, hlt⟩ hstart₀ hstartj halign₀
    have hrd : ∀ w ∈ E.writes, ∀ cid t, InGrid L E.ntid cid t → HoldsIn (threadEnv L cid t) M₀ w.guard →
        ∀ r ∈ w.reads, HoldsIn (threadEnv L cid t) M₀ r.cond →
        ∃ view', layout.inputs[r.elem.view]? = some view' ∧ ∃ f', view'.f_layout = some f' ∧
        ∃ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' ∧
        ∃ a, evalInt (threadEnv L cid t) M₀ r.addr = some a ∧ 0 ≤ a ∧ a < 2 ^ 64 ∧
        ∃ us : List (Option (Val 𝕜)), us.length = r.span ∧ MemRead.load M₀ a.toNat r.width = valOfElements us ∧
        ∀ k < r.span, ∃ e : view'.shape.Index, e.toInts = bumpLast idx' k ∧ ∃ p target,
          eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer p target) ∧
          SrcValue.Same ((us[k]?.bind id).bind target.decode) ⌞(view'.tensor (s, i))[e]⌟ := by
      intro w hw cid t hgrid hguard r hr hcond
      obtain ⟨view', hv', f', hf'', idx', hidx', start', hstart', hrspan, hrun'⟩ :=
        hreads L M₀ sz s i hL hspec hp w hw r hr cid t hgrid hguard hcond layout hlayout
      have hin' : view' ∈ layout.inputs := List.mem_of_getElem? hv'
      have hexact : ∀ (e : view'.shape.Index) p target,
          Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false →
          eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer p target) →
          SrcValue.Same (read M₀ p target) ⌞(view'.tensor (s, i))[e]⌟ := by
        intro e p target habs heval'
        have hexact := hp'.2
        simp only [lower] at hexact
        have hv := hexact view' hin'
        rw [hins view' hin', Tolerance.holds_none] at hv
        have := hv e
        simp only [habs, Bool.false_eq_true, ↓reduceIte, hf'', heval'] at this
        exact this
      have hinm := ((hmem sz s i hp).1 layout hlayout).1 view' hin' f' hf''
      obtain ⟨hshape₀', hat₀'⟩ := hrun' 0 (by omega)
      obtain ⟨e₀, he₀⟩ := hshape₀'.exists_toInts
      obtain ⟨q₀, tq, w_q, hevalq, hw_q, hbytesq, hsq, halignq⟩ := hat₀' e₀ he₀
      obtain ⟨hq0, hqlt⟩ := hinm e₀ q₀ tq w_q hevalq hw_q
      obtain ⟨rfl, -⟩ := run_places_of_width (by omega)
        (by omega : 0 < r.span) hbytesq ⟨hq0, hqlt⟩ ⟨hq0, hqlt⟩ hsq hsq
        (by rcases halignq with h | ⟨h, -⟩; exacts [.inl h, .inr h])
      refine ⟨view', hv', f', hf'', idx', hidx', start', hstart', hq0, by have := w_q.bytes_pos; omega, ?_⟩
      rcases hrspan with h1 | h2
      · have hwq : w_q = r.width := width_eq_of_bytes (by rw [h1] at hbytesq; omega)
        subst hwq
        refine ⟨[MemRead.load M₀ start'.toNat r.width], by simp [h1], rfl, fun k hk => ?_⟩
        obtain rfl : k = 0 := by omega
        refine ⟨e₀, he₀, start', tq, hevalq, ?_⟩
        have habs0 := hspan1_present L M₀ sz s i hL hspec hp w hw r hr h1 cid t hgrid hguard hcond
          layout hlayout view' hv' idx' hidx' e₀ he₀
        have := hexact e₀ start' tq habs0 hevalq
        simpa [read_eq, not_lt.mpr hq0, hw_q] using this
      · obtain ⟨hshape₁', hat₁'⟩ := hrun' 1 (by omega)
        obtain ⟨e₁, he₁⟩ := hshape₁'.exists_toInts
        obtain ⟨q₁, tq₁, w_q₁, hevalq₁, hw_q₁, hbytesq₁, hsq₁, halignq₁⟩ := hat₁' e₁ he₁
        have hwq₁ : w_q₁ = w_q := width_eq_of_bytes (by rw [h2] at hbytesq hbytesq₁; omega)
        subst hwq₁
        obtain ⟨hq10, hq1lt⟩ := hinm e₁ q₁ tq₁ w_q₁ hevalq₁ hw_q₁
        rcases halignq with h | ⟨hal, ⟨f₀, rfl⟩, x₀, hx₀⟩
        · omega
        rcases halignq₁ with h | ⟨-, ⟨f₁, rfl⟩, x₁, hx₁⟩
        · omega
        obtain ⟨-, hq1⟩ := run_places_of_width (by omega)
          (by omega : 1 < r.span) hbytesq ⟨hq0, hqlt⟩ ⟨hq10, hq1lt⟩ hsq hsq₁ (.inr hal)
        have habs₀ : Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e₀] = false :=
          absent_eq_false_of_isSome (by rw [hx₀]; rfl)
        have habs₁ : Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e₁] = false :=
          absent_eq_false_of_isSome (by rw [hx₁]; rfl)
        have hl₀ := load_of_same_float hw_q (hx₀ ▸ hexact e₀ start' _ habs₀ hevalq)
        have hl₁ := load_of_same_float hw_q₁ (hx₁ ▸ hexact e₁ q₁ _ habs₁ hevalq₁)
        have hd : w_q₁.double? = some r.width := double_of_bytes (by rw [h2] at hbytesq; omega)
        have hal' : start'.toNat % r.width.bytes = 0 :=
          toNat_emod_eq_zero hq0 (by simpa using hal)
        have hpair := MemRead.load_double_of_halves hcells hd hal' hl₀.2
          (by rw [show start'.toNat + w_q₁.bytes = q₁.toNat by omega]; exact hl₁.2)
        refine ⟨[some (.num f₀ x₀), some (.num f₁ x₁)], by simp [h2], by simp [hpair, valOfElements],
          fun k hk => ?_⟩
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact ⟨e₀, he₀, start', _, hevalq, by simp [hx₀, SrcType.decode, SrcValue.Same]⟩
        · exact ⟨e₁, he₁, q₁, _, hevalq₁, by simp [hx₁, SrcType.decode, SrcValue.Same]⟩
    have hruns : w.RunsAt L M₀ E.ntid cid t start.toNat := ⟨hgrid, hguard, by rw [hstart]; rfl⟩
    obtain ⟨w', hw', cid', t', hruns', hcell⟩ := KernelSummary.finalMem_cell_of_runs hw hruns
    obtain ⟨-, hbytes', hrun'⟩ := hsameCell sz s i hp w hw cid t _ hruns w' hw' cid' t' _ hruns' (.inl rfl)
    obtain ⟨hspan', hview', hind'⟩ : w'.span = w.span ∧ w'.elem.view = w.elem.view ∧
        w'.elem.indicesAt (threadEnv L cid' t') M₀ = w.elem.indicesAt (threadEnv L cid t) M₀ := by
      rcases hrun' with h | ⟨hpw, -⟩
      · exact h
      · exact absurd (by rw [hbump]; exact Spec.Shape.inShape_toInts idx)
          (hpw layout hlayout view (by rw [hwk]; exact hk) first hfirst _ hjlt)
    obtain ⟨v, hv, u, hu, hsame⟩ :=
      hval L M₀ sz s i hL hspec hp (hmem sz s i hp).2.2.1 w' hw' layout hlayout view (by rw [hview', hwk]; exact hk)
        f_layout hf idx cid' t' hruns'.1 hruns'.2.1 (by rw [hind', hspan']; exact hidx)
        (hrd w' hw' cid' t' hruns'.1 hruns'.2.1) p target heval h0 (by have := w_t₀.bytes_pos; omega)
    rw [hspan'] at hu
    have hstored := hplaces L M₀ (E.finalMem L M₀) sz s i hL hspec hp layout hlayout view hview f_layout hf idx
    cases habs : Spec.Lowering.absent (𝕜 := 𝕜) (view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx] with
    | true =>
      simp only [↓reduceIte, srcValue_eq_none_of_absent habs, SrcValue.Same]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hf, hstored, heval]
      change SrcValue.Same (read (E.finalMem L M₀) p target) _
      rw [read_eq]
      simp only [not_lt.mpr h0, ↓reduceIte, hw_t, Option.bind_some]
      obtain ⟨cw, hcw⟩ := Option.isSome_iff_exists.mp hcellw
      have hcw_bytes : cw.bytes = w.bytes := bytes_of_widthOfBytes hcw
      have hrd_cell : MemRead.rd (E.finalMem L M₀) start.toNat = some ⟨cw, v⟩ := by
        simp [CellFnMem.memRead_rd, hcell, WriteSummary.cellAt, hbytes', hcw, hv]
      have hload : MemRead.load (E.finalMem L M₀) p.toNat w_t₀ = some u := by
        rcases (by omega : w.span = 1 ∨ 1 < w.span) with hsp1 | hsp_gt
        · have hj0 : runPos idx.toInts w.span = 0 := by omega
          have hp_eq : p.toNat = start.toNat := by rw [hpk, hj0, hs]; simp
          have hcw_eq : cw = w_t₀ := width_eq_of_bytes (by rw [hcw_bytes, ← hbytes, hsp1, one_mul])
          subst hcw_eq
          rw [hsp1] at hj0 hu
          rw [hj0, valElementOf_one, Option.some.injEq] at hu
          subst hu
          rw [hp_eq]
          unfold MemRead.load
          rw [MemRead.cellAt?_of_rd hrd_cell]
          rfl
        · obtain ⟨d, hd_wider, hd_pow⟩ := wider_of_run hsp_gt (hcw_bytes.trans hbytes.symm)
          have hpart : v.partAt d (runPos idx.toInts w.span) = some u := by
            rwa [← valElementOf_eq_partAt _ _ hd_wider (hcw_bytes.trans hbytes.symm)]
          have hal_int : start % (cw.bytes : ℤ) = 0 := by
            rcases halign₀ with h | h
            · omega
            · simpa [hs, hcw_bytes] using h
          have hal_nat : start.toNat % cw.bytes = 0 :=
            toNat_emod_eq_zero (hs ▸ h0₀) hal_int
          have hinside : ∀ n, 0 < n → n < cw.bytes → MemRead.rd (E.finalMem L M₀) (start.toNat + n) = none := by
            intro n hn hnb
            exact KernelSummary.finalMem_inside hw hruns hn (hcw_bytes ▸ hnb)
              (fun w'' hw'' cid'' t'' b hruns'' hb1 hb2 =>
                (hsameCell sz s i hp w hw cid t start.toNat hruns w'' hw'' cid'' t'' b hruns'' (.inr ⟨hb1, hb2⟩)).1)
          have hp_eq : p.toNat = start.toNat + runPos idx.toInts w.span * w_t₀.bytes := by
            have : ((start.toNat + runPos idx.toInts w.span * w_t₀.bytes : ℕ) : ℤ) = p := by
              rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (hs ▸ h0₀), hs, hpk]
            omega
          rw [hp_eq]
          exact MemRead.load_part_cell hd_wider hrd_cell hal_nat hinside (by omega) hpart
      rw [hload, Option.bind_some]
      exact hsame
  · show (E.finalMem L M₀).cell a = M₀.rd a
    have hfar : ∀ w ∈ E.writes, ∀ cid t (b : Nat), w.RunsAt L M₀ E.ntid cid t b →
        b + w.bytes ≤ (a : ℕ) ∨ (a : ℕ) + 8 ≤ b := by
      intro w hw cid t b ⟨hgrid, hguard, hb⟩
      obtain ⟨layout, hlayout, -, -⟩ := hforms sz₀
      obtain ⟨view, hview, f_layout, hf, first, -, start, hstart, hspan, hcellw, hrun⟩ :=
        hland L M₀ sz₀ s₀ i₀ hL hspec hpre₀ w hw cid t hgrid hguard layout hlayout
      have hin : view ∈ layout.outputs := List.mem_of_getElem? hview
      have hinm := ((hmem sz₀ s₀ i₀ hpre₀).1 layout hlayout).2 view hin f_layout hf
      rw [hstart, Option.map_some, Option.some.injEq] at hb
      have hcellk : ∀ k < w.span, ∃ (p : ℤ) (w_t : Width), start = (p - k * w_t.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + w_t.bytes ≤ 2 ^ 64 ∧
          w.span * w_t.bytes = w.bytes ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
          ((a : ℤ) + 8 ≤ p ∨ p + w_t.bytes ≤ a) := by
        intro k hk
        rcases hrun with hrun | ⟨-, hpad⟩
        · obtain ⟨hshape, hat⟩ := hrun k hk
          obtain ⟨e, he⟩ := hshape.exists_toInts
          obtain ⟨p, target, w_t, heval, hw_t, hbytes, hsk, halign⟩ := hat e he
          obtain ⟨h0, hlt⟩ := hinm e p target w_t heval hw_t
          exact ⟨p, w_t, hsk, h0, hlt, hbytes, halign,
            ha sz₀ s₀ i₀ hpre₀ p w_t (.inl ⟨layout, hlayout, view, hin, f_layout, hf, e, target, heval, hw_t⟩)⟩
        · obtain ⟨-, p, w_t, hcell, hbytes, hsk, halign, -⟩ := hpad k hk
          obtain ⟨h0, hlt⟩ := (((hmem sz₀ s₀ i₀ hpre₀).2.2.2.2.2.2 layout hlayout w.elem.view view hview).1 p w_t hcell).1
          exact ⟨p, w_t, hsk, h0, hlt, hbytes, halign,
            ha sz₀ s₀ i₀ hpre₀ p w_t (.inr ⟨layout, hlayout, view, hin, hcell⟩)⟩
      obtain ⟨p₀, w_t, hs₀, h0₀, hlt₀, hbytes, halign₀, hfar₀⟩ := hcellk 0 hspan
      have := Width.bytes_pos w_t
      have hst : start = p₀ := (run_places hspan hcellw hspan hbytes ⟨h0₀, hlt₀⟩ ⟨h0₀, hlt₀⟩ hs₀ hs₀ halign₀).1
      by_contra hnear
      rcases lt_or_ge (a : ℤ) p₀ with hlt | hge
      · rcases hfar₀ with h | h <;> omega
      · have hlt' : ((a : ℤ) - p₀).toNat < w.span * w_t.bytes := by omega
        set k := ((a : ℤ) - p₀).toNat / w_t.bytes with hk_def
        have hk : k < w.span := (Nat.div_lt_iff_lt_mul w_t.bytes_pos).mpr hlt'
        obtain ⟨p, w_t', hsk, h0, hlt, hbytes', -, hfar⟩ := hcellk k hk
        have hwt : w_t' = w_t := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan (hbytes'.trans hbytes.symm))
        subst hwt
        obtain ⟨-, hp⟩ := run_places hspan hcellw hk hbytes ⟨h0₀, hlt₀⟩ ⟨h0, hlt⟩ hs₀ hsk halign₀
        have h1 : k * w_t'.bytes ≤ ((a : ℤ) - p₀).toNat := Nat.div_mul_le_self _ _
        have h2 : ((a : ℤ) - p₀).toNat < k * w_t'.bytes + w_t'.bytes := Nat.lt_div_mul_add w_t'.bytes_pos
        set m := k * w_t'.bytes with hm
        have hp' : p = p₀ + (m : ℤ) := by rw [hp, hm]; push_cast; ring
        rcases hfar with h | h <;> omega
    simp only [KernelSummary.finalMem]
    split
    · rename_i hex
      obtain ⟨⟨w, cid, t⟩, hw, hruns⟩ := hex
      have hpos : 0 < w.bytes := by
        obtain ⟨layout, hlayout, -, -⟩ := hforms sz₀
        obtain ⟨_, _, _, _, _, _, _, _, -, hcellw, -⟩ :=
          hland L M₀ sz₀ s₀ i₀ hL hspec hpre₀ w hw cid t hruns.1 hruns.2.1 layout hlayout
        rcases bytes_cases_of_widthOfBytes hcellw with h | h | h | h <;> omega
      rcases hfar w hw cid t a hruns with h | h <;> omega
    · split
      · rename_i c hc
        split
        · rename_i hover
          obtain ⟨⟨w, cid, t⟩, hw, b, hruns, hb1, hb2⟩ := hover
          dsimp only at hruns hb1 hb2
          have hle8 : c.w.bytes ≤ 8 := hM0_le8 a c hc
          rcases hfar w hw cid t b hruns with h | h <;> omega
        · exact hc.symm
      · rename_i hc; exact hc.symm

/-- Specialization of `KernelSummary.post_of_goals_complete` when every value read has `span = 2`. -/
theorem KernelSummary.post_of_goals_span2
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)} {E : KernelSummary}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hplaces : E.OutputPlaces (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hall : E.ElementsWritten (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hone : E.OneWriter (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hval : E.FinalValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hspan2 : (E.writes.all fun w => w.reads.all fun r => r.span == 2) = true)
    (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (hL : E.LaunchFits block L) (hcells : MemRead.CellsDisjoint M₀) (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post L M₀ (E.finalMem L M₀) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame L M₀ (E.finalMem L M₀) := by
  refine KernelSummary.post_of_goals_complete hforms hland hreads hplaces hall hone hval ?_ L M₀ hL hcells hM0_le8 hpre
  intro _ _ _ _ _ _ _ _ w hw r hr hsp1
  have h2 := (List.all_eq_true.mp ((List.all_eq_true.mp hspan2) w hw)) r hr
  simp only [beq_iff_eq] at h2
  omega

end StripAndFinalMem

end PtxSem.Symbolic.Reconstruct.Summary
