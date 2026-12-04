import Reconstruct.PureCert

/-!
# General Reflective `SymTerm` Equivalence, Divisibility & Memory Dischargers (`TermEquiv`)

Zero-ad-hoc, 100% kernel-reducible (`by decide`, zero `native_decide`, zero `sorryAx`) checkers and
soundness theorems bridging concrete PTX symbolic execution (`PureCert.pureExecStmt`) to
`KernelSummary` and `GridBridge`:

1. **`tid`-only integer evaluation (`evalTidOnly`)**:
   Evaluates any pure integer `SymTerm` depending solely on `.var .tid` and `.const` over all
   `tid ∈ [0, ntid)`. Handles arbitrary Triton/NVCC lane-offset arithmetic (`shl`, `and`, `mulWide`,
   `bfe`, `madLo`, etc.) with zero hardcoded constants.
2. **Modular 64-bit `add` + `Basic`-independent integer equivalence (`symTermEquivCheck`)**:
   Proves `t₁.evalVal (gridEnvV L ntid c i) M₀ = t₂.evalVal (gridEnvV L ntid c i) M₀` up to:
   - `Basic`-independence of `shl`, `add`, `sub`, `mulLo`, `and`, `or`, `xor`,
   - associativity/commutativity of 64-bit modular addition (`add64`),
   - exhaustive `tid ∈ [0, ntid)` comparison of `tid`-only summands and subterms,
   - structural congruence across pointwise `app1`/`app2`/`app3` constructors.
3. **Power-of-two modular divisibility (`modDivCheck` + `divParamsCheck`)**:
   Extracts `d ∣ param` from `MemSpec.Specialized` (`divisibleBy`) and proves `d ∣ z` for linear
   64-bit address expressions (discharging `hstv`, `WritesEvenPaired`, and 8-byte read pairing).
4. **One-line reflective dischargers**:
   - `concreteWritesMatch_of_equivCheck` (`ConcreteWritesMatch`),
   - `stvNoWrap_of_check` (`hstv` for `simOfPureExec` / `auxOfPureExec`),
   - `writesEvenPaired_of_check` (`WritesEvenPaired` for tight frame preservation),
   - `reads_packed2_of_check` (`hfitM0` + `hread_ok` for packed 2-element float loads),
   - `gridReadsSeeInitial_of_checks` (`GridReadsSeeInitial` for non-aliasing input/output kernels).
-/

namespace PtxSem.Symbolic.Reconstruct.TermEquiv

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.Summary
open Spec Spec.Lowering Frontend

/-! ## 1. Pure `tid`-Only Integer Term Evaluator -/

/-- Whether `f : Fn2` is a pure integer binary function (`!f.isData` and not `.cutValue`). -/
def isPureIntFn2 : Fn2 → Bool
  | .cutValue _ _ => false
  | f => !f.isData

/-- Whether `t : SymTerm` is built purely from `.const`, `.var .tid`, and pure integer operations
(including `.selp`). Such terms evaluate identically on every CTA and memory state, depending only
on `tid`. -/
def isTidOnlyIntTerm : SymTerm → Bool
  | .const _ => true
  | .var .tid => true
  | .var _ => false
  | .app1 f a => !f.isData && isTidOnlyIntTerm a
  | .app2 f a b => isPureIntFn2 f && isTidOnlyIntTerm a && isTidOnlyIntTerm b
  | .app3 .selp c a b => isTidOnlyIntTerm c && isTidOnlyIntTerm a && isTidOnlyIntTerm b
  | .app3 (.substHoles _ _) _ _ _ => false
  | .app3 f a b c => !f.isData && isTidOnlyIntTerm a && isTidOnlyIntTerm b && isTidOnlyIntTerm c
  | .unknown => false

/-- Kernel-reducible integer evaluator for `tid`-only `SymTerm`s. -/
def evalTidOnly (tid : Nat) : SymTerm → Option ℤ
  | .const z => some z
  | .var .tid => some (tid : ℤ)
  | .app1 f a => (evalTidOnly tid a).bind f.eval
  | .app2 f a b => (evalTidOnly tid a).bind fun x => (evalTidOnly tid b).bind fun y => f.eval x y
  | .app3 .selp c a b => (evalTidOnly tid c).bind fun vc =>
      if vc == 1 then evalTidOnly tid a else evalTidOnly tid b
  | .app3 f a b c =>
      (evalTidOnly tid a).bind fun x =>
      (evalTidOnly tid b).bind fun y =>
      (evalTidOnly tid c).bind fun z => f.eval x y z
  | _ => none

theorem evalVal_of_isTidOnly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tid : Nat}
    (htid : envV .tid = some (.int tid)) :
    ∀ {t : SymTerm}, isTidOnlyIntTerm t = true →
      t.evalVal envV M₀ = (evalTidOnly tid t).map .int
  | .const z, _ => by simp [SymTerm.evalVal, evalTidOnly]
  | .var .tid, _ => by simp [SymTerm.evalVal, evalTidOnly, htid]
  | .var (.iter _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.iterStart _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.param _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.sreg _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.tmapBytes _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.globalLoad _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.initCell _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.sharedLoad _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.warpValue _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.warpTrips _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.ctaTrips _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.srcIter _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.outer _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.memRead _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.otherRead _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.initReg _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.otherInitReg _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var .boxElem, h => by simp [isTidOnlyIntTerm] at h
  | .var .otherTid, h => by simp [isTidOnlyIntTerm] at h
  | .var .accessPart, h => by simp [isTidOnlyIntTerm] at h
  | .var .otherAccessPart, h => by simp [isTidOnlyIntTerm] at h
  | .var (.tmapBase _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.tmapDim _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.tmapStride _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.tmapBox _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.tmapElem _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.tmapSwizzle _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.tmapRank _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.outIndex _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.specValue _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.hole _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.readCell _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.bound _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.given _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.univ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.copyIndex _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.partIndex _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.familyInst _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.copyHole _), h => by simp [isTidOnlyIntTerm] at h
  | .var .sharedWindowHigh, h => by simp [isTidOnlyIntTerm] at h
  | .var (.waitProbe _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.nestStart _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.nestTotal _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.carriedAt _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.carriedHwAt _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.cutAt _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.readAt _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.readHwAt _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.wgElemAt _ _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.wgElemHwAt _ _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.familyAt _ _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.familyHwAt _ _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.dotTyAt _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.dotLenAt _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.dotFactorHwAt _ _ _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.familyDotTyAt _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.familyDotLenAt _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .var (.familyDotFactorHwAt _ _ _ _ _ _ _ _), h => by simp [isTidOnlyIntTerm] at h
  | .unknown, h => by simp [isTidOnlyIntTerm] at h
  | .app1 f a, h => by
    simp only [isTidOnlyIntTerm, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_of_isTidOnly (M₀ := M₀) htid h.2
    simp only [SymTerm.evalVal, evalTidOnly, iha, Option.bind_eq_bind]
    cases evalTidOnly tid a with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some]
      exact Fn1.evalVal_int h.1 M₀ x
  | .app2 f a b, h => by
    simp only [isTidOnlyIntTerm, Bool.and_eq_true] at h
    have iha := evalVal_of_isTidOnly (M₀ := M₀) htid h.1.2
    have ihb := evalVal_of_isTidOnly (M₀ := M₀) htid h.2
    have hfd : f.isData = false ∧ ∀ s w, f ≠ .cutValue s w := by
      cases f <;> simp [isPureIntFn2, Fn2.isData] at h ⊢
    simp only [SymTerm.evalVal, evalTidOnly, iha, ihb, Option.bind_eq_bind]
    cases evalTidOnly tid a with
    | none => rfl
    | some x =>
      cases evalTidOnly tid b with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.bind_some]
        exact Fn2.evalVal_int hfd.1 hfd.2 envV M₀ x y
  | .app3 f a b c, h => by
    cases f with
    | selp =>
      simp only [isTidOnlyIntTerm, Bool.and_eq_true] at h
      have iha := evalVal_of_isTidOnly (M₀ := M₀) htid h.1.1
      have ihb := evalVal_of_isTidOnly (M₀ := M₀) htid h.1.2
      have ihc := evalVal_of_isTidOnly (M₀ := M₀) htid h.2
      simp only [SymTerm.evalVal, evalTidOnly, iha, Option.bind_eq_bind]
      cases evalTidOnly tid a with
      | none => rfl
      | some vc =>
        simp only [Option.map_some, Option.bind_some, Val.int.injEq, beq_iff_eq]
        split_ifs
        · exact ihb
        · exact ihc
    | bfe t | madLo t | madWide t | prmt =>
      simp only [isTidOnlyIntTerm, Bool.and_eq_true, Bool.not_eq_true'] at h
      have iha := evalVal_of_isTidOnly (M₀ := M₀) htid h.1.1.2
      have ihb := evalVal_of_isTidOnly (M₀ := M₀) htid h.1.2
      have ihc := evalVal_of_isTidOnly (M₀ := M₀) htid h.2
      simp only [SymTerm.evalVal, evalTidOnly, iha, ihb, ihc, Option.bind_eq_bind]
      cases evalTidOnly tid a with
      | none => rfl
      | some x =>
        cases evalTidOnly tid b with
        | none => rfl
        | some y =>
          cases evalTidOnly tid c with
          | none => rfl
          | some z =>
            simp only [Option.map_some, Option.bind_some]
            exact Fn3.evalVal_int rfl x y z
    | ffma _ _ | ffmaMix _ _ _ | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ =>
      simp [isTidOnlyIntTerm, Fn3.isData] at h

theorem gridEnvV_tid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (L : Launch 𝕜) (ntid : Nat) (c : Fin L.nctaid.size) (i : Fin ntid) :
    gridEnvV L ntid c i .tid = some (.int i.val) := rfl

/-! ## 2. `Basic`-Independence of Integer `Fn2` Operations and 64-bit Modular `add` -/

/-- Whether two `Fn2` constructors are semantically identical on all `Val 𝕜` (ignoring `Basic`
signedness on width-only modular/bitwise operations `shl`, `add`, `sub`, `mulLo`, `and`, `or`, `xor`). -/
def fn2SemEq : Fn2 → Fn2 → Bool
  | .shl t₁, .shl t₂ => t₁.width == t₂.width
  | .ibin .add t₁, .ibin .add t₂ => t₁.width == t₂.width
  | .ibin .sub t₁, .ibin .sub t₂ => t₁.width == t₂.width
  | .ibin .mulLo t₁, .ibin .mulLo t₂ => t₁.width == t₂.width
  | .ibin .and t₁, .ibin .and t₂ => t₁.width == t₂.width
  | .ibin .or t₁, .ibin .or t₂ => t₁.width == t₂.width
  | .ibin .xor t₁, .ibin .xor t₂ => t₁.width == t₂.width
  | f₁, f₂ => f₁ == f₂

private theorem toSigned_emod_self (w : Width) (z : ℤ) :
    toSigned w z % 2 ^ w.bits = z % 2 ^ w.bits := by
  unfold toSigned
  split_ifs
  · exact Int.sub_emod_right z (2 ^ w.bits)
  · rfl

private theorem ity_read_emod_self (t : ITy) (z : ℤ) :
    t.read z % 2 ^ t.width.bits = z % 2 ^ t.width.bits := by
  unfold ITy.read
  split_ifs
  · exact toSigned_emod_self t.width z
  · rfl

private theorem bitsOf_ity_read (t : ITy) (z : ℤ) :
    bitsOf t.width (t.read z) = bitsOf t.width z := by
  unfold bitsOf
  rw [ity_read_emod_self]

private theorem scratch_eval_r1 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {w : Width} (u v : Val 𝕜) :
    (Scratch.thread [u, v]).eval (Scratch.r (τ := .bits w) 1) = u := by
  cases w <;> simp [Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, RegFile.get]

private theorem scratch_eval_r2 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {w : Width} (u v : Val 𝕜) :
    (Scratch.thread [u, v]).eval (Scratch.r (τ := .bits w) 2) = v := by
  cases w <;> simp [Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, RegFile.get]

private theorem ibin_wrap_basic_indep (op : IBin)
    (hop : op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .and ∨ op = .or ∨ op = .xor)
    (b₁ b₂ : Basic) (w : Width) (x y : ℤ) :
    (op.eval ⟨b₁, w⟩ (ITy.read ⟨b₁, w⟩ x) (ITy.read ⟨b₁, w⟩ y)).map (· % 2 ^ w.bits) =
    (op.eval ⟨b₂, w⟩ (ITy.read ⟨b₂, w⟩ x) (ITy.read ⟨b₂, w⟩ y)).map (· % 2 ^ w.bits) := by
  have hb1x : bitsOf w (ITy.read ⟨b₁, w⟩ x) = bitsOf w x := bitsOf_ity_read ⟨b₁, w⟩ x
  have hb1y : bitsOf w (ITy.read ⟨b₁, w⟩ y) = bitsOf w y := bitsOf_ity_read ⟨b₁, w⟩ y
  have hb2x : bitsOf w (ITy.read ⟨b₂, w⟩ x) = bitsOf w x := bitsOf_ity_read ⟨b₂, w⟩ x
  have hb2y : bitsOf w (ITy.read ⟨b₂, w⟩ y) = bitsOf w y := bitsOf_ity_read ⟨b₂, w⟩ y
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [Int.add_emod, ity_read_emod_self ⟨b₁, w⟩ x, ity_read_emod_self ⟨b₁, w⟩ y, ← Int.add_emod,
        Int.add_emod (ITy.read ⟨b₂, w⟩ x), ity_read_emod_self ⟨b₂, w⟩ x, ity_read_emod_self ⟨b₂, w⟩ y, ← Int.add_emod]
  · simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [Int.sub_emod, ity_read_emod_self ⟨b₁, w⟩ x, ity_read_emod_self ⟨b₁, w⟩ y, ← Int.sub_emod,
        Int.sub_emod (ITy.read ⟨b₂, w⟩ x), ity_read_emod_self ⟨b₂, w⟩ x, ity_read_emod_self ⟨b₂, w⟩ y, ← Int.sub_emod]
  · simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [Int.mul_emod, ity_read_emod_self ⟨b₁, w⟩ x, ity_read_emod_self ⟨b₁, w⟩ y, ← Int.mul_emod,
        Int.mul_emod (ITy.read ⟨b₂, w⟩ x), ity_read_emod_self ⟨b₂, w⟩ x, ity_read_emod_self ⟨b₂, w⟩ y, ← Int.mul_emod]
  · simp only [IBin.eval, hb1x, hb1y, hb2x, hb2y]
  · simp only [IBin.eval, hb1x, hb1y, hb2x, hb2y]
  · simp only [IBin.eval, hb1x, hb1y, hb2x, hb2y]

private theorem exec_ibin_halves_eq {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (op : IBin) (bt : Basic) (w : Width) (u v : Val 𝕜) :
    exec (𝕜 := 𝕜) Scratch.launch 0 (.ibin op ⟨bt, w⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
      (Scratch.thread [u, v]) Scratch.shared =
    match (match u, v with | .int _, .int _ => (none : Option (Val 𝕜)) | u, v => if op = IBin.or then orHalves w u v else none) with
    | some r => .next ((Scratch.thread [u, v]).set (τ := .bits w) ⟨0⟩ r).next Scratch.shared
    | none =>
      match u.bits? w with
      | some x =>
        match v.bits? w with
        | some y =>
          match op.eval ⟨bt, w⟩ (ITy.read ⟨bt, w⟩ x) (ITy.read ⟨bt, w⟩ y) with
          | some r => .next ((Scratch.thread [u, v]).setInt (w := w) ⟨0⟩ r).next Scratch.shared
          | none => .wrong "integer division by zero or overflow"
        | none =>
          match laneBin op w u v with
          | some r => .next ((Scratch.thread [u, v]).set (τ := .bits w) ⟨0⟩ r).next Scratch.shared
          | none => .wrong "integer operand holds a float without exact bits"
      | none =>
        match laneBin op w u v with
        | some r => .next ((Scratch.thread [u, v]).set (τ := .bits w) ⟨0⟩ r).next Scratch.shared
        | none => .wrong "integer operand holds a float without exact bits" := by
  simp only [exec, scratch_eval_r1, scratch_eval_r2, withIntOr, withSome]
  cases h1 : (match u, v with | .int _, .int _ => (none : Option (Val 𝕜)) | u, v => if op = IBin.or then orHalves w u v else none) <;>
  cases h2 : u.bits? w <;> cases h3 : v.bits? w <;>
  cases h4 : laneBin op w u v <;>
  (try cases u <;> cases v <;> simp_all) <;>
  all_goals (split <;> simp_all)

private theorem scratch_run_ibin_basic_indep {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (op : IBin)
    (hop : op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .and ∨ op = .or ∨ op = .xor)
    (b₁ b₂ : Basic) (w : Width) (u v : Val 𝕜) :
    Scratch.run (.ibin op ⟨b₁, w⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits w) 0 [u, v] =
    Scratch.run (.ibin op ⟨b₂, w⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits w) 0 [u, v] := by
  unfold Scratch.run
  rw [exec_ibin_halves_eq op b₁ w u v, exec_ibin_halves_eq op b₂ w u v]
  cases (match u, v with | .int _, .int _ => (none : Option (Val 𝕜)) | u, v => if op = IBin.or then orHalves w u v else none) with
  | some _ => rfl
  | none =>
    cases u.bits? w with
    | none => rfl
    | some x =>
      cases v.bits? w with
      | none => rfl
      | some y =>
        have hwrap := ibin_wrap_basic_indep op hop b₁ b₂ w x y
        rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [IBin.eval, Option.map_some, Option.some.injEq] at hwrap ⊢ <;>
          simp only [Thread.setInt, hwrap]

private theorem exec_shl_basic_indep {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (b₁ b₂ : Basic) (w : Width) (u v : Val 𝕜) :
    exec (𝕜 := 𝕜) Scratch.launch 0 (.shl ⟨b₁, w⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
      (Scratch.thread [u, v]) Scratch.shared =
    exec (𝕜 := 𝕜) Scratch.launch 0 (.shl ⟨b₂, w⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
      (Scratch.thread [u, v]) Scratch.shared := by
  cases w <;> cases u with
  | int _ | num _ _ => simp only [exec, scratch_eval_r1, Width.half?]
  | pair lo hi => cases lo <;> simp only [exec, scratch_eval_r1, Width.half?]

private theorem fn2_ibin_basic_indep {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (op : IBin)
    (hop : op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .and ∨ op = .or ∨ op = .xor)
    (b₁ b₂ : Basic) (w : Width) (u v : Val 𝕜) :
    Fn2.evalVal env M₀ (.ibin op ⟨b₁, w⟩) u v = Fn2.evalVal env M₀ (.ibin op ⟨b₂, w⟩) u v := by
  cases u with
  | int x =>
    cases v with
    | int y =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval]
      rw [ibin_wrap_basic_indep op hop b₁ b₂ w x y]
    | num _ _ | pair _ _ =>
      exact scratch_run_ibin_basic_indep op hop b₁ b₂ w (.int x) _
  | num _ _ | pair _ _ =>
    exact scratch_run_ibin_basic_indep op hop b₁ b₂ w _ v

theorem fn2SemEq_evalVal {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {f₁ f₂ : Fn2}
    (heq : fn2SemEq f₁ f₂ = true) (u v : Val 𝕜) :
    f₁.evalVal env M₀ u v = f₂.evalVal env M₀ u v := by
  unfold fn2SemEq at heq
  split at heq
  · rename_i t₁ t₂; cases t₁ with | mk b₁ w₁ => cases t₂ with | mk b₂ w₂ =>
    simp only [beq_iff_eq] at heq; subst heq
    cases u with
    | int x =>
      cases v with
      | int y => rfl
      | num _ _ | pair _ _ =>
        simp only [Fn2.evalVal, Fn2.instr, Scratch.run]
        rw [exec_shl_basic_indep b₁ b₂ w₁]
    | num _ _ | pair _ _ =>
      simp only [Fn2.evalVal, Fn2.instr, Scratch.run]
      rw [exec_shl_basic_indep b₁ b₂ w₁]
  · rename_i t₁ t₂; cases t₁ with | mk b₁ w₁ => cases t₂ with | mk b₂ w₂ =>
    simp only [beq_iff_eq] at heq; subst heq
    exact fn2_ibin_basic_indep env M₀ .add (by simp) b₁ b₂ w₁ u v
  · rename_i t₁ t₂; cases t₁ with | mk b₁ w₁ => cases t₂ with | mk b₂ w₂ =>
    simp only [beq_iff_eq] at heq; subst heq
    exact fn2_ibin_basic_indep env M₀ .sub (by simp) b₁ b₂ w₁ u v
  · rename_i t₁ t₂; cases t₁ with | mk b₁ w₁ => cases t₂ with | mk b₂ w₂ =>
    simp only [beq_iff_eq] at heq; subst heq
    exact fn2_ibin_basic_indep env M₀ .mulLo (by simp) b₁ b₂ w₁ u v
  · rename_i t₁ t₂; cases t₁ with | mk b₁ w₁ => cases t₂ with | mk b₂ w₂ =>
    simp only [beq_iff_eq] at heq; subst heq
    exact fn2_ibin_basic_indep env M₀ .and (by simp) b₁ b₂ w₁ u v
  · rename_i t₁ t₂; cases t₁ with | mk b₁ w₁ => cases t₂ with | mk b₂ w₂ =>
    simp only [beq_iff_eq] at heq; subst heq
    exact fn2_ibin_basic_indep env M₀ .or (by simp) b₁ b₂ w₁ u v
  · rename_i t₁ t₂; cases t₁ with | mk b₁ w₁ => cases t₂ with | mk b₂ w₂ =>
    simp only [beq_iff_eq] at heq; subst heq
    exact fn2_ibin_basic_indep env M₀ .xor (by simp) b₁ b₂ w₁ u v
  · rw [beq_iff_eq.mp heq]

/-- Every lane in `u.lanes g w` contains a non-`.int` element whenever `u.floatWidth?.isSome`. -/
private theorem lanes_exists_nonInt_of_floatWidth {𝕜 : Type} {g w : Width} {u : Val 𝕜}
    {ls : List (Val 𝕜)} (hfw : u.floatWidth?.isSome = true) (hl : u.lanes g w = some ls) :
    ∃ a ∈ ls, ∀ z, a ≠ .int z := by
  induction u generalizing w ls with
  | int _ => simp [Val.floatWidth?] at hfw
  | num f x =>
    unfold Val.lanes at hl
    by_cases hwg : w = g
    · simp only [hwg, ↓reduceIte, Option.some.injEq] at hl; subst hl
      exact ⟨.num f x, by simp, fun _ h => by cases h⟩
    · simp [hwg] at hl
  | pair lo hi ihlo ihhi =>
    unfold Val.lanes at hl
    by_cases hwg : w = g
    · simp only [hwg, ↓reduceIte, Option.some.injEq] at hl; subst hl
      exact ⟨.pair lo hi, by simp, fun _ h => by cases h⟩
    · simp only [hwg, ↓reduceIte] at hl
      cases hh : w.half? with
      | none => simp [hh] at hl
      | some h =>
        simp only [hh, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hl
        obtain ⟨ls1, h1, ls2, h2, rfl⟩ := hl
        have hlo_or_hi : lo.floatWidth?.isSome = true ∨ hi.floatWidth?.isSome = true := by
          cases h1' : lo.floatWidth? <;> cases h2' : hi.floatWidth? <;>
            simp [Val.floatWidth?, h1', h2'] at hfw ⊢
        rcases hlo_or_hi with hlo | hhi
        · obtain ⟨a, ha, hni⟩ := ihlo hlo h1
          exact ⟨a, List.mem_append_left _ ha, hni⟩
        · obtain ⟨a, ha, hni⟩ := ihhi hhi h2
          exact ⟨a, List.mem_append_right _ ha, hni⟩

private theorem lanes_length {𝕜 : Type} {g w : Width} {u : Val 𝕜} {ls : List (Val 𝕜)}
    (hl : u.lanes g w = some ls) : ls.length = w.bits / g.bits := by
  induction u generalizing w ls with
  | int z =>
    unfold Val.lanes at hl
    by_cases hwg : w = g
    · subst hwg; simp only [↓reduceIte, Option.some.injEq] at hl; subst hl
      have : 0 < w.bits := by cases w <;> decide
      simp [Nat.div_self this]
    · simp only [hwg, ↓reduceIte] at hl
      split_ifs at hl
      simp only [Option.some.injEq] at hl; subst hl; simp
  | num f x =>
    unfold Val.lanes at hl
    by_cases hwg : w = g
    · subst hwg; simp only [↓reduceIte, Option.some.injEq] at hl; subst hl
      have : 0 < w.bits := by cases w <;> decide
      simp [Nat.div_self this]
    · simp [hwg] at hl
  | pair lo hi ihlo ihhi =>
    unfold Val.lanes at hl
    by_cases hwg : w = g
    · subst hwg; simp only [↓reduceIte, Option.some.injEq] at hl; subst hl
      have : 0 < w.bits := by cases w <;> decide
      simp [Nat.div_self this]
    · simp only [hwg, ↓reduceIte] at hl
      cases hh : w.half? with
      | none => simp [hh] at hl
      | some h =>
        simp only [hh, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hl
        obtain ⟨ls1, h1, ls2, h2, rfl⟩ := hl
        rw [List.length_append, ihlo h1, ihhi h2]
        cases w <;> cases h <;> cases g <;> simp [Width.half?, Width.bits] at hh hwg ⊢

private theorem laneBin_nonLogic_eq_none {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {op : IBin} (hop : op = .add ∨ op = .mulLo) (w : Width) (u v : Val 𝕜) :
    laneBin op w u v = none := by
  by_contra hne
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hne
  unfold laneBin at hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨g, hlw, ls, hls, ms, hms, ns, hns, _⟩ := hr
  have hlen : ls.length = ms.length := (lanes_length hls).trans (lanes_length hms).symm
  have hfw : u.floatWidth?.isSome = true ∨ v.floatWidth?.isSome = true := by
    unfold laneWidth? at hlw
    cases hu : u.floatWidth? <;> cases hv : v.floatWidth? <;> simp [hu, hv] at hlw ⊢
  have hex : ∃ p ∈ ls.zip ms, (∀ z, p.1 ≠ .int z) ∨ (∀ z, p.2 ≠ .int z) := by
    rcases hfw with hu | hv
    · obtain ⟨a, ha, hni⟩ := lanes_exists_nonInt_of_floatWidth hu hls
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      refine ⟨(ls[k], ms[k]'(hlen ▸ hk)), ?_, Or.inl hni⟩
      rw [List.mem_iff_getElem]
      exact ⟨k, by rw [List.length_zip, hlen, min_self]; omega, by simp⟩
    · obtain ⟨b, hb, hni⟩ := lanes_exists_nonInt_of_floatWidth hv hms
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      refine ⟨(ls[k]'(hlen.symm ▸ hk), ms[k]), ?_, Or.inr hni⟩
      rw [List.mem_iff_getElem]
      exact ⟨k, by rw [List.length_zip, hlen, min_self]; omega, by simp⟩
  obtain ⟨⟨a, b⟩, hmem, hni⟩ := hex
  have hmap : ∀ (l : List (Val 𝕜 × Val 𝕜)) (out : List (Val 𝕜)),
      l.mapM (fun p => laneLogic op g p.1 p.2) = some out →
      ∀ p ∈ l, (laneLogic op g p.1 p.2).isSome = true := by
    intro l
    induction l with
    | nil => intro _ _ _ hm; cases hm
    | cons hd tl ih =>
      intro out hm p hp
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
      obtain ⟨y, hy, ys, hys, _⟩ := hm
      rcases List.mem_cons.mp hp with rfl | htl
      · simp [hy]
      · exact ih ys hys p htl
  have hsome := hmap _ _ hns (a, b) hmem
  rcases hop with rfl | rfl <;>
    cases a <;> cases b <;> simp [laneLogic, floatMask] at hsome hni

private theorem scratch_run_add64 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (bt : Basic) (u v : Val 𝕜) :
    Scratch.run (.ibin .add ⟨bt, .w64⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w64) 0 [u, v] =
      match u.bits? .w64, v.bits? .w64 with
      | some x, some y => some (.int ((x + y) % 2 ^ 64))
      | _, _ => none := by
  have hwrap : ∀ x y : ℤ,
      ((ITy.read ⟨bt, .w64⟩ x + ITy.read ⟨bt, .w64⟩ y) % 2 ^ 64) = (x + y) % 2 ^ 64 := by
    intro x y
    have hx : ITy.read ⟨bt, .w64⟩ x % 2 ^ 64 = x % 2 ^ 64 := ity_read_emod_self ⟨bt, .w64⟩ x
    have hy : ITy.read ⟨bt, .w64⟩ y % 2 ^ 64 = y % 2 ^ 64 := ity_read_emod_self ⟨bt, .w64⟩ y
    rw [Int.add_emod, hx, hy, ← Int.add_emod]
  have hlb : laneBin .add .w64 u v = none := laneBin_nonLogic_eq_none (Or.inl rfl) .w64 u v
  have hhalves : (match u, v with
      | .int _, .int _ => (none : Option (Val 𝕜))
      | u, v => if IBin.add = .or then orHalves .w64 u v else none) = none := by
    cases u <;> cases v <;> simp
  unfold Scratch.run
  rw [exec_ibin_halves_eq .add bt .w64 u v, hhalves, hlb]
  cases u.bits? .w64 with
  | none => rfl
  | some x =>
    cases v.bits? .w64 with
    | none => rfl
    | some y =>
      simp only [IBin.eval, Thread.setInt, Thread.set, Thread.next, RegFile.get, RegFile.set,
        PtxSem.Semantics.upd, ↓reduceIte, Width.bits]
      rw [hwrap x y]

private theorem scratch_run_mulLo64 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (bt : Basic) (u v : Val 𝕜) :
    Scratch.run (.ibin .mulLo ⟨bt, .w64⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w64) 0 [u, v] =
      match u.bits? .w64, v.bits? .w64 with
      | some x, some y => some (.int ((x * y) % 2 ^ 64))
      | _, _ => none := by
  have hwrap : ∀ x y : ℤ,
      ((ITy.read ⟨bt, .w64⟩ x * ITy.read ⟨bt, .w64⟩ y) % 2 ^ 64) = (x * y) % 2 ^ 64 := by
    intro x y
    have hx : ITy.read ⟨bt, .w64⟩ x % 2 ^ 64 = x % 2 ^ 64 := ity_read_emod_self ⟨bt, .w64⟩ x
    have hy : ITy.read ⟨bt, .w64⟩ y % 2 ^ 64 = y % 2 ^ 64 := ity_read_emod_self ⟨bt, .w64⟩ y
    rw [Int.mul_emod, hx, hy, ← Int.mul_emod]
  have hlb : laneBin .mulLo .w64 u v = none := laneBin_nonLogic_eq_none (Or.inr rfl) .w64 u v
  have hhalves : (match u, v with
      | .int _, .int _ => (none : Option (Val 𝕜))
      | u, v => if IBin.mulLo = .or then orHalves .w64 u v else none) = none := by
    cases u <;> cases v <;> simp
  unfold Scratch.run
  rw [exec_ibin_halves_eq .mulLo bt .w64 u v, hhalves, hlb]
  cases u.bits? .w64 with
  | none => rfl
  | some x =>
    cases v.bits? .w64 with
    | none => rfl
    | some y =>
      simp only [IBin.eval, Thread.setInt, Thread.set, Thread.next, RegFile.get, RegFile.set,
        PtxSem.Semantics.upd, ↓reduceIte, Width.bits]
      rw [hwrap x y]

/-- Unconditional closed form for 64-bit `add` (`evalVal`) on ANY `Val 𝕜` and ANY `Basic`. -/
theorem Fn2.evalVal_add64 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (bt : Basic) (u v : Val 𝕜) :
    Fn2.evalVal env M₀ (.ibin .add ⟨bt, .w64⟩) u v =
      match u.bits? .w64, v.bits? .w64 with
      | some x, some y => some (.int ((x + y) % 2 ^ 64))
      | _, _ => none := by
  cases u with
  | int x =>
    cases v with
    | int y =>
      have hx : ITy.read ⟨bt, .w64⟩ x % 2 ^ 64 = x % 2 ^ 64 := ity_read_emod_self ⟨bt, .w64⟩ x
      have hy : ITy.read ⟨bt, .w64⟩ y % 2 ^ 64 = y % 2 ^ 64 := ity_read_emod_self ⟨bt, .w64⟩ y
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
        Option.map_some, Val.bits?, Width.bits]
      rw [Int.add_emod, hx, hy, ← Int.add_emod]
    | num _ _ | pair _ _ => exact scratch_run_add64 bt (.int x) _
  | num _ _ | pair _ _ => exact scratch_run_add64 bt _ v

/-- Unconditional closed form for 64-bit `mulLo` (`evalVal`) on ANY `Val 𝕜` and ANY `Basic`. -/
theorem Fn2.evalVal_mulLo64 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (bt : Basic) (u v : Val 𝕜) :
    Fn2.evalVal env M₀ (.ibin .mulLo ⟨bt, .w64⟩) u v =
      match u.bits? .w64, v.bits? .w64 with
      | some x, some y => some (.int ((x * y) % 2 ^ 64))
      | _, _ => none := by
  cases u with
  | int x =>
    cases v with
    | int y =>
      have hx : ITy.read ⟨bt, .w64⟩ x % 2 ^ 64 = x % 2 ^ 64 := ity_read_emod_self ⟨bt, .w64⟩ x
      have hy : ITy.read ⟨bt, .w64⟩ y % 2 ^ 64 = y % 2 ^ 64 := ity_read_emod_self ⟨bt, .w64⟩ y
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
        Option.map_some, Val.bits?, Width.bits]
      rw [Int.mul_emod, hx, hy, ← Int.mul_emod]
    | num _ _ | pair _ _ => exact scratch_run_mulLo64 bt (.int x) _
  | num _ _ | pair _ _ => exact scratch_run_mulLo64 bt _ v

/-- Whether a `SymTerm` is a 64-bit modular addition (`add.u64` / `add.s64` / `add.b64`). -/
def isAdd64 : SymTerm → Bool
  | .app2 (.ibin .add ⟨_, .w64⟩) _ _ => true
  | _ => false

/-- Flattens nested 64-bit additions into a list of summands. -/
def flattenAdd64 : SymTerm → List SymTerm
  | .app2 (.ibin .add ⟨_, .w64⟩) a b => flattenAdd64 a ++ flattenAdd64 b
  | t => [t]

/-- Sum of 64-bit representations of a list of `SymTerm`s (`none` if any fails to evaluate to a
64-bit-representable value). -/
def evalBits64List {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : List SymTerm → Option ℤ
  | [] => some 0
  | t :: ts =>
    match (t.evalVal envV M₀).bind (Val.bits? .w64), evalBits64List envV M₀ ts with
    | some x, some s => some (x + s)
    | _, _ => none

theorem evalBits64List_append {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (l₁ l₂ : List SymTerm) :
    evalBits64List envV M₀ (l₁ ++ l₂) =
      match evalBits64List envV M₀ l₁, evalBits64List envV M₀ l₂ with
      | some s₁, some s₂ => some (s₁ + s₂)
      | _, _ => none := by
  induction l₁ with
  | nil =>
    cases h : evalBits64List envV M₀ l₂ <;> simp [evalBits64List, h]
  | cons a tl ih =>
    simp only [List.cons_append, evalBits64List, ih]
    cases (a.evalVal envV M₀).bind (Val.bits? .w64) with
    | none => rfl
    | some x =>
      cases evalBits64List envV M₀ tl with
      | none => rfl
      | some s₁ =>
        cases evalBits64List envV M₀ l₂ with
        | none => rfl
        | some s₂ => simp [add_assoc]

private theorem evalBits64_flattenAdd64 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (t : SymTerm) :
    ((t.evalVal envV M₀).bind (Val.bits? .w64)).map (· % 2 ^ 64) =
      (evalBits64List envV M₀ (flattenAdd64 t)).map (· % 2 ^ 64) := by
  induction t with
  | app2 f a b iha ihb =>
    cases f with
    | ibin op ty =>
      cases op with
      | add =>
        cases ty with
        | mk bty w =>
          cases w with
          | w64 =>
            simp only [flattenAdd64, evalBits64List_append, SymTerm.evalVal, Option.bind_eq_bind]
            have hstep : ((a.evalVal envV M₀).bind fun u => (b.evalVal envV M₀).bind fun v =>
                Fn2.evalVal envV M₀ (.ibin .add ⟨bty, .w64⟩) u v).bind (Val.bits? .w64) =
                match (a.evalVal envV M₀).bind (Val.bits? .w64), (b.evalVal envV M₀).bind (Val.bits? .w64) with
                | some x, some y => some ((x + y) % 2 ^ 64)
                | _, _ => none := by
              cases a.evalVal envV M₀ with
              | none => rfl
              | some u =>
                cases b.evalVal envV M₀ with
                | none => cases u.bits? .w64 <;> simp [Option.bind]
                | some v =>
                  simp only [Option.bind_some, Fn2.evalVal_add64]
                  cases u.bits? .w64 <;> cases v.bits? .w64 <;> rfl
            rw [hstep]
            cases ha : (a.evalVal envV M₀).bind (Val.bits? .w64) <;>
            cases hb : (b.evalVal envV M₀).bind (Val.bits? .w64) <;>
            cases hla : evalBits64List envV M₀ (flattenAdd64 a) <;>
            cases hlb : evalBits64List envV M₀ (flattenAdd64 b) <;>
              simp [ha, hb, hla, hlb] at iha ihb ⊢
            rw [Int.add_emod, iha, ihb, ← Int.add_emod]
          | w8 | w16 | w32 | w128 =>
            simp only [flattenAdd64, evalBits64List]
            cases (SymTerm.app2 (.ibin .add ⟨bty, _⟩) a b).evalVal envV M₀ |>.bind (Val.bits? .w64) <;> simp
      | _ =>
        simp only [flattenAdd64, evalBits64List]
        cases (SymTerm.app2 (.ibin _ ty) a b).evalVal envV M₀ |>.bind (Val.bits? .w64) <;> simp
    | _ =>
      simp only [flattenAdd64, evalBits64List]
      cases (SymTerm.app2 _ a b).evalVal envV M₀ |>.bind (Val.bits? .w64) <;> simp
  | _ =>
    simp only [flattenAdd64, evalBits64List]
    cases SymTerm.evalVal envV M₀ _ |>.bind (Val.bits? .w64) <;> simp

theorem evalVal_flattenAdd64 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {t : SymTerm} (hadd : isAdd64 t = true) :
    t.evalVal envV M₀ = (evalBits64List envV M₀ (flattenAdd64 t)).map (fun s => .int (s % 2 ^ 64)) := by
  cases t with
  | app2 f a b =>
    cases f with
    | ibin op ty =>
      cases op with
      | add =>
        cases ty with
        | mk bty w =>
          cases w with
          | w64 =>
            have iha := evalBits64_flattenAdd64 envV M₀ a
            have ihb := evalBits64_flattenAdd64 envV M₀ b
            simp only [flattenAdd64, evalBits64List_append, SymTerm.evalVal, Option.bind_eq_bind]
            have hstep : ((a.evalVal envV M₀).bind fun u => (b.evalVal envV M₀).bind fun v =>
                Fn2.evalVal envV M₀ (.ibin .add ⟨bty, .w64⟩) u v) =
                match (a.evalVal envV M₀).bind (Val.bits? .w64), (b.evalVal envV M₀).bind (Val.bits? .w64) with
                | some x, some y => some (.int ((x + y) % 2 ^ 64))
                | _, _ => none := by
              cases a.evalVal envV M₀ with
              | none => rfl
              | some u =>
                cases b.evalVal envV M₀ with
                | none => cases u.bits? .w64 <;> simp [Option.bind]
                | some v =>
                  simp only [Option.bind_some, Fn2.evalVal_add64]
            rw [hstep]
            cases ha : (a.evalVal envV M₀).bind (Val.bits? .w64) <;>
            cases hb : (b.evalVal envV M₀).bind (Val.bits? .w64) <;>
            cases hla : evalBits64List envV M₀ (flattenAdd64 a) <;>
            cases hlb : evalBits64List envV M₀ (flattenAdd64 b) <;>
              simp [ha, hb, hla, hlb] at iha ihb ⊢
            rw [Int.add_emod, iha, ihb, ← Int.add_emod]
          | _ => simp [isAdd64] at hadd
      | _ => simp [isAdd64] at hadd
    | _ => simp [isAdd64] at hadd
  | _ => simp [isAdd64] at hadd

/-- Partition a list of `SymTerm`s into `(tidOnly, other)`. -/
def splitTidOnly : List SymTerm → List SymTerm × List SymTerm
  | [] => ([], [])
  | t :: ts =>
    let (l₁, l₂) := splitTidOnly ts
    if isTidOnlyIntTerm t then (t :: l₁, l₂) else (l₁, t :: l₂)

theorem splitTidOnly_fst_all {l : List SymTerm} :
    ∀ t ∈ (splitTidOnly l).1, isTidOnlyIntTerm t = true := by
  induction l with
  | nil => intro t h; cases h
  | cons a tl ih =>
    simp only [splitTidOnly]
    split_ifs with ha
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · exact ha
      · exact ih t htl
    · exact ih

theorem evalBits64List_splitTidOnly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (l : List SymTerm) :
    evalBits64List envV M₀ l =
      match evalBits64List envV M₀ (splitTidOnly l).1, evalBits64List envV M₀ (splitTidOnly l).2 with
      | some s₁, some s₂ => some (s₁ + s₂)
      | _, _ => none := by
  induction l with
  | nil => simp [splitTidOnly, evalBits64List]
  | cons a tl ih =>
    simp only [splitTidOnly]
    split_ifs with ha
    · simp only [evalBits64List, ih]
      cases (a.evalVal envV M₀).bind (Val.bits? .w64) with
      | none => rfl
      | some x =>
        cases evalBits64List envV M₀ (splitTidOnly tl).1 with
        | none => rfl
        | some s₁ =>
          cases evalBits64List envV M₀ (splitTidOnly tl).2 with
          | none => rfl
          | some s₂ => simp [add_assoc]
    · simp only [evalBits64List, ih]
      cases (a.evalVal envV M₀).bind (Val.bits? .w64) with
      | none =>
        cases evalBits64List envV M₀ (splitTidOnly tl).1 <;> rfl
      | some x =>
        cases evalBits64List envV M₀ (splitTidOnly tl).1 with
        | none => rfl
        | some s₁ =>
          cases evalBits64List envV M₀ (splitTidOnly tl).2 with
          | none => rfl
          | some s₂ =>
            simp only [Option.some.injEq]
            ring

/-- Kernel-reducible sum of `tid`-only `SymTerm`s at thread index `tid`. -/
def evalTidOnlySum (tid : Nat) : List SymTerm → Option ℤ
  | [] => some 0
  | t :: ts =>
    match evalTidOnly tid t, evalTidOnlySum tid ts with
    | some x, some s => some (x + s)
    | _, _ => none

theorem evalBits64List_eq_evalTidOnlySum {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tid : Nat}
    (htid : envV .tid = some (.int tid)) {l : List SymTerm}
    (hall : ∀ t ∈ l, isTidOnlyIntTerm t = true) :
    evalBits64List envV M₀ l = evalTidOnlySum tid l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have ha := evalVal_of_isTidOnly (M₀ := M₀) htid (hall a (by simp))
    have htl := ih (fun t ht => hall t (by simp [ht]))
    simp only [evalBits64List, evalTidOnlySum, ha, htl]
    cases evalTidOnly tid a <;> simp [Val.bits?]

/-! ## 3. Bag Matching and Reflective `SymTerm` Equivalence Checker -/

/-- Remove the first element of `ys` matching `x` under `eq`, returning `none` if no match exists. -/
def eraseFirstMatch (eq : SymTerm → SymTerm → Bool) (x : SymTerm) : List SymTerm → Option (List SymTerm)
  | [] => none
  | y :: ys =>
    if eq x y then some ys
    else (eraseFirstMatch eq x ys).map (y :: ·)

/-- Check that `xs` and `ys` can be paired 1-to-1 under `eq`. -/
def matchBagCheck (eq : SymTerm → SymTerm → Bool) : List SymTerm → List SymTerm → Bool
  | [], [] => true
  | x :: xs, ys =>
    match eraseFirstMatch eq x ys with
    | some ys' => matchBagCheck eq xs ys'
    | none => false
  | _, _ => false

private theorem evalBits64List_eraseFirstMatch {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {eq : SymTerm → SymTerm → Bool}
    (heq : ∀ a b, eq a b = true → a.evalVal envV M₀ = b.evalVal envV M₀)
    {x : SymTerm} {ys ys' : List SymTerm}
    (her : eraseFirstMatch eq x ys = some ys') :
    evalBits64List envV M₀ ys =
      match (x.evalVal envV M₀).bind (Val.bits? .w64), evalBits64List envV M₀ ys' with
      | some vx, some s' => some (vx + s')
      | _, _ => none := by
  induction ys generalizing ys' with
  | nil => simp [eraseFirstMatch] at her
  | cons y tl ih =>
    simp only [eraseFirstMatch] at her
    split_ifs at her with hxy
    · simp only [Option.some.injEq] at her; subst her
      simp only [evalBits64List, heq x y hxy]
    · simp only [Option.map_eq_some_iff] at her
      obtain ⟨tl', htl', rfl⟩ := her
      simp only [evalBits64List, ih htl']
      cases (y.evalVal envV M₀).bind (Val.bits? .w64) with
      | none =>
        cases (x.evalVal envV M₀).bind (Val.bits? .w64) <;> rfl
      | some vy =>
        cases (x.evalVal envV M₀).bind (Val.bits? .w64) with
        | none => rfl
        | some vx =>
          cases evalBits64List envV M₀ tl' with
          | none => rfl
          | some s' =>
            simp only [Option.some.injEq]
            ring

theorem evalBits64List_of_matchBag {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {eq : SymTerm → SymTerm → Bool}
    (heq : ∀ a b, eq a b = true → a.evalVal envV M₀ = b.evalVal envV M₀) :
    ∀ {xs ys : List SymTerm}, matchBagCheck eq xs ys = true →
      evalBits64List envV M₀ xs = evalBits64List envV M₀ ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [matchBagCheck] at h
  | x :: xs, ys, h => by
    simp only [matchBagCheck] at h
    cases her : eraseFirstMatch eq x ys with
    | none => simp [her] at h
    | some ys' =>
      simp only [her] at h
      rw [evalBits64List_eraseFirstMatch heq her]
      simp only [evalBits64List, evalBits64List_of_matchBag heq h]

/-- Exhaustive check over `k ∈ [0, ntid)` that two `tid`-only integer `SymTerm`s evaluate identically. -/
def tidOnlyEquivCheck (ntid : Nat) (t₁ t₂ : SymTerm) : Bool :=
  (List.range ntid).all fun k => evalTidOnly k t₁ == evalTidOnly k t₂

/-- Exhaustive check over `k ∈ [0, ntid)` that two `tid`-only summand lists have equal sums mod `2^64`. -/
def tidOnlySumMod64Check (ntid : Nat) (l₁ l₂ : List SymTerm) : Bool :=
  (List.range ntid).all fun k =>
    match evalTidOnlySum k l₁, evalTidOnlySum k l₂ with
    | some s₁, some s₂ => s₁ % 2 ^ 64 == s₂ % 2 ^ 64
    | none, none => true
    | _, _ => false

/-- Pointwise ternary constructors whose `evalVal` depends solely on operand `evalVal`s. -/
def isPointwiseFn3 : Fn3 → Bool
  | .reduce _ _ | .familyReadOf _ _ _ => false
  | _ => true

/-- Fuel-bounded structural + modular-add64 + `tid`-only semantic equivalence checker. -/
def symTermEquivGo (ntid : Nat) : Nat → SymTerm → SymTerm → Bool
  | 0, t₁, t₂ => symTermEq t₁ t₂
  | fuel + 1, t₁, t₂ =>
    if symTermEq t₁ t₂ then true
    else if isTidOnlyIntTerm t₁ && isTidOnlyIntTerm t₂ then
      tidOnlyEquivCheck ntid t₁ t₂
    else if isAdd64 t₁ && isAdd64 t₂ then
      let (tid₁, oth₁) := splitTidOnly (flattenAdd64 t₁)
      let (tid₂, oth₂) := splitTidOnly (flattenAdd64 t₂)
      tidOnlySumMod64Check ntid tid₁ tid₂ &&
        matchBagCheck (symTermEquivGo ntid fuel) oth₁ oth₂
    else match t₁, t₂ with
      | .app1 f₁ a₁, .app1 f₂ a₂ => f₁ == f₂ && symTermEquivGo ntid fuel a₁ a₂
      | .app2 f₁ a₁ b₁, .app2 f₂ a₂ b₂ =>
        fn2SemEq f₁ f₂ && symTermEquivGo ntid fuel a₁ a₂ && symTermEquivGo ntid fuel b₁ b₂
      | .app3 f₁ a₁ b₁ c₁, .app3 f₂ a₂ b₂ c₂ =>
        isPointwiseFn3 f₁ && f₁ == f₂ && symTermEquivGo ntid fuel a₁ a₂ &&
          symTermEquivGo ntid fuel b₁ b₂ && symTermEquivGo ntid fuel c₁ c₂
      | _, _ => false

/-- General reflective semantic equivalence checker for `SymTerm`s over CTA thread index `i : Fin ntid`. -/
def symTermEquivCheck (ntid : Nat) (t₁ t₂ : SymTerm) : Bool :=
  symTermEquivGo ntid 64 t₁ t₂

theorem symTermEquivGo_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {ntid : Nat} {M₀ : Mem 𝕜} (c : Fin L.nctaid.size) (i : Fin ntid) :
    ∀ (fuel : Nat) {t₁ t₂ : SymTerm}, symTermEquivGo ntid fuel t₁ t₂ = true →
      t₁.evalVal (gridEnvV L ntid c i) M₀ = t₂.evalVal (gridEnvV L ntid c i) M₀
  | 0, t₁, t₂, h => by
    rw [(symTermEq_iff t₁ t₂).mp h]
  | fuel + 1, t₁, t₂, h => by
    unfold symTermEquivGo at h
    split_ifs at h with hsyn htid hadd
    · rw [(symTermEq_iff t₁ t₂).mp hsyn]
    · simp only [Bool.and_eq_true] at htid
      rw [evalVal_of_isTidOnly (gridEnvV_tid L ntid c i) htid.1,
          evalVal_of_isTidOnly (gridEnvV_tid L ntid c i) htid.2]
      simp only [tidOnlyEquivCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
      rw [h i.val i.isLt]
    · simp only [Bool.and_eq_true] at hadd h
      obtain ⟨hsum, hbag⟩ := h
      rw [evalVal_flattenAdd64 _ _ hadd.1, evalVal_flattenAdd64 _ _ hadd.2,
          evalBits64List_splitTidOnly _ _ (flattenAdd64 t₁),
          evalBits64List_splitTidOnly _ _ (flattenAdd64 t₂)]
      rw [evalBits64List_eq_evalTidOnlySum (gridEnvV_tid L ntid c i) (l := (splitTidOnly (flattenAdd64 t₁)).1) splitTidOnly_fst_all,
          evalBits64List_eq_evalTidOnlySum (gridEnvV_tid L ntid c i) (l := (splitTidOnly (flattenAdd64 t₂)).1) splitTidOnly_fst_all]
      have hoth := evalBits64List_of_matchBag (envV := gridEnvV L ntid c i) (M₀ := M₀)
        (fun a b hab => symTermEquivGo_sound c i fuel hab) hbag
      rw [hoth]
      simp only [tidOnlySumMod64Check, List.all_eq_true, List.mem_range] at hsum
      have hi_sum := hsum i.val i.isLt
      cases h1 : evalTidOnlySum i.val (splitTidOnly (flattenAdd64 t₁)).1 <;>
      cases h2 : evalTidOnlySum i.val (splitTidOnly (flattenAdd64 t₂)).1 <;>
        simp [h1, h2] at hi_sum ⊢
      cases evalBits64List (gridEnvV L ntid c i) M₀ (splitTidOnly (flattenAdd64 t₂)).2 with
      | none => rfl
      | some s_oth =>
        simp only [Option.map_some, Option.some.injEq, Val.int.injEq]
        rw [Int.add_emod, hi_sum, ← Int.add_emod]
    · cases t₁ <;> cases t₂ <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      case app1.app1 f₁ a₁ f₂ a₂ =>
        obtain ⟨rfl, ha⟩ := h
        simp only [SymTerm.evalVal, symTermEquivGo_sound c i fuel ha]
      case app2.app2 f₁ a₁ b₁ f₂ a₂ b₂ =>
        obtain ⟨⟨hf, ha⟩, hb⟩ := h
        simp only [SymTerm.evalVal, Option.bind_eq_bind,
          symTermEquivGo_sound c i fuel ha, symTermEquivGo_sound c i fuel hb]
        cases a₂.evalVal (gridEnvV L ntid c i) M₀ with
        | none => rfl
        | some u =>
          cases b₂.evalVal (gridEnvV L ntid c i) M₀ with
          | none => rfl
          | some v => exact fn2SemEq_evalVal _ _ hf u v
      case app3.app3 f₁ a₁ b₁ c₁ f₂ a₂ b₂ c₂ =>
        obtain ⟨⟨⟨⟨hpw, rfl⟩, ha⟩, hb⟩, hc⟩ := h
        have ha' := symTermEquivGo_sound (M₀ := M₀) c i fuel ha
        have hb' := symTermEquivGo_sound (M₀ := M₀) c i fuel hb
        have hc' := symTermEquivGo_sound (M₀ := M₀) c i fuel hc
        cases f₁ <;> simp only [isPointwiseFn3, Bool.false_eq_true] at hpw <;>
          simp only [SymTerm.evalVal, ha', hb', hc']

/-- Main soundness theorem for `symTermEquivCheck`. -/
theorem symTermEquivCheck_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {ntid : Nat} {M₀ : Mem 𝕜} (c : Fin L.nctaid.size) (i : Fin ntid)
    {t₁ t₂ : SymTerm} (h : symTermEquivCheck ntid t₁ t₂ = true) :
    t₁.evalVal (gridEnvV L ntid c i) M₀ = t₂.evalVal (gridEnvV L ntid c i) M₀ :=
  symTermEquivGo_sound c i 64 h

/-! ## 4. Power-of-Two Modular Divisibility Checker (`modDivCheck` & `divParamsCheck`) -/

/-- Check that a `tid`-only integer term is divisible by `d` for all `tid < ntid`. -/
def tidDivCheck (d ntid : Nat) (t : SymTerm) : Bool :=
  isTidOnlyIntTerm t &&
  (List.range ntid).all fun k =>
    match evalTidOnly k t with
    | some z => z % (d : ℤ) == 0
    | none => true

private theorem dvd_of_tidDivCheck {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {d : Nat} {L : Launch 𝕜} {ntid : Nat} {M₀ : Mem 𝕜}
    (c : Fin L.nctaid.size) (i : Fin ntid) {t : SymTerm}
    (h : tidDivCheck d ntid t = true) {v : Val 𝕜}
    (hev : t.evalVal (gridEnvV L ntid c i) M₀ = some v) :
    ∃ z : ℤ, v = .int z ∧ (d : ℤ) ∣ z := by
  simp only [tidDivCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨ht, hall⟩ := h
  rw [evalVal_of_isTidOnly (M₀ := M₀) (gridEnvV_tid L ntid c i) ht] at hev
  cases htd : evalTidOnly i.val t with
  | none => simp [htd] at hev
  | some z₀ =>
    simp only [htd, Option.map_some, Option.some.injEq] at hev; subst hev
    have hi := hall i.val i.isLt
    simp only [htd, beq_iff_eq] at hi
    exact ⟨z₀, rfl, Int.dvd_of_emod_eq_zero hi⟩

/-- Check that every value produced by `t` is an integer `.int z` divisible by `d` (for `d ∣ 2^32`),
given parameter `(offset, width)` pairs known to hold integers divisible by `d`. -/
def modDivCheck (d : Nat) (ntid : Nat) (divParams : List (Nat × Width)) : SymTerm → Bool
  | .const z => z % (d : ℤ) == 0
  | .var (.param off .w64) => divParams.contains (off, .w64)
  | .var (.param off .w32) => divParams.contains (off, .w32)
  | .app2 (.ibin .add ⟨_, .w64⟩) a b =>
    modDivCheck d ntid divParams a && modDivCheck d ntid divParams b
  | .app2 (.ibin .mulLo ⟨_, .w64⟩) a b =>
    modDivCheck d ntid divParams a || modDivCheck d ntid divParams b
  | .app2 (.shl ⟨bty, .w64⟩) a (.const s) =>
    (0 ≤ s && s < 64 &&
      (modDivCheck d ntid divParams a ||
       (d % (2 ^ s.toNat) == 0 && modDivCheck (d / (2 ^ s.toNat)) ntid divParams a))) ||
    tidDivCheck d ntid (.app2 (.shl ⟨bty, .w64⟩) a (.const s))
  | .app1 (.cvt ss .w32 sd .w64 .w64) a =>
    modDivCheck d ntid divParams a ||
    tidDivCheck d ntid (.app1 (.cvt ss .w32 sd .w64 .w64) a)
  | t => tidDivCheck d ntid t

private theorem dvd_mod_of_dvd {d : Nat} {a m : ℤ} (hdm : (d : ℤ) ∣ m) (hda : (d : ℤ) ∣ a) :
    (d : ℤ) ∣ a % m := by
  have hq : m * (a / m) + a % m = a := Int.mul_ediv_add_emod a m
  have hd_sub : (d : ℤ) ∣ a - m * (a / m) := dvd_sub hda (dvd_mul_of_dvd_left hdm _)
  have heq : a - m * (a / m) = a % m := by omega
  rwa [heq] at hd_sub

private theorem dvd_toSigned_of_dvd {d : Nat} {w : Width} {z : ℤ}
    (hdw : (d : ℤ) ∣ 2 ^ w.bits) (hdz : (d : ℤ) ∣ z) :
    (d : ℤ) ∣ toSigned w z := by
  unfold toSigned
  split_ifs
  · exact dvd_sub hdz hdw
  · exact hdz

/-- Soundness of `modDivCheck`: if `modDivCheck d ntid divParams t = true`, then ANY value `v`
that `t` evaluates to is an `.int z` with `(d : ℤ) ∣ z`. -/
theorem dvd_of_modDivCheck {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {d : Nat} (hd32 : (d : ℤ) ∣ 2 ^ 32)
    {L : Launch 𝕜} {ntid : Nat} {M₀ : Mem 𝕜} {divParams : List (Nat × Width)}
    (hdivP : ∀ p ∈ divParams, ∀ (v : Val 𝕜),
      L.param.load p.1 p.2 = some v → ∃ z : ℤ, v = .int z ∧ (d : ℤ) ∣ z)
    (c : Fin L.nctaid.size) (i : Fin ntid) :
    ∀ {t : SymTerm}, modDivCheck d ntid divParams t = true →
      ∀ {v : Val 𝕜}, t.evalVal (gridEnvV L ntid c i) M₀ = some v →
        ∃ z : ℤ, v = .int z ∧ (d : ℤ) ∣ z := by
  intro t
  induction t generalizing d with
  | const c₀ =>
    intro h v hev
    simp only [SymTerm.evalVal, Option.some.injEq] at hev; subst hev
    simp only [modDivCheck, beq_iff_eq] at h
    exact ⟨c₀, rfl, Int.dvd_of_emod_eq_zero h⟩
  | var vr =>
    intro h v hev
    cases vr with
    | param off w =>
      cases w with
      | w64 =>
        simp only [modDivCheck, List.contains_eq_mem, decide_eq_true_eq] at h
        exact hdivP (off, .w64) h v hev
      | w32 =>
        simp only [modDivCheck, List.contains_eq_mem, decide_eq_true_eq] at h
        exact hdivP (off, .w32) h v hev
      | w8 | w16 | w128 => exact dvd_of_tidDivCheck c i h hev
    | _ => exact dvd_of_tidDivCheck c i h hev
  | unknown =>
    intro _ _ hev; simp [SymTerm.evalVal] at hev
  | app1 f a iha =>
    intro h v hev
    have hd64 : (d : ℤ) ∣ 2 ^ 64 := dvd_trans hd32 (by norm_num)
    cases f with
    | cvt ss st sd dt dw =>
      cases st <;> cases dt <;> cases dw <;>
        first
        | exact dvd_of_tidDivCheck c i h hev
        | (simp only [modDivCheck, Bool.or_eq_true] at h
           rcases h with ha | htid
           · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
             obtain ⟨u, hu, hfu⟩ := hev
             obtain ⟨x, rfl, hdx⟩ := iha hd32 hdivP ha hu
             simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
               Width.bits, Option.map_some, Option.some.injEq] at hfu
             subst hfu
             refine ⟨_, rfl, dvd_mod_of_dvd hd64 ?_⟩
             have hr : (d : ℤ) ∣ (if ss = true then toSigned .w32 (x % 2 ^ 32) else x % 2 ^ 32) % 2 ^ 64 := by
               apply dvd_mod_of_dvd hd64
               split_ifs
               · exact dvd_toSigned_of_dvd hd32 (dvd_mod_of_dvd hd32 hdx)
               · exact dvd_mod_of_dvd hd32 hdx
             simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
             exact hr
           · exact dvd_of_tidDivCheck c i htid hev)
    | _ => exact dvd_of_tidDivCheck c i h hev
  | app2 f a b iha ihb =>
    intro h v hev
    have hd64 : (d : ℤ) ∣ 2 ^ 64 := dvd_trans hd32 (by norm_num)
    cases f with
    | ibin op ty =>
      cases op with
      | add =>
        cases ty with
        | mk bty w =>
          cases w with
          | w64 =>
            simp only [modDivCheck, Bool.and_eq_true] at h
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
            obtain ⟨u₁, hu₁, u₂, hu₂, hfuv⟩ := hev
            obtain ⟨x, rfl, hdx⟩ := iha hd32 hdivP h.1 hu₁
            obtain ⟨y, rfl, hdy⟩ := ihb hd32 hdivP h.2 hu₂
            rw [Fn2.evalVal_add64] at hfuv
            simp only [Val.bits?, Option.some.injEq] at hfuv; subst hfuv
            exact ⟨(x + y) % 2 ^ 64, rfl, dvd_mod_of_dvd hd64 (dvd_add hdx hdy)⟩
          | _ => exact dvd_of_tidDivCheck c i h hev
      | mulLo =>
        cases ty with
        | mk bty w =>
          cases w with
          | w64 =>
            simp only [modDivCheck, Bool.or_eq_true] at h
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
            obtain ⟨u₁, hu₁, u₂, hu₂, hfuv⟩ := hev
            rw [Fn2.evalVal_mulLo64] at hfuv
            rcases h with ha | hb
            · obtain ⟨x, rfl, hdx⟩ := iha hd32 hdivP ha hu₁
              simp only [Val.bits?] at hfuv
              cases hu2b : u₂.bits? .w64 with
              | none => simp [hu2b] at hfuv
              | some y =>
                simp only [hu2b, Option.some.injEq] at hfuv; subst hfuv
                exact ⟨(x * y) % 2 ^ 64, rfl, dvd_mod_of_dvd hd64 (dvd_mul_of_dvd_left hdx y)⟩
            · obtain ⟨y, rfl, hdy⟩ := ihb hd32 hdivP hb hu₂
              simp only [Val.bits?] at hfuv
              cases hu1b : u₁.bits? .w64 with
              | none => simp [hu1b] at hfuv
              | some x =>
                simp only [hu1b, Option.some.injEq] at hfuv; subst hfuv
                exact ⟨(x * y) % 2 ^ 64, rfl, dvd_mod_of_dvd hd64 (dvd_mul_of_dvd_right hdy x)⟩
          | _ => exact dvd_of_tidDivCheck c i h hev
      | _ => exact dvd_of_tidDivCheck c i h hev
    | shl ty =>
      cases ty with
      | mk bty w =>
        cases w with
        | w64 =>
          cases b with
          | const s =>
            simp only [modDivCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq] at h
            rcases h with ⟨⟨hs0, hs64⟩, hda | ⟨hdmod, hda'⟩⟩ | htid
            · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
              obtain ⟨u₁, hu₁, u₂, hu₂, hfuv⟩ := hev
              simp only [Option.some.injEq] at hu₂; subst hu₂
              obtain ⟨x, rfl, hdx⟩ := iha hd32 hdivP hda hu₁
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Width.bits, Option.map_some, Option.some.injEq] at hfuv
              subst hfuv
              exact ⟨_, rfl, dvd_mod_of_dvd hd64 (dvd_mul_of_dvd_left hdx _)⟩
            · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
              obtain ⟨u₁, hu₁, u₂, hu₂, hfuv⟩ := hev
              simp only [Option.some.injEq] at hu₂; subst hu₂
              have hdk_eq : d / 2 ^ s.toNat * 2 ^ s.toNat = d := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdmod)
              have hdk_dvd : ((d / 2 ^ s.toNat : Nat) : ℤ) ∣ (d : ℤ) :=
                ⟨(2 ^ s.toNat : ℤ), by exact_mod_cast hdk_eq.symm⟩
              have hd'32 : ((d / 2 ^ s.toNat : Nat) : ℤ) ∣ 2 ^ 32 := dvd_trans hdk_dvd hd32
              have hdivP' : ∀ p ∈ divParams, ∀ (v : Val 𝕜),
                  L.param.load p.1 p.2 = some v → ∃ z : ℤ, v = .int z ∧ ((d / 2 ^ s.toNat : Nat) : ℤ) ∣ z := by
                intro p hp v' hv'
                obtain ⟨z, rfl, hdz⟩ := hdivP p hp v' hv'
                exact ⟨z, rfl, dvd_trans hdk_dvd hdz⟩
              obtain ⟨x, rfl, hdx⟩ := iha hd'32 hdivP' hda' hu₁
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Width.bits, Option.map_some, Option.some.injEq] at hfuv
              subst hfuv
              refine ⟨_, rfl, dvd_mod_of_dvd hd64 ?_⟩
              have hmin : min s.toNat 64 = s.toNat := by omega
              rw [hmin]
              have hmul_dvd : ((d / 2 ^ s.toNat : Nat) : ℤ) * (2 ^ s.toNat : ℤ) ∣ x * (2 ^ s.toNat : ℤ) :=
                mul_dvd_mul_right hdx (2 ^ s.toNat : ℤ)
              have heq_d : ((d / 2 ^ s.toNat : Nat) : ℤ) * (2 ^ s.toNat : ℤ) = (d : ℤ) := by
                exact_mod_cast hdk_eq
              simpa only [heq_d] using hmul_dvd
            · exact dvd_of_tidDivCheck c i htid hev
          | _ => exact dvd_of_tidDivCheck c i h hev
        | _ => exact dvd_of_tidDivCheck c i h hev
    | _ => exact dvd_of_tidDivCheck c i h hev
  | app3 f a b d_t _ _ _ =>
    intro h v hev
    exact dvd_of_tidDivCheck c i h hev

/-- Whether a `SrcType` decodes `.int` values cleanly at width `w` while preserving divisibility
modulo `d ∣ 2 ^ w.bits`. -/
def isIntLikeSrcType (w : Width) : SrcType → Bool
  | .pointer _ => w == .w64
  | .int .w32 _ => w == .w32
  | .int .w64 _ => w == .w64
  | _ => false

/-- Check that every `(off, w) ∈ divParams` is backed by an entry `(srcName, k) ∈ divisibleBy`
with `d ∣ k` pointing to `L.param` at offset `off` and width `w`. -/
def divParamsCheck (binding : Binding) (params : List Param) (divisibleBy : List (String × ℕ))
    (d : Nat) (divParams : List (Nat × Width)) : Bool :=
  divParams.all fun (off, w) =>
    divisibleBy.any fun (srcName, k) =>
      k % d == 0 &&
      match binding srcName with
      | some (.param ptxName delta ty) =>
        isIntLikeSrcType w ty &&
        match params.find? (·.name == ptxName) with
        | some p => p.offset + delta == off
        | none => false
      | _ => false

/-- Extract parameter divisibility directly from `MemSpec.Specialized` (`hpre.2.1`) via `by decide`. -/
theorem paramDiv_of_specialized {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {L : Launch 𝕜} {d : Nat} {divParams : List (Nat × Width)}
    (hd32 : (d : ℤ) ∣ 2 ^ 32)
    (hspec : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).Specialized L)
    (hchk : divParamsCheck binding params divisibleBy d divParams = true) :
    ∀ p ∈ divParams, ∀ (v : Val 𝕜),
      L.param.load p.1 p.2 = some v → ∃ z : ℤ, v = .int z ∧ (d : ℤ) ∣ z := by
  have hd64 : (d : ℤ) ∣ 2 ^ 64 := dvd_trans hd32 (by norm_num)
  simp only [divParamsCheck, List.all_eq_true, List.any_eq_true] at hchk
  intro ⟨off, w⟩ hmem v hv
  obtain ⟨⟨srcName, k⟩, hdiv_mem, hmatch⟩ := hchk (off, w) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨hkd, hbind⟩ := hmatch
  have hdivAt : DivisibleAt binding params L srcName k := hspec (srcName, k) hdiv_mem
  obtain ⟨sv, z_sv, hsrc, htoInt, hk_dvd⟩ := hdivAt
  cases hb : binding srcName with
  | none => simp [hb] at hbind
  | some bnd =>
    cases bnd with
    | param ptxName delta ty =>
      simp only [hb, Bool.and_eq_true] at hbind
      obtain ⟨hity, hfind⟩ := hbind
      cases hf : params.find? (·.name == ptxName) with
      | none => simp [hf] at hfind
      | some prm =>
        simp only [hf, beq_iff_eq] at hfind
        unfold srcVar at hsrc
        simp only [hb, hf, Option.bind_eq_bind, Option.bind_some] at hsrc
        unfold Spec.Lowering.read at hsrc
        have hsum_eq : (prm.offset : ℤ) + (delta : ℤ) = (off : ℤ) := by omega
        have hnonneg : ¬ ((off : ℕ) : ℤ) < 0 := by omega
        rw [hsum_eq] at hsrc
        simp only [hnonneg, ↓reduceIte, Int.toNat_natCast] at hsrc
        have hptxW : ty.ptxWidth = some w := by
          cases ty with
          | pointer _ =>
            simp only [isIntLikeSrcType, beq_iff_eq] at hity; subst hity; rfl
          | int w' _ =>
            cases w' <;> simp only [isIntLikeSrcType, beq_iff_eq, Bool.false_eq_true] at hity <;>
              (subst hity; rfl)
          | float _ | bool => simp [isIntLikeSrcType] at hity
        simp only [hptxW, Option.bind_some] at hsrc
        have hload : MemRead.load L.param off w = some v := hv
        rw [hload, Option.bind_some] at hsrc
        have hd_k : (d : ℤ) ∣ (k : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hkd)
        have hd_zsv : (d : ℤ) ∣ z_sv := dvd_trans hd_k hk_dvd
        cases ty with
        | pointer target =>
          cases v <;> simp [SrcType.decode] at hsrc
          case int bits =>
            subst hsrc
            simp only [SrcValue.toInt, Option.some.injEq] at htoInt; subst htoInt
            exact ⟨bits, rfl, hd_zsv⟩
        | int w' signed =>
          have hweq : (w' = .w32 ∨ w' = .w64) ∧ w' = w := by
            cases w' <;> simp only [isIntLikeSrcType, beq_iff_eq, Bool.false_eq_true] at hity <;>
              exact ⟨by simp, hity.symm⟩
          obtain ⟨hw3264, rfl⟩ := hweq
          cases signed with
          | false =>
            cases v <;> simp [SrcType.decode] at hsrc
            case int bits =>
              subst hsrc
              simp only [SrcValue.toInt, Option.some.injEq] at htoInt; subst htoInt
              exact ⟨bits, rfl, hd_zsv⟩
          | true =>
            cases v <;> simp [SrcType.decode] at hsrc
            case int bits =>
              subst hsrc
              simp only [SrcValue.toInt, Option.some.injEq] at htoInt; subst htoInt
              have hd_w : (d : ℤ) ∣ 2 ^ w'.bits := by
                rcases hw3264 with rfl | rfl
                · exact hd32
                · exact hd64
              split_ifs at hd_zsv
              · exact ⟨bits, rfl, hd_zsv⟩
              · have : bits = (bits - 2 ^ w'.bits) + 2 ^ w'.bits := by ring
                rw [this]
                exact ⟨_, rfl, dvd_add hd_zsv hd_w⟩
        | float _ | bool => simp [isIntLikeSrcType] at hity
    | _ => simp [hb] at hbind

/-! ## 5. Reflective Concrete-to-`KernelSummary` & `GridBridge` Dischargers -/

/-- Check that guard `g₁` semantically implies guard `g₂` for every thread `i : Fin ntid`:
either `g₂` is constant `1`, or `g₁` and `g₂` are semantically equivalent. -/
def guardImpliesCheck (ntid : Nat) (g₁ g₂ : SymTerm) : Bool :=
  symTermEq g₂ (.const 1) || symTermEquivCheck ntid g₁ g₂

theorem guardImplies_of_check {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {ntid : Nat} {M₀ : Mem 𝕜} (c : Fin L.nctaid.size) (i : Fin ntid)
    {g₁ g₂ : SymTerm} (h : guardImpliesCheck ntid g₁ g₂ = true)
    (hg₁ : g₁.holdsIn (gridEnvV L ntid c i) M₀) :
    g₂.holdsIn (gridEnvV L ntid c i) M₀ := by
  simp only [guardImpliesCheck, Bool.or_eq_true] at h
  rcases h with hc1 | heq
  · rw [(symTermEq_iff g₂ (.const 1)).mp hc1]
    simp [SymTerm.holdsIn, Summary.HoldsIn, SymTerm.evalVal]
  · unfold SymTerm.holdsIn Summary.HoldsIn at hg₁ ⊢
    rwa [← symTermEquivCheck_sound c i heq]

/-- Helper constructing `t + k` in 64-bit modular arithmetic. -/
def add64Const (t : SymTerm) (k : ℤ) : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) t (.const k)

/-- General `ConcreteWritesMatch` checker up to `symTermEquivCheck` (handles both exact and
algebraically simplified write addresses/guards). -/
def writesMatchEquivCheck (ntid : Nat) (E : KernelSummary) (ws : List SymGlobalWrite) : Bool :=
  ws.length == E.writes.length &&
  (ws.zip E.writes).all fun (cw, ew) =>
    Summary.widthOfBytes ew.bytes == some cw.width &&
    symTermEquivCheck ntid cw.guard ew.guard &&
    symTermEquivCheck ntid cw.addr ew.addr

theorem concreteWritesMatch_of_equivCheck {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {ws : List SymGlobalWrite}
    (h : writesMatchEquivCheck E.ntid E ws = true) :
    ConcreteWritesMatch E L M₀ ws := by
  simp only [writesMatchEquivCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hget : ∀ j (hj : j < E.writes.length),
      Summary.widthOfBytes E.writes[j].bytes = some (ws[j]'(hlen.symm ▸ hj)).width ∧
      symTermEquivCheck E.ntid (ws[j]'(hlen.symm ▸ hj)).guard E.writes[j].guard = true ∧
      symTermEquivCheck E.ntid (ws[j]'(hlen.symm ▸ hj)).addr E.writes[j].addr = true := by
    intro j hj
    have hmem : (ws[j]'(hlen.symm ▸ hj), E.writes[j]) ∈ ws.zip E.writes := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [hlen, hj], by simp⟩
    have hj_ok := hall _ hmem
    exact ⟨hj_ok.1.1, hj_ok.1.2, hj_ok.2⟩
  exact {
    len_eq := hlen
    width_eq := fun j hj => (hget j hj).1
    guard_eq := fun j hj c i => symTermEquivCheck_sound c i (hget j hj).2.1
    addr_eq := fun j hj c i _ => symTermEquivCheck_sound c i (hget j hj).2.2
  }

/-- Check that every `st.v*` vector-store base `b ∈ bs` has `b.len * b.width.bytes` dividing `2^32`
and `b.addr` divisible by `b.len * b.width.bytes` (guaranteeing zero 64-bit wrap-around!). -/
def stvBasesAlignedCheck (ntid : Nat) (divParams : List (Nat × Width)) (bs : List SymStvBase) : Bool :=
  bs.all fun b =>
    let align := b.len * b.width.bytes
    0 < align && (2 ^ 32) % align == 0 && modDivCheck align ntid divParams b.addr

private theorem stv_noWrap_of_dvd {align len wbytes p j : Nat}
    (halign : align = len * wbytes) (hpos : 0 < align)
    (hdvd64 : align ∣ 2 ^ 64) (hdvd_p : align ∣ p) (hlt : p < 2 ^ 64) (hj : j < len) :
    p + j * wbytes < 2 ^ 64 := by
  obtain ⟨q, hq⟩ := hdvd_p
  obtain ⟨m, hm⟩ := hdvd64
  have hqm : q < m := Nat.lt_of_mul_lt_mul_left (by omega : align * q < align * m)
  have hp_le : p + align ≤ 2 ^ 64 := by
    have hmul : align * (q + 1) ≤ align * m := Nat.mul_le_mul_left _ hqm
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hj_le : (j + 1) * wbytes ≤ len * wbytes := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hj_le
  have hwpos : 0 < wbytes := by
    by_contra h0
    have : wbytes = 0 := by omega
    rw [this, Nat.mul_zero] at halign; omega
  omega

theorem stvNoWrap_of_check {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {ntid : Nat} {M₀ : Mem 𝕜} {divParams : List (Nat × Width)}
    {bs : List SymStvBase}
    (hdivP : ∀ p ∈ divParams, ∀ (v : Val 𝕜),
      L.param.load p.1 p.2 = some v → ∃ z : ℤ, v = .int z ∧
        ∀ b ∈ bs, ((b.len * b.width.bytes : Nat) : ℤ) ∣ z)
    (hchk : stvBasesAlignedCheck ntid divParams bs = true)
    (c : Fin L.nctaid.size) (i : Fin ntid) :
    ∀ b ∈ bs, ∀ p : Nat,
      b.addr.evalVal (gridEnvV L ntid c i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64 := by
  simp only [stvBasesAlignedCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  intro b hb p hp hlt j hj
  obtain ⟨⟨hpos, hdvd32_nat⟩, hmod⟩ := hchk b hb
  have hdvd32 : ((b.len * b.width.bytes : Nat) : ℤ) ∣ 2 ^ 32 :=
    Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hdvd32_nat)
  obtain ⟨z, hz_eq, hz_dvd⟩ := dvd_of_modDivCheck hdvd32
    (fun q hq v hv => let ⟨z, hz, hall⟩ := hdivP q hq v hv; ⟨z, hz, hall b hb⟩)
    c i hmod hp
  simp only [Val.int.injEq] at hz_eq; subst hz_eq
  have hdvd_nat : b.len * b.width.bytes ∣ p := Int.ofNat_dvd.mp hz_dvd
  have hdvd64 : b.len * b.width.bytes ∣ 2 ^ 64 :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hdvd32_nat) (by decide)
  exact stv_noWrap_of_dvd rfl hpos hdvd64 hdvd_nat hlt hj

/-- Specialized 1-line `stvBasesAlignedCheck` for a fixed uniform alignment `d` (e.g. `d = 16`). -/
def stvBasesAlignedAtCheck (d ntid : Nat) (divParams : List (Nat × Width)) (bs : List SymStvBase) : Bool :=
  bs.all fun b =>
    let align := b.len * b.width.bytes
    0 < align && d % align == 0 && modDivCheck d ntid divParams b.addr

theorem stvNoWrap_of_alignedAtCheck {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {d : Nat} (hd32 : (d : ℤ) ∣ 2 ^ 32)
    {L : Launch 𝕜} {ntid : Nat} {M₀ : Mem 𝕜} {divParams : List (Nat × Width)}
    {bs : List SymStvBase}
    (hdivP : ∀ p ∈ divParams, ∀ (v : Val 𝕜),
      L.param.load p.1 p.2 = some v → ∃ z : ℤ, v = .int z ∧ (d : ℤ) ∣ z)
    (hchk : stvBasesAlignedAtCheck d ntid divParams bs = true)
    (c : Fin L.nctaid.size) (i : Fin ntid) :
    ∀ b ∈ bs, ∀ p : Nat,
      b.addr.evalVal (gridEnvV L ntid c i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64 := by
  simp only [stvBasesAlignedAtCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  intro b hb p hp hlt j hj
  obtain ⟨⟨hpos, hd_div⟩, hmod⟩ := hchk b hb
  obtain ⟨z, hz_eq, hz_dvd⟩ := dvd_of_modDivCheck hd32 hdivP c i hmod hp
  simp only [Val.int.injEq] at hz_eq; subst hz_eq
  have hd_nat : d ∣ p := Int.ofNat_dvd.mp hz_dvd
  have halign_dvd_d : b.len * b.width.bytes ∣ d := Nat.dvd_of_mod_eq_zero hd_div
  have halign_dvd_p : b.len * b.width.bytes ∣ p := Nat.dvd_trans halign_dvd_d hd_nat
  have hd_dvd64 : d ∣ 2 ^ 64 :=
    Nat.dvd_trans (Int.ofNat_dvd.mp hd32) (by decide)
  have halign_dvd64 : b.len * b.width.bytes ∣ 2 ^ 64 := Nat.dvd_trans halign_dvd_d hd_dvd64
  exact stv_noWrap_of_dvd rfl hpos halign_dvd64 halign_dvd_p hlt hj

private theorem bytes_of_widthOfBytes {n : Nat} {w : Width} (h : Summary.widthOfBytes n = some w) :
    w.bytes = n := by
  unfold Summary.widthOfBytes at h
  split at h <;> cases h <;> rfl

/-- Helper: every enabled write `sw ∈ W_conc` matching `E.writes` under `WritesLand` satisfies `b < 2^64`. -/
private theorem write_lt_2p64_of_writeLands {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {W_conc : List SymGlobalWrite}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hL : E.LaunchFits block L)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    {c : Fin L.nctaid.size} {i : Fin E.ntid} {sw : SymGlobalWrite} {b : Nat}
    (hsw : sw ∈ W_conc) (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ b) :
    b < 2 ^ 64 := by
  obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hsw
  have hj : j < E.writes.length := hmatch.len_eq ▸ hj'
  obtain ⟨-, -, hspec, -, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  obtain ⟨layout, hlayout, -, -⟩ := hforms sz₀
  dsimp only [MemSpec.of, MemSpec.HasViewForms] at hlayout
  have hguard : E.writes[j].guard.holdsIn (gridEnvV L E.ntid c i) M₀ := by
    have h := hrun.1; rw [hmatch.guard_eq j hj c i] at h; exact h
  have haddr : E.writes[j].addr.evalIntS (Summary.threadEnv L (L.nctaid.pos c.val) i.val) M₀ = some (b : ℤ) := by
    rw [evalInt_eq_some_iff]; have h := hrun.2.1; rw [hmatch.addr_eq j hj c i hguard] at h; exact h
  dsimp only [MemSpec.of, KernelSummary.WritesLand, KernelSummary.WriteLands] at hland
  obtain ⟨view, hview, f_layout, hf, _, -, start, hstart, hspan, hcellw, hrunW⟩ :=
    hland L M₀ sz₀ s₀ i₀ hL hspec hpre₀ E.writes[j] (List.getElem_mem hj)
      (L.nctaid.pos c.val) i.val (inGrid_of_fin c i) hguard layout hlayout
  dsimp only [SymTerm.evalIntS] at haddr
  rw [haddr, Option.some.injEq] at hstart; subst hstart
  have hmem_sz := hmem sz₀ s₀ i₀ hpre₀
  have hin : view ∈ layout.outputs := List.mem_of_getElem? hview
  rcases hrunW with hrunW | ⟨-, hpad⟩
  · obtain ⟨hshape₀, hat₀⟩ := hrunW 0 hspan
    obtain ⟨idx₀, hidx₀⟩ := hshape₀.exists_toInts
    obtain ⟨p₀, target₀, w_t₀, heval₀, hw_t₀, hbytes₀, hstart₀, halign₀⟩ := hat₀ idx₀ hidx₀
    obtain ⟨h0₀, hlt₀⟩ := ((hmem_sz.1 layout hlayout).2 view hin f_layout hf) idx₀ p₀ target₀ w_t₀ heval₀ hw_t₀
    have hs := (Summary.run_places hspan hcellw hspan hbytes₀ ⟨h0₀, hlt₀⟩ ⟨h0₀, hlt₀⟩
      hstart₀ hstart₀ halign₀).1
    have := w_t₀.bytes_pos
    omega
  · obtain ⟨-, p₀, w_t₀, hcell₀, hbytes₀, hstart₀, halign₀, -⟩ := hpad 0 hspan
    obtain ⟨h0₀, hlt₀⟩ := ((hmem_sz.2.2.2.2.2.2 layout hlayout E.writes[j].elem.view view hview).1 p₀ w_t₀ hcell₀).1
    have hs := (Summary.run_places hspan hcellw hspan hbytes₀ ⟨h0₀, hlt₀⟩ ⟨h0₀, hlt₀⟩
      hstart₀ hstart₀ halign₀).1
    have := w_t₀.bytes_pos
    omega

/-- Check that every `.w32` write in `ws` is either 8-byte aligned with a companion `.w32` write at
`addr + 4`, or is at `base + 4` for an 8-byte-aligned `base` (making `b % 8 = 4 ≠ 0`). -/
def writesPaired32Check (ntid : Nat) (divParams8 : List (Nat × Width)) (ws : List SymGlobalWrite) : Bool :=
  ws.all fun w =>
    if w.width == .w64 then true
    else if w.width == .w32 then
      (modDivCheck 8 ntid divParams8 w.addr &&
        ws.any fun w' =>
          w'.width == .w32 &&
          guardImpliesCheck ntid w.guard w'.guard &&
          symTermEquivCheck ntid w'.addr (add64Const w.addr 4)) ||
      (ws.any fun w0 =>
        modDivCheck 8 ntid divParams8 w0.addr &&
        symTermEquivCheck ntid w.addr (add64Const w0.addr 4))
    else false

theorem writesEvenPaired_of_check {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {W_conc : List SymGlobalWrite}
    {divParams8 : List (Nat × Width)}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hL : E.LaunchFits block L)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hdiv8 : ∀ p ∈ divParams8, ∀ (v : Val 𝕜),
      L.param.load p.1 p.2 = some v → ∃ z : ℤ, v = .int z ∧ (8 : ℤ) ∣ z)
    (hchk : writesPaired32Check E.ntid divParams8 W_conc = true) :
    WritesEvenPaired L E.ntid M₀ W_conc := by
  have h8 : (8 : ℤ) ∣ 2 ^ 32 := by norm_num
  simp only [writesPaired32Check, List.all_eq_true] at hchk
  apply writesEvenPaired_of_w32_pairs
  · intro sw hsw
    have hc := hchk sw hsw
    cases hw : sw.width <;> simp [hw] at hc ⊢
  · intro c i sw b hsw hrun hw32 hmod8
    have hc := hchk sw hsw
    simp only [hw32, beq_iff_eq, reduceCtorEq, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true] at hc
    rcases hc with ⟨_, w', hw', hpair⟩ | ⟨w0, _, hmod0, heq0⟩
    · obtain ⟨⟨hw'32, hgi⟩, haddr_eq⟩ := hpair
      have hb_lt : b < 2 ^ 64 := write_lt_2p64_of_writeLands hforms hL hland hpre hmatch hsw hrun
      refine ⟨w', hw', ?_, ?_, ?_⟩
      · exact guardImplies_of_check c i hgi hrun.1
      · rw [symTermEquivCheck_sound c i haddr_eq]
        simp only [add64Const, SymTerm.evalVal, Option.bind_eq_bind, hrun.2.1, Option.bind_some,
          Fn2.evalVal_add64, Val.bits?]
        have hlt4 : (b : ℤ) + 4 < 2 ^ 64 := by omega
        have hmod_eq : ((b : ℤ) + 4) % 2 ^ 64 = ((b + 4 : Nat) : ℤ) := by
          rw [Int.emod_eq_of_lt (by omega) hlt4]; push_cast; rfl
        rw [hmod_eq]
      · rw [hw'32, Width.bytes]; omega
    · -- `sw.addr ≡ add64Const w0.addr 4` with `8 ∣ w0.addr` → `b % 8 = 4`, contradicting `b % 8 = 0`!
      have hev := hrun.2.1
      rw [symTermEquivCheck_sound c i heq0] at hev
      simp only [add64Const, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨u0, hu0, _, hc4, hadd⟩ := hev
      simp only [Option.some.injEq] at hc4; subst hc4
      obtain ⟨z0, rfl, hz0⟩ := dvd_of_modDivCheck h8 hdiv8 c i hmod0 hu0
      rw [Fn2.evalVal_add64] at hadd
      simp only [Val.bits?, Option.some.injEq, Val.int.injEq] at hadd
      obtain ⟨k, hk⟩ := hz0
      have hk8 : z0 = 8 * k := hk
      have hb4 : (b : ℤ) % 8 = 4 := by
        rw [← hadd]
        have h8_64 : (8 : ℤ) ∣ 2 ^ 64 := by norm_num
        rw [Int.emod_emod_of_dvd _ h8_64, hk8]
        omega
      omega

/-- Check that every concrete read `r ∈ rs` is backed by a packed 2-element read `er ∈ ew.reads`
(`ew ∈ E.writes`) with equivalent address, matching width, and implied guards. -/
def readsBackByEventsCheck (ntid : Nat) (E : KernelSummary) (rs : List SymGlobalRead) : Bool :=
  rs.all fun r =>
    E.writes.any fun ew =>
      guardImpliesCheck ntid r.guard ew.guard &&
      ew.reads.any fun er =>
        er.span == 2 &&
        er.width == r.width &&
        guardImpliesCheck ntid r.guard er.cond &&
        symTermEquivCheck ntid r.addr er.addr

/-- Packed-2 read witness + `hfitM0` + `hread_ok` + input-cell coverage from `readsBackByEventsCheck`. -/
theorem reads_packed2_of_check {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rs : List SymGlobalRead}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hL : E.LaunchFits block L)
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hcells : MemRead.CellsDisjoint M₀)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    (hchk : readsBackByEventsCheck E.ntid E rs = true) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) a_r w_r,
      readsFootprint (gridEnvV L E.ntid c i) M₀ rs a_r w_r →
      a_r % w_r.bytes = 0 ∧
      (∃ f₀ f₁ x₀ x₁, M₀.load a_r w_r = some (.pair (.num f₀ x₀) (.num f₁ x₁))) ∧
      (∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)) ∧
    (∀ {sz s i_in layout},
      (LoweredSpec.of (spec sz) params binding L).pre s i_in M₀ →
      (spec sz).Layout = some layout →
      ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) r (a_r : Nat),
        r ∈ rs → r.guard.holdsIn (gridEnvV L E.ntid c i) M₀ →
        r.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int a_r) →
        a_r < 2 ^ 64 ∧
        ∀ x : Nat, a_r ≤ x → x < a_r + r.width.bytes →
          ∃ (j : Nat) (v : TensorLayout (State sz × In sz)), layout.inputs[j]? = some v ∧
            ∃ (e : v.shape.Index) (q : ℤ) (w_q : Width),
              v.CellAt params binding L M₀ e q w_q ∧ q ≤ (x : ℤ) ∧ (x : ℤ) < q + w_q.bytes) := by
  simp only [readsBackByEventsCheck, List.all_eq_true, List.any_eq_true] at hchk
  have hwit : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) r (a_r : Nat),
      r ∈ rs → r.guard.holdsIn (gridEnvV L E.ntid c i) M₀ →
      r.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int a_r) →
      ∃ ew ∈ E.writes, ∃ er ∈ ew.reads,
        er.span = 2 ∧ er.width = r.width ∧
        ew.guard.holdsIn (gridEnvV L E.ntid c i) M₀ ∧
        er.cond.holdsIn (gridEnvV L E.ntid c i) M₀ ∧
        er.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int a_r) := by
    intro c i r a_r hr hg ha
    obtain ⟨ew, hew, hrest⟩ := hchk r hr
    simp only [Bool.and_eq_true, List.any_eq_true] at hrest
    obtain ⟨hgew, er, her, hcond⟩ := hrest
    simp only [beq_iff_eq] at hcond
    obtain ⟨⟨⟨hsp2, hweq⟩, hger⟩, haeq⟩ := hcond
    refine ⟨ew, hew, er, her, hsp2, hweq,
      guardImplies_of_check c i hgew hg,
      guardImplies_of_check c i hger hg, ?_⟩
    rw [← symTermEquivCheck_sound c i haeq]; exact ha
  constructor
  · intro c i a_r w_r hfp
    obtain ⟨r, hr, hg, ha, rfl, _⟩ := hfp
    obtain ⟨ew, hew, er, her, hsp2, hweq, hgew, hger, haeq⟩ := hwit c i r a_r hr hg ha
    rw [← hweq]
    exact load_packed2_float_of_readLands hforms hL hreads hcells hpre hew her hsp2 hgew hger haeq
  · intro sz s i_in layout hpre_sz hlayout c i r a_r hr hg ha
    obtain ⟨ew, hew, er, her, hsp2, hweq, hgew, hger, haeq⟩ := hwit c i r a_r hr hg ha
    have hcov := bytes_covered_by_inputCells_of_readLands hL hreads hpre hpre_sz hlayout
      hew her hgew hger haeq
    rw [hweq] at hcov
    -- Also derive `a_r < 2 ^ 64` from the input cell covering `a_r` and `ViewsInMemory`!
    have hpos := r.width.bytes_pos
    obtain ⟨j, v, hv, e, q, w_q, hcell, hq1, hq2⟩ := hcov a_r (le_refl _) (by omega)
    obtain ⟨f_l, hf_l, tgt, heval, hw_q⟩ := hcell
    have hmem_sz := hpre.2.2.2.2.2 sz s i_in hpre_sz
    have hlt := ((hmem_sz.1 layout hlayout).1 v (List.mem_of_getElem? hv) f_l hf_l e q tgt w_q heval hw_q).2
    exact ⟨by omega, hcov⟩

/-- Check that every read `r ∈ rs` has its entire aligned 8-byte block `[a_r - a_r % 8, ... + 8)`
covered by `rs` (either `.w64` itself, or `.w32` paired with a sibling `.w32` at `±4`). -/
def readsAligned8CoveredCheck (ntid : Nat) (divParams8 : List (Nat × Width))
    (rs : List SymGlobalRead) : Bool :=
  rs.all fun r =>
    if r.width == .w64 then true
    else if r.width == .w32 then
      (modDivCheck 8 ntid divParams8 r.addr &&
        rs.any fun r' =>
          r'.width == .w32 &&
          guardImpliesCheck ntid r.guard r'.guard &&
          symTermEquivCheck ntid r'.addr (add64Const r.addr 4)) ||
      (rs.any fun r' =>
        r'.width == .w32 &&
        modDivCheck 8 ntid divParams8 r'.addr &&
        guardImpliesCheck ntid r.guard r'.guard &&
        symTermEquivCheck ntid r.addr (add64Const r'.addr 4))
    else false

/-- One-line automatic `GridReadsSeeInitial` discharger for any kernel with non-aliasing inputs and
outputs (`hnostate`) whose reads are backed by `ReadsLand` (`readsBackByEventsCheck`) and cover
aligned 8-byte blocks (`readsAligned8CoveredCheck`). -/
theorem gridReadsSeeInitial_of_checks {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {W_conc : List SymGlobalWrite} {rs : List SymGlobalRead}
    {divParams8 : List (Nat × Width)}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hL : E.LaunchFits block L)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    (hnostate : ∀ j k, ¬(j ∈ stateViews.inputs ∧ k ∈ stateViews.outputs))
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hdiv8 : ∀ p ∈ divParams8, ∀ (v : Val 𝕜),
      L.param.load p.1 p.2 = some v → ∃ z : ℤ, v = .int z ∧ (8 : ℤ) ∣ z)
    (hback : readsBackByEventsCheck E.ntid E rs = true)
    (hcov8 : readsAligned8CoveredCheck E.ntid divParams8 rs = true) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => W_conc)
      (fun c i => readsFootprint (gridEnvV L E.ntid c i) M₀ rs) := by
  have h8 : (8 : ℤ) ∣ 2 ^ 32 := by norm_num
  obtain ⟨hload_all, hcov_in⟩ := reads_packed2_of_check hforms hL hreads hcells hpre hback
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre.2.2.2.2.1
  obtain ⟨layout, hlayout, -, -⟩ := hforms sz₀
  dsimp only [MemSpec.of, MemSpec.HasViewForms] at hlayout
  have hmem₀ := hpre.2.2.2.2.2 sz₀ s₀ i₀ hpre₀
  apply gridReadsSeeInitial_of_aligned8_apart hcells hM0_le8
  · intro c₂ i₂ a_r w_r hfp
    obtain ⟨hal, ⟨f₀, f₁, x₀, x₁, hl⟩, _⟩ := hload_all c₂ i₂ a_r w_r hfp
    have hw_le8 : w_r.bytes ≤ 8 := by
      obtain ⟨r, hr, _, _, rfl, _⟩ := hfp
      have hcr := (List.all_eq_true.mp hcov8) r hr
      cases hrw : r.width <;> simp [hrw, Width.bytes] at hcr ⊢
    exact ⟨hw_le8, hal, _, hl⟩
  · intro c₁ i₁ sw a_w hsw hrunW c₂ i₂ a_r w_r hfp
    obtain ⟨j_w, hj_w', rfl⟩ := List.mem_iff_getElem.mp hsw
    have hj_w : j_w < E.writes.length := hmatch.len_eq ▸ hj_w'
    have hWbytes : (W_conc[j_w]'hj_w').width.bytes = E.writes[j_w].bytes :=
      bytes_of_widthOfBytes (hmatch.width_eq j_w hj_w)
    have hguardW : E.writes[j_w].guard.holdsIn (gridEnvV L E.ntid c₁ i₁) M₀ := by
      have h := hrunW.1; rw [hmatch.guard_eq j_w hj_w c₁ i₁] at h; exact h
    have haddrW : E.writes[j_w].addr.evalVal (gridEnvV L E.ntid c₁ i₁) M₀ = some (.int a_w) := by
      have h := hrunW.2.1; rw [hmatch.addr_eq j_w hj_w c₁ i₁ hguardW] at h; exact h
    have hcovW := bytes_covered_by_outputCells_of_writeLands hL hland hpre hpre₀ hlayout
      (List.getElem_mem hj_w) hguardW haddrW
    -- Show every byte in `[a_r - a_r % 8, a_r - a_r % 8 + 8)` is covered by an input cell!
    have hcovR8 : ∀ x : Nat, a_r - a_r % 8 ≤ x → x < a_r - a_r % 8 + 8 →
        ∃ (j : Nat) (v : TensorLayout (State sz₀ × In sz₀)), layout.inputs[j]? = some v ∧
          ∃ (e : v.shape.Index) (q : ℤ) (w_q : Width),
            v.CellAt params binding L M₀ e q w_q ∧ q ≤ (x : ℤ) ∧ (x : ℤ) < q + w_q.bytes := by
      obtain ⟨r, hr, hg_r, ha_r, rfl, hal_fp⟩ := hfp
      obtain ⟨hal_r, _, _⟩ := hload_all c₂ i₂ a_r r.width ⟨r, hr, hg_r, ha_r, rfl, hal_fp⟩
      obtain ⟨har_lt, hcov_r⟩ := hcov_in hpre₀ hlayout c₂ i₂ r a_r hr hg_r ha_r
      simp only [readsAligned8CoveredCheck, List.all_eq_true] at hcov8
      have hcr := hcov8 r hr
      cases hrw : r.width with
      | w64 =>
        rw [hrw, Width.bytes] at hal_r hcov_r
        have hsub : a_r - a_r % 8 = a_r := by omega
        intro x hx1 hx2
        rw [hsub] at hx1 hx2
        exact hcov_r x hx1 hx2
      | w32 =>
        simp only [hrw, beq_iff_eq, reduceCtorEq, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          List.any_eq_true] at hcr
        rcases hcr with ⟨hmod_r, r', hr', hrest⟩ | ⟨r', hr', hrest⟩
        · obtain ⟨⟨hr'w, hgi⟩, ha'eq⟩ := hrest
          obtain ⟨z_r, hz_eq, hz_dvd⟩ := dvd_of_modDivCheck h8 hdiv8 c₂ i₂ hmod_r ha_r
          simp only [Val.int.injEq] at hz_eq; subst hz_eq
          have hmod8 : a_r % 8 = 0 := Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hz_dvd)
          have ha'_val : r'.addr.evalVal (gridEnvV L E.ntid c₂ i₂) M₀ = some (.int ((a_r + 4 : Nat) : ℤ)) := by
            rw [symTermEquivCheck_sound c₂ i₂ ha'eq]
            simp only [add64Const, SymTerm.evalVal, Option.bind_eq_bind, ha_r, Option.bind_some,
              Fn2.evalVal_add64, Val.bits?]
            have hlt4 : (a_r : ℤ) + 4 < 2 ^ 64 := by omega
            have hmod_eq : ((a_r : ℤ) + 4) % 2 ^ 64 = ((a_r + 4 : Nat) : ℤ) := by
              rw [Int.emod_eq_of_lt (by omega) hlt4]; push_cast; rfl
            rw [hmod_eq]
          have hg_r' := guardImplies_of_check c₂ i₂ hgi hg_r
          obtain ⟨_, hcov_r'⟩ := hcov_in hpre₀ hlayout c₂ i₂ r' (a_r + 4) hr' hg_r' ha'_val
          rw [hrw, Width.bytes] at hcov_r
          rw [hr'w, Width.bytes] at hcov_r'
          intro x hx1 hx2
          by_cases hx : x < a_r + 4
          · exact hcov_r x (by omega) hx
          · exact hcov_r' x (by omega) (by omega)
        · obtain ⟨⟨⟨hr'w, hmod_r'⟩, hgi⟩, haeq⟩ := hrest
          have hev := ha_r
          rw [symTermEquivCheck_sound c₂ i₂ haeq] at hev
          simp only [add64Const, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨u', hu', _, hc4, hadd⟩ := hev
          simp only [Option.some.injEq] at hc4; subst hc4
          obtain ⟨z', rfl, hz'⟩ := dvd_of_modDivCheck h8 hdiv8 c₂ i₂ hmod_r' hu'
          rw [Fn2.evalVal_add64] at hadd
          simp only [Val.bits?, Option.some.injEq, Val.int.injEq] at hadd
          have hg_r' := guardImplies_of_check c₂ i₂ hgi hg_r
          -- `r'` is ALSO backed by `ReadsLand` → `0 ≤ z' < 2 ^ 64`!
          have hz'_nonneg : 0 ≤ z' := by
            -- Obtain `er'` from `readsBackByEventsCheck` for `r'` to show `0 ≤ z'` from `InMemory`!
            simp only [readsBackByEventsCheck, List.all_eq_true, List.any_eq_true] at hback
            obtain ⟨ew', hew', hbr⟩ := hback r' hr'
            simp only [Bool.and_eq_true, List.any_eq_true] at hbr
            obtain ⟨hgew', er', her', hbc⟩ := hbr
            simp only [beq_iff_eq] at hbc
            obtain ⟨⟨⟨hsp2', _⟩, hger'⟩, haeq'⟩ := hbc
            have haddr_er' : er'.addr.evalIntS (Summary.threadEnv L (L.nctaid.pos c₂.val) i₂.val) M₀ = some z' := by
              rw [evalInt_eq_some_iff]
              change er'.addr.evalVal (gridEnvV L E.ntid c₂ i₂) M₀ = some (.int z')
              rw [← symTermEquivCheck_sound c₂ i₂ haeq']; exact hu'
            dsimp only [MemSpec.of, KernelSummary.ReadsLand, KernelSummary.WriteReadsLand] at hreads
            obtain ⟨view', hv', f', hf'', _, _, start', hstart', _, hrunr⟩ :=
              hreads L M₀ sz₀ s₀ i₀ hL hpre.2.2.1 hpre₀ ew' hew' er' her'
                (L.nctaid.pos c₂.val) i₂.val (inGrid_of_fin c₂ i₂)
                (guardImplies_of_check c₂ i₂ hgew' hg_r')
                (guardImplies_of_check c₂ i₂ hger' hg_r') layout hlayout
            dsimp only [SymTerm.evalIntS] at haddr_er'
            rw [haddr_er', Option.some.injEq] at hstart'; subst hstart'
            obtain ⟨hshape₀, hat₀⟩ := hrunr 0 (by omega)
            obtain ⟨e₀, he₀⟩ := hshape₀.exists_toInts
            obtain ⟨q₀, t₀, w₀, heval₀, hw₀, hbytes₀, hsq₀, hal₀⟩ := hat₀ e₀ he₀
            obtain ⟨hq0, hqlt0⟩ := ((hmem₀.1 layout hlayout).1 view' (List.mem_of_getElem? hv') f' hf'')
              e₀ q₀ t₀ w₀ heval₀ hw₀
            have hs := (Summary.run_places_of_width (by omega)
              (by omega : 0 < er'.span) hbytes₀ ⟨hq0, hqlt0⟩ ⟨hq0, hqlt0⟩ hsq₀ hsq₀
              (by rcases hal₀ with h | ⟨h, -⟩; exacts [.inl h, .inr h])).1
            omega
          have hu'_nat : r'.addr.evalVal (gridEnvV L E.ntid c₂ i₂) M₀ = some (.int z'.toNat) := by
            rw [Int.toNat_of_nonneg hz'_nonneg]; exact hu'
          obtain ⟨hz'_lt, hcov_r'⟩ := hcov_in hpre₀ hlayout c₂ i₂ r' z'.toNat hr' hg_r' hu'_nat
          have hmod8' : z'.toNat % 8 = 0 := Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp (by rwa [Int.toNat_of_nonneg hz'_nonneg]))
          have ha_eq : a_r = z'.toNat + 4 := by
            have hlt4 : z' + 4 < 2 ^ 64 := by omega
            rw [Int.emod_eq_of_lt (by omega) hlt4] at hadd
            omega
          rw [hrw, Width.bytes] at hcov_r
          rw [hr'w, Width.bytes] at hcov_r'
          intro x hx1 hx2
          by_cases hx : x < z'.toNat + 4
          · exact hcov_r' x (by omega) hx
          · exact hcov_r x (by omega) (by omega)
      | w8 | w16 | w128 => simp [hrw] at hcr
    exact disjoint_of_input_output_cover hlayout hmem₀.2.1 hmem₀.2.2.2.2.2.2 hnostate
      (W_conc[j_w]'hj_w').width.bytes_pos (by omega)
      (fun y hy1 hy2 => hcovW y hy1 (by omega))
      hcovR8

end PtxSem.Symbolic.Reconstruct.TermEquiv
