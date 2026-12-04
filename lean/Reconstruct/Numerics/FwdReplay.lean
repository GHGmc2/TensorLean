import Reconstruct.Numerics.FwdShift

/-!
# Online-Softmax, Max-Tree Dominance, Potential-Function Folds & Epilogue Rules (`Reconstruct.Numerics.FwdReplay`)

Pure, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT, zero `sorryAx`,
zero `opaque`, zero custom axioms) verification rules over `ℝ` for online-softmax FlashAttention
kernels (`flash_fwd_kernel`, `flash_fwd_splitkv_kernel`, and `flash_bwd` / FA-3 shared primitives):

5. Hardware-only bounds (`HwBoundHolds`, `HwDotBoundHolds`), zero-drift hardware max trees
   (`MaxTreeHolds`, `MaxHwOk`, `MaxDomHolds`), O(1) `row_max` fold induction, and shift-site lift.
6. Global `ex2.approx` error lemma (`ex2_approx_hw_le`, single-formula across `xEx ≤ 1`),
   score-shift `ex2` rules (`rule_shift_ex2_bounded`, `rule_shift_selpNegInfShift`,
   `rule_shift_sub_maxDom`, `rule_shift_fma_maxDom`), and rescale factor `RescaleHolds` +
   `rule_shift_ex2Rescale`.
7. Telescoping exponential potential function `Φ(k, m_k) = exp(k · η_step + η_m · (m_k + 2^kPow))`
   with O(1) `row_sum` fold (`rule_shift_rowSumFold`) and O(1) weighted-MMA `acc_o` fold
   (`rule_shift_avgMmaFold`).
8. Epilogue rules: `ZeroOrAtLeastShift`-guarded selection (`rule_shift_selpZeroOrAtLeast`),
   `softmax_lse` log-FMA (`rule_shift_zeroLogFma`, `rule_shift_zeroLogMul`),
   weighted-average `O` normalization (`rule_shift_avgNormalize`), and float range cut
   (`rule_shift_assumedFloatRange`). -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound

/-! ## 5. Hardware-Only Bounds, Max Trees, Dominance & `row_max` Folds -/

/-- Exact syntactic length of an `idxCons`-encoded index list (`const 0` terminates). -/
def idxTermLen : SymTerm → Option Nat
  | .const 0 => some 0
  | .app2 .idxCons _ rest => (idxTermLen rest).map (· + 1)
  | _ => none

theorem indexInts_length_of_idxTermLen {env : Var → Option (Val ℝ)} :
    ∀ {t : SymTerm} {n : Nat} {isv : List ℤ},
      idxTermLen t = some n → t.indexInts env = some isv → isv.length = n := by
  intro t
  induction t with
  | const z =>
    intro n isv hl hi
    cases z with
    | ofNat m =>
      cases m with
      | zero =>
        change idxTermLen (.const 0) = some n at hl
        change (SymTerm.const 0).indexInts env = some isv at hi
        simp only [idxTermLen, Option.some.injEq] at hl
        simp only [SymTerm.indexInts, Option.some.injEq] at hi
        subst hl; subst hi; rfl
      | succ m =>
        change none = some n at hl
        cases hl
    | negSucc m =>
      change none = some n at hl
      cases hl
  | app2 f a b _ ihb =>
    intro n isv hl hi
    cases f with
    | idxCons =>
      simp only [idxTermLen, Option.map_eq_some_iff] at hl
      obtain ⟨m, hm, rfl⟩ := hl
      simp only [SymTerm.indexInts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hi
      obtain ⟨z, _, rest, hrest, heq⟩ := hi
      simp only [Option.some.injEq] at heq; subst heq
      simp only [List.length_cons, ihb hm hrest]
    | _ => simp [idxTermLen] at hl
  | _ => intro _ _ hl _; simp [idxTermLen] at hl

/-- Decidable check for hardware magnitude bound through `hwFit F ftz`:
`B' = (1 + u) * B + eta ≤ maxFinite F` and `B' ≤ BOut`. -/
def checkHwFitBound (F : FloatFormat) (ftz : Bool) (B BOut : Dy) : Bool :=
  let u := Dy.nearestUnit F
  let eta := Dy.flushEta F ftz
  let b1 := (B.mul (Dy.one.add u)).add eta
  B.nonneg && b1.le (Dy.maxFinite F) && b1.le BOut

/-- Intermediate dyadic bound for `checkHwMmaAcc`. -/
def hwMmaAccBound (ty : FTy) (n : Nat) (Bc BA BB : Dy) : Dy :=
  let m : Dy := Dy.pow2 ty.fmt.emin
  let pad : Dy := (Dy.pow2 FloatFormat.fp32.emin).max ((m.mul (BA.add BB)).add (m.mul m))
  let u : Dy := Dy.pow2 (-23)
  let step : Dy := ((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add u)
  let su : Dy := step.add u
  let raw : Dy := Bc.add ((Dy.ofInt n).mul (BA.mul BB))
  (raw.mul (Dy.one.add su)).add ((step.mul pad).add (Dy.pow2 (-148)))

/-- Decidable check for hardware magnitude bound of `mmaAcc` (`FDA(25)`). -/
def checkHwMmaAcc (ty : FTy) (n : Nat) (Bc BA BB BOut : Dy) : Bool :=
  let b := hwMmaAccBound ty n Bc BA BB
  (ty == .bf16 || ty == .f16) &&
  Bc.nonneg && BA.nonneg && BB.nonneg &&
  b.le (Dy.maxFinite .fp32) && b.le BOut

section MaxTrees

/-- Hardware-only magnitude bound: whenever `t.hwVal` yields `vH`, it decodes as finite `|xH| ≤ B`. -/
def HwBoundHolds (B : Dy) (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ))
    (M0 : Mem ℝ) (F : FloatFormat) (t : SymTerm) : Prop :=
  (0 : ℝ) ≤ B.toField ∧
  ∀ vH : Val ℝ, t.hwVal unspecified envHw M0 = some vH →
    ∃ xH : ℝ, FP.ofVal F vH = some (xH : ExtReal ℝ) ∧ |xH| ≤ B.toField

/-- Hardware-only uniform TensorCore dot-product factor bound (`d.hwProducts = some (ty', psHw)`). -/
def HwDotBoundHolds (ty : FTy) (n : Nat) (BA BB : Dy)
    (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ)) (M0 : Mem ℝ) (d : SymTerm) : Prop :=
  (ty = .f16 ∨ ty = .bf16) ∧ (0 : ℝ) ≤ BA.toField ∧ (0 : ℝ) ≤ BB.toField ∧
  (∀ (ty' : FTy) (psHw : List (ℝ × ℝ)), d.hwProducts unspecified envHw M0 = some (ty', psHw) →
    ty' = ty ∧ psHw.length = n ∧ ∀ p ∈ psHw, |p.1| ≤ BA.toField ∧ |p.2| ≤ BB.toField) ∧
  d.hwProductsFp8 unspecified envHw M0 = none

theorem rule_hw_weaken {B1 B2 : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {F : FloatFormat} {t : SymTerm}
    (hle : B1.le B2 = true) (h : HwBoundHolds B1 unspecified envHw M0 F t) :
    HwBoundHolds B2 unspecified envHw M0 F t := by
  have hle' : (B1.toField : ℝ) ≤ B2.toField := Dy.le_sound hle
  refine ⟨h.1.trans hle', fun vH hv => ?_⟩
  obtain ⟨xH, hof, hleX⟩ := h.2 vH hv
  exact ⟨xH, hof, hleX.trans hle'⟩

theorem rule_hw_const {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {F : FloatFormat} {z : ℤ} {d : Dy}
    (hdec : decodeDy F z = some d) (hB : d.abs.le B = true) :
    HwBoundHolds B unspecified envHw M0 F (.const z) := by
  have hle : |(d.toField : ℝ)| ≤ B.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hB
    rwa [Dy.toField_abs] at this
  refine ⟨(abs_nonneg _).trans hle, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.some.injEq] at hv; subst hv
  exact ⟨d.toField, decodeDy_sound hdec, hle⟩

theorem rule_hw_bf16ReadTree {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {lo hi B : Dy} {t : SymTerm}
    (hreads : S.ReadsWithinList reads envHw M0)
    (hchk : checkBf16ReadTree S reads lo hi t = true)
    (hnoR : t.noRounding = true) (hnoE : noExactCallVars t = true)
    (hB : (lo.abs.max hi.abs).le B = true) :
    HwBoundHolds B unspecified envHw M0 .bf16 t := by
  have hB' : max |(lo.toField : ℝ)| |(hi.toField : ℝ)| ≤ B.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hB
    rwa [Dy.toField_max, Dy.toField_abs, Dy.toField_abs] at this
  have hsh := rule_shift_bf16ReadTree (sites := []) (unspecified := unspecified) hreads
    (EnvShiftAgree.refl envHw) hchk
  refine ⟨(le_max_of_le_left (abs_nonneg _)).trans hB', fun vH hv => ?_⟩
  have hev : t.evalVal envHw M0 = some vH := by rwa [← hwVal_eq_evalVal unspecified envHw M0 t hnoR]
  have hsv : shiftVal [] unspecified envHw envHw M0 t = some vH := by
    rw [shiftVal_of_noRounding (EnvShiftAgree.refl envHw) hnoR hnoE]; exact hev
  obtain ⟨ex, hw, vH', hhw', hofE, hofH, hlo, hhi, herr⟩ := hsh.2.2 vH hsv
  rw [hv, Option.some.injEq] at hhw'; subst hhw'
  simp only [Dy.toField_zero, zero_mul, add_zero] at herr
  have hEq : hw = ex := by
    have := abs_nonpos_iff.mp herr
    linarith
  subst hEq
  have habs : |hw| ≤ max |(lo.toField : ℝ)| |(hi.toField : ℝ)| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (lo.toField : ℝ)
      have := le_max_left |(lo.toField : ℝ)| |(hi.toField : ℝ)|
      linarith
    · have := le_abs_self (hi.toField : ℝ)
      have := le_max_right |(lo.toField : ℝ)| |(hi.toField : ℝ)|
      linarith
  exact ⟨hw, hofH, habs.trans hB'⟩

/-- DAG leaf rule: `.const 0` hardware bound for `.bf16`. -/
theorem rule_hw_bf16Zero {B : Dy} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} (hB : B.nonneg = true) :
    HwBoundHolds B unspecified envHw M0 .bf16 (.const 0) := by
  refine ⟨Dy.nonneg_sound hB, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.some.injEq] at hv; subst hv
  have hdec0 : FP.ofVal (𝕜 := ℝ) .bf16 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
    have h := decodeDy_sound (𝕜 := ℝ) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
    simpa [Dy.toField] using h
  exact ⟨0, hdec0, by simpa using Dy.nonneg_sound (𝕜 := ℝ) hB⟩

/-- DAG leaf rule: single `.bf16` read element hardware bound (`|x| ≤ B`). -/
theorem rule_hw_bf16ReadLeaf {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {lo hi B : Dy} {r : ReadSummary} {ρ : Numerics.InputRange} {t : SymTerm}
    (hreads : S.ReadsWithinList reads envHw M0)
    (hr : r ∈ reads) (hmem : t ∈ readElements r)
    (hρ : S.inputRange .bf16 r.view = some ρ)
    (hse : ShiftExact t)
    (hrng : (!ρ.negInf && lo.leRat ρ.lo && Dy.ratLe ρ.hi hi) = true)
    (hB : (lo.abs.max hi.abs).le B = true) :
    HwBoundHolds B unspecified envHw M0 .bf16 t := by
  have hB' : max |(lo.toField : ℝ)| |(hi.toField : ℝ)| ≤ B.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hB
    rwa [Dy.toField_max, Dy.toField_abs, Dy.toField_abs] at this
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrng
  refine ⟨(le_max_of_le_left (abs_nonneg _)).trans hB', fun vH hv => ?_⟩
  rw [hwVal_eq_evalVal _ _ _ _ hse.1] at hv
  rcases hreads.1 r hr t hmem .bf16 ρ hρ vH hv with ⟨hinf, _⟩ | ⟨x, hof, hx1, hx2⟩
  · simp [hrng.1.1] at hinf
  · have hlo : (lo.toField : ℝ) ≤ x := (Dy.leRat_sound hrng.1.2).trans hx1
    have hhi : x ≤ hi.toField := hx2.trans (Dy.ratLe_sound hrng.2)
    have habs : |x| ≤ max |(lo.toField : ℝ)| |(hi.toField : ℝ)| := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le (lo.toField : ℝ), le_max_left |(lo.toField : ℝ)| |(hi.toField : ℝ)|]
      · linarith [le_abs_self (hi.toField : ℝ), le_max_right |(lo.toField : ℝ)| |(hi.toField : ℝ)|]
    exact ⟨x, hof, habs.trans hB'⟩

theorem rule_hw_selp {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {F : FloatFormat} {c a b : SymTerm}
    (ha : HwBoundHolds B unspecified envHw M0 F a)
    (hb : HwBoundHolds B unspecified envHw M0 F b) :
    HwBoundHolds B unspecified envHw M0 F (.app3 .selp c a b) := by
  refine ⟨ha.1, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hcv : c.hwVal unspecified envHw M0 with
  | none => simp [hcv] at hv
  | some cv =>
    simp only [hcv, Option.bind_some] at hv
    split_ifs at hv with h1
    · exact ha.2 vH hv
    · exact hb.2 vH hv

theorem rule_hw_assumed {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {F : FloatFormat} {s : Nat} {a : SymTerm}
    (ha : HwBoundHolds B unspecified envHw M0 F a) :
    HwBoundHolds B unspecified envHw M0 F (.app1 (.assumed s) a) := by
  refine ⟨ha.1, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hv
  | some va =>
    simp only [hva, Option.bind_some, Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal,
      Option.some.injEq] at hv
    subst hv
    exact ha.2 va hva

theorem hwVal_of_isOpaqueTerm {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {t : SymTerm} (hop : isOpaqueTerm t = true) :
    t.hwVal unspecified envHw M0 = none := by
  cases t with
  | unknown => rfl
  | app1 f a =>
    cases f with
    | initShared wd =>
      simp only [SymTerm.hwVal, Option.bind_eq_bind]
      cases a.hwVal unspecified envHw M0 with
      | none => rfl
      | some v => cases v <;> simp [Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.hwBeyond, Fn1.evalVal, Fn1.isData, Fn1.eval, Fn1.instr]
    | _ => simp [isOpaqueTerm] at hop
  | _ => simp [isOpaqueTerm] at hop

theorem rule_hw_opaque {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {F : FloatFormat} {t : SymTerm}
    (hop : isOpaqueTerm t = true) (hB0 : B.nonneg = true) :
    HwBoundHolds B unspecified envHw M0 F t :=
  ⟨Dy.nonneg_sound hB0, fun _ hv => by rw [hwVal_of_isOpaqueTerm hop] at hv; cases hv⟩

/-- Hardware-only magnitude bound on both lanes of a packed 32-bit value (`f16x2` / `bf16x2`). -/
def HwLaneBoundHolds (B : Dy) (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ))
    (M0 : Mem ℝ) (ty : FTy) (t : SymTerm) : Prop :=
  (0 : ℝ) ≤ B.toField ∧
  ∀ vH : Val ℝ, t.hwVal unspecified envHw M0 = some vH →
    ∀ hi : Bool, ∃ xH : ℝ, FP.elem ty hi vH = some (xH : ExtReal ℝ) ∧ |xH| ≤ B.toField

theorem rule_hw_lane_opaque {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} {t : SymTerm}
    (hop : isOpaqueTerm t = true) (hB0 : B.nonneg = true) :
    HwLaneBoundHolds B unspecified envHw M0 ty t :=
  ⟨Dy.nonneg_sound hB0, fun _ hv => by rw [hwVal_of_isOpaqueTerm hop] at hv; cases hv⟩

theorem rule_hw_lane_pack32 {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) {a b : SymTerm}
    (ha : HwBoundHolds B unspecified envHw M0 ty.fmt a)
    (hb : HwBoundHolds B unspecified envHw M0 ty.fmt b) :
    HwLaneBoundHolds B unspecified envHw M0 ty (.app2 (.pack .b32) a b) := by
  refine ⟨ha.1, fun vH hv hi => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hv
  | some va =>
    cases hvb : b.hwVal unspecified envHw M0 with
    | none => simp [hva, hvb] at hv
    | some vb =>
      simp only [hva, hvb, Option.bind_some] at hv
      rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b32) rfl] at hv
      obtain ⟨wH, hwH, hElem⟩ := evalVal_pack_elem envHw M0 ty hty va vb
      rw [hwH, Option.some.injEq] at hv; subst hv
      cases hi with
      | false =>
        obtain ⟨x, hof, hle⟩ := ha.2 va hva
        exact ⟨x, (hElem false).trans hof, hle⟩
      | true =>
        obtain ⟨x, hof, hle⟩ := hb.2 vb hvb
        exact ⟨x, (hElem true).trans hof, hle⟩

theorem rule_hw_lane_selp {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} {c a b : SymTerm}
    (ha : HwLaneBoundHolds B unspecified envHw M0 ty a)
    (hb : HwLaneBoundHolds B unspecified envHw M0 ty b) :
    HwLaneBoundHolds B unspecified envHw M0 ty (.app3 .selp c a b) := by
  refine ⟨ha.1, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hc : c.hwVal unspecified envHw M0 with
  | none => simp [hc] at hv
  | some cv =>
    simp only [hc, Option.bind_some] at hv
    split_ifs at hv with h1
    · exact ha.2 vH hv
    · exact hb.2 vH hv

theorem rule_hw_half_of_lane {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) (hi : Bool) {u : SymTerm}
    (hu : HwLaneBoundHolds B unspecified envHw M0 ty u) :
    HwBoundHolds B unspecified envHw M0 ty.fmt (.app1 (if hi then .hi .b32 else .lo .b32) u) := by
  have hp : ty.packed = true := by rcases hty with rfl | rfl <;> rfl
  have hpart : ty.part = .w16 := by rcases hty with rfl | rfl <;> rfl
  refine ⟨hu.1, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hvu : u.hwVal unspecified envHw M0 with
  | none => simp [hvu] at hv
  | some vu =>
    simp only [hvu, Option.bind_some] at hv
    have hR : (if hi then Fn1.hi .b32 else Fn1.lo .b32).rounds = false := by cases hi <;> rfl
    rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hR] at hv
    obtain ⟨xH, hElem, hle⟩ := hu.2 vu hvu hi
    have hofEq : FP.ofVal (𝕜 := ℝ) ty.fmt vH = FP.elem ty hi vu := by
      cases vu with
      | int z =>
        cases hi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv
          rw [Fn1.evalVal_lo_b32_int, Option.some.injEq] at hv; subst hv
          simp [FP.elem, hp, hpart, Val.half, Width.bits]
        | true =>
          simp only [↓reduceIte] at hv
          rw [Fn1.evalVal_hi_b32_int, Option.some.injEq] at hv; subst hv
          simp [FP.elem, hp, hpart, Val.half, Width.bits]
      | pair p q =>
        cases hi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv
          rw [Fn1.evalVal_lo_b32_pair, Option.some.injEq] at hv; subst hv
          simp [FP.elem, hp, hpart, Val.half]
        | true =>
          simp only [↓reduceIte] at hv
          rw [Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hv; subst hv
          simp [FP.elem, hp, hpart, Val.half]
      | num _ _ => simp [FP.elem, hp, hpart, Val.half] at hElem
    exact ⟨xH, hofEq.trans hElem, hle⟩

theorem rule_hw_cvtFloat {B BOut : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {m : FMods} {dst src : FTy} {a : SymTerm}
    (hscalar : dst.packed = false) (hsrcScalar : src.packed = false)
    (hm : m = {} ∨ m = { rnd := some .rn })
    (hchk : checkHwFitBound dst.fmt false B BOut = true)
    (ha : HwBoundHolds B unspecified envHw M0 src.fmt a) :
    HwBoundHolds BOut unspecified envHw M0 dst.fmt
      (.app1 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) a) := by
  simp only [checkHwFitBound, Bool.and_eq_true] at hchk
  have hB0 : (0 : ℝ) ≤ B.toField := Dy.nonneg_sound hchk.1.1
  have hMax : (B.toField : ℝ) * (1 + (Dy.nearestUnit dst.fmt).toField) + (Dy.flushEta dst.fmt false).toField ≤
      dst.fmt.maxFinite := by
    have := Dy.le_sound (𝕜 := ℝ) hchk.1.2
    simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.maxFinite_toField] using this
  have hLeOut : (B.toField : ℝ) * (1 + (Dy.nearestUnit dst.fmt).toField) + (Dy.flushEta dst.fmt false).toField ≤
      BOut.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hchk.2
    simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_one] using this
  have hU0 : (0 : ℝ) ≤ (Dy.nearestUnit dst.fmt).toField := by
    rw [Dy.nearestUnit_toField]; positivity
  have hEta0 : (0 : ℝ) ≤ (Dy.flushEta dst.fmt false).toField := by
    rw [Dy.flushEta_toField]; simp; positivity
  refine ⟨by nlinarith, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hv
  | some va =>
    simp only [hva, Option.bind_some] at hv
    obtain ⟨xH, hof, hxB⟩ := ha.2 va hva
    have hxMax : |xH| ≤ dst.fmt.maxFinite := by nlinarith
    obtain ⟨rH, hrH⟩ := hwFit_some_of_abs_le dst false hxMax
    have hrErr := abs_hwFit_sub_le dst { ftz := false } hrH hxMax
    have hUeq : (roundUnit dst.fmt none : ℝ) = (Dy.nearestUnit dst.fmt).toField := by
      rw [Dy.nearestUnit_toField]; rfl
    have hEtaLe : (fitEta dst.fmt { ftz := false } : ℝ) ≤ (Dy.flushEta dst.fmt false).toField := by
      rw [Dy.flushEta_toField]
      simp only [fitEta, roundEta, Bool.false_eq_true, ↓reduceIte, add_zero]
      have : (2 : ℝ) ^ (dst.fmt.emin - (dst.fmt.p : ℤ)) ≤ (2 : ℝ) ^ (dst.fmt.emin - (dst.fmt.p : ℤ) + 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    have hHw : Fn1.hwEvalWithInf unspecified M0 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) va =
        some (.num dst.fmt rH) := by
      apply fn1_hwEvalWithInf_of_some
      simp only [Fn1.hwEval]
      have hRn : hwCvtToFloat none m dst (.flt src) dst.width src.width va =
          hwCvtToFloat none {} dst (.flt src) dst.width src.width va := by
        rcases hm with rfl | rfl
        · rfl
        · exact hwCvtToFloat_rn none dst (.flt src) dst.width src.width va
      rw [hRn, hwCvtToFloat_scalar dst src hscalar va]
      have hrH' : hwFit dst {} (xH : ExtReal ℝ) = some (rH : ExtReal ℝ) := hrH
      simp [FP.scalar, hsrcScalar, hof, hrH']
    rw [hHw, Option.some.injEq] at hv; subst hv
    have hrAbs : |rH| ≤ BOut.toField := by
      have := abs_sub_abs_le_abs_sub rH xH
      rw [hUeq] at hrErr
      have hmul : (Dy.nearestUnit dst.fmt).toField * |xH| ≤ (Dy.nearestUnit dst.fmt).toField * B.toField :=
        mul_le_mul_of_nonneg_left hxB hU0
      linarith
    exact ⟨rH, by simp [FP.ofVal], hrAbs⟩

theorem rule_hw_wgCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {F : FloatFormat} {B : Dy} {tArg kArg nArg : SymTerm}
    (hB0 : (0 : ℝ) ≤ B.toField)
    (hbody : ∀ t k n : ℤ, HwBoundHolds B unspecified (envAtElem env0 d.depth t k n) M0 F d.body) :
    HwBoundHolds B unspecified envHw M0 F (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  refine ⟨hB0, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => simp [ht, hk] at hv
    | some vk =>
      cases hn : nArg.hwVal unspecified envHw M0 with
      | none => simp [ht, hk, hn] at hv
      | some vn =>
        simp only [ht, hk, hn, Option.bind_some] at hv
        cases vt <;> cases vk <;> cases vn <;> try (simp at hv)
        rename_i tv kv nv
        rw [hag (.wgElemHwAt d.group d.site d.part tv kv nv) rfl, (hruns.2.2.2.1 d hd tv kv nv).2] at hv
        exact (hbody tv kv nv).2 vH hv

theorem rule_hw_readCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {F : FloatFormat} {B : Dy} {tArg kArg : SymTerm}
    (hB0 : (0 : ℝ) ≤ B.toField)
    (hbody : ∀ t k : ℤ, HwBoundHolds B unspecified (envAt env0 d.depth t k) M0 F d.body) :
    HwBoundHolds B unspecified envHw M0 F (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  refine ⟨hB0, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => simp [ht, hk] at hv
    | some vk =>
      simp only [ht, hk, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval] at hv
      cases vt <;> cases vk <;> try (simp [Fn2.hwBeyond] at hv; done)
      rename_i tv kv
      simp only [Fn2.hwBeyond] at hv
      have hEnv : envHw (.readHwAt d.group d.site d.part tv kv) = some vH := by
        cases h : envHw (.readHwAt d.group d.site d.part tv kv) <;> simp [h] at hv; exact congrArg some hv
      rw [hag (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2] at hEnv
      exact (hbody tv kv).2 vH hEnv

theorem rule_hw_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {F : FloatFormat} {B : Dy} {tArg kArg iArg : SymTerm}
    (hB0 : (0 : ℝ) ≤ B.toField)
    (hiLen : idxTermLen iArg = some d.indices.length)
    (hbody : ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      HwBoundHolds B unspecified (envAtIndices env0 d.depth t k d.indices is) M0 F d.body) :
    HwBoundHolds B unspecified envHw M0 F (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  refine ⟨hB0, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => simp [ht, hk] at hv
    | some vk =>
      cases hi : iArg.indexInts envHw with
      | none => simp [ht, hk, hi] at hv
      | some isv =>
        simp only [ht, hk, hi, Option.bind_some] at hv
        cases vt <;> cases vk <;> try (simp at hv)
        rename_i tv kv
        have hlen : isv.length = d.indices.length := indexInts_length_of_idxTermLen hiLen hi
        rw [hag (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2] at hv
        exact (hbody tv kv isv hlen).2 vH hv

private theorem mapM_range_some_iff {α : Type*} {f : Nat → Option α} {n : Nat} {xs : List α}
    (h : (List.range n).mapM f = some xs) :
    xs.length = n ∧ ∀ j (hj : j < xs.length), f j = some xs[j] := by
  have hgen : ∀ (k : Nat) (ys : List α), (List.range k).mapM f = some ys →
      ys.length = k ∧ ∀ j (hj : j < ys.length), f j = some ys[j] := by
    intro k
    induction k with
    | zero =>
      intro ys hy
      simp only [List.range_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at hy
      subst hy; exact ⟨rfl, fun j hj => by simp at hj⟩
    | succ k ih =>
      intro ys hy
      rw [List.range_succ, List.mapM_append] at hy
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        List.mapM_cons, List.mapM_nil, Option.bind_some] at hy
      obtain ⟨pfx, hpfx, y, hyk, hcons⟩ := hy
      simp only [Option.some.injEq] at hcons; subst hcons
      obtain ⟨a, hak, hyEq⟩ := hyk
      simp only [Option.some.injEq] at hyEq; subst hyEq
      obtain ⟨hlen, hitem⟩ := ih pfx hpfx
      refine ⟨by simp [hlen], fun j hj => ?_⟩
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hjk : j < pfx.length
      · rw [List.getElem_append_left hjk]
        exact hitem j hjk
      · have hje : j = pfx.length := by omega
        subst hje
        rw [List.getElem_append_right le_rfl]
        simp [hlen, hak]
  exact hgen n xs h

theorem rule_hw_familyDot_uniform {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {ty : FTy} {ps : List (SymTerm × SymTerm)}
    (hty : ty = .f16 ∨ ty = .bf16) (hdp : dotPairs d.body = some (ty, ps))
    {BA BB : Dy} (hBA0 : (0 : ℝ) ≤ BA.toField) (hBB0 : (0 : ℝ) ≤ BB.toField)
    {tArg kArg iArg : SymTerm} (hiLen : idxTermLen iArg = some d.indices.length)
    (hpairs : ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      ∀ p ∈ ps,
        HwBoundHolds BA unspecified (envAtIndices env0 d.depth t k d.indices is) M0 .fp32 p.1 ∧
        HwBoundHolds BB unspecified (envAtIndices env0 d.depth t k d.indices is) M0 .fp32 p.2) :
    HwDotBoundHolds ty ps.length BA BB unspecified envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  obtain ⟨⟨code, hcode, htyAt⟩, hlenAt, hfacAt⟩ := (hruns.2.2.2.2.2.2.1 d hd).1 ty ps hdp
  have hFp8None : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwProductsFp8 unspecified envHw M0 = none := by
    simp only [SymTerm.hwProductsFp8, Option.bind_eq_bind]
    cases tArg.hwVal unspecified envHw M0 with
    | none => rfl
    | some vt =>
      cases vt <;> try rfl
      cases kArg.hwVal unspecified envHw M0 with
      | none => rfl
      | some vk =>
        cases vk <;> try rfl
        cases iArg.indexInts envHw with
        | none => rfl
        | some isv =>
          simp only [Option.bind_some]
          rw [hag (.familyDotTyAt d.group d.site d.part) rfl, htyAt]
          rcases hty with rfl | rfl <;> (simp only [dotTyCode, Option.some.injEq] at hcode; subst hcode; simp)
  refine ⟨hty, hBA0, hBB0, fun ty' psHw hprods => ?_, hFp8None⟩
  simp only [SymTerm.hwProducts, Option.bind_eq_bind] at hprods
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hprods
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => cases vt <;> simp [ht, hk] at hprods
    | some vk =>
      cases hi : iArg.indexInts envHw with
      | none => cases vt <;> cases vk <;> simp [ht, hk, hi] at hprods
      | some isv =>
        simp only [ht, hk, hi, Option.bind_some] at hprods
        cases vt <;> cases vk <;> try (simp at hprods)
        rename_i tv kv
        have hlen : isv.length = d.indices.length := indexInts_length_of_idxTermLen hiLen hi
        rw [hag (.familyDotTyAt d.group d.site d.part) rfl, htyAt,
            hag (.familyDotLenAt d.group d.site d.part) rfl, hlenAt] at hprods
        have hToNat : Int.toNat (ps.length : ℤ) = ps.length := rfl
        let f : Nat → Option (ℝ × ℝ) := fun j =>
          (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun va =>
          (FP.ofVal .fp32 va).bind fun xaOpt =>
          match xaOpt.toReal? with
          | some x =>
            (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vb =>
            (FP.ofVal .fp32 vb).bind fun xbOpt =>
            match xbOpt.toReal? with
            | some y => some (x, y)
            | _ => none
          | _ => none
        have hMapEq : ty' = ty ∧ (List.range ps.length).mapM f = some psHw := by
          rcases hty with rfl | rfl <;> simp [dotTyCode] at hcode <;> subst hcode <;>
            (simp only [Option.bind_some, hToNat, ↓reduceIte,
              show (1 : ℤ) ≠ 0 by omega, Option.bind_eq_some_iff] at hprods;
             obtain ⟨ps', hMap, hEq⟩ := hprods;
             simp only [Option.some.injEq, Prod.mk.injEq] at hEq;
             obtain ⟨hTyEq, rfl⟩ := hEq;
             refine ⟨hTyEq.symm, ?_⟩;
             rw [← hMap]; congr 1; funext j; dsimp only [f];
             cases envHw _ <;> try rfl;
             simp only [Option.bind_some];
             cases FP.ofVal (𝕜 := ℝ) .fp32 _ <;> try rfl;
             simp only [Option.bind_some];
             cases ExtReal.toReal? _ <;> try rfl;
             cases envHw _ <;> try rfl;
             simp only [Option.bind_some];
             cases FP.ofVal (𝕜 := ℝ) .fp32 _ <;> try rfl;
             simp only [Option.bind_some];
             cases ExtReal.toReal? _ <;> rfl)
        obtain ⟨rfl, hMap⟩ := hMapEq
        obtain ⟨hLenHw, hItemHw⟩ := mapM_range_some_iff hMap
        refine ⟨rfl, hLenHw, fun p hp => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjp : j < ps.length := by omega
        have hfj := hItemHw j hj
        dsimp only [f] at hfj
        have hfac := hfacAt tv kv isv hlen j hjp
        rw [hag (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) rfl, hfac.1,
            hag (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) rfl, hfac.2] at hfj
        have hpair := hpairs tv kv isv hlen (ps[j]'hjp) (List.getElem_mem hjp)
        simp only [Option.bind_eq_some_iff] at hfj
        obtain ⟨va, hva, xaOpt, hofa, hrest⟩ := hfj
        cases hxa : xaOpt.toReal? with
        | none => simp [hxa] at hrest
        | some x =>
          simp only [hxa, Option.bind_eq_some_iff] at hrest
          obtain ⟨vb, hvb, xbOpt, hofb, hrest2⟩ := hrest
          cases hxb : xbOpt.toReal? with
          | none => simp [hxb] at hrest2
          | some y =>
            simp only [hxb, Option.some.injEq] at hrest2
            obtain ⟨x1, hof1, hle1⟩ := hpair.1.2 va hva
            obtain ⟨x2, hof2, hle2⟩ := hpair.2.2 vb hvb
            rw [hofa, Option.some.injEq] at hof1; subst hof1
            rw [hofb, Option.some.injEq] at hof2; subst hof2
            simp only [ExtReal.toReal?_coe, Option.some.injEq] at hxa hxb
            subst hxa; subst hxb
            rw [← hrest2]
            exact ⟨hle1, hle2⟩

theorem rule_hw_readDot_uniform {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {ty : FTy} {ps : List (SymTerm × SymTerm)}
    (hty : ty = .f16 ∨ ty = .bf16) (hdp : dotPairs d.body = some (ty, ps))
    {BA BB : Dy} (hBA0 : (0 : ℝ) ≤ BA.toField) (hBB0 : (0 : ℝ) ≤ BB.toField)
    {tArg kArg : SymTerm}
    (hpairs : ∀ t k : ℤ, ∀ p ∈ ps,
      HwBoundHolds BA unspecified (envAt env0 d.depth t k) M0 .fp32 p.1 ∧
      HwBoundHolds BB unspecified (envAt env0 d.depth t k) M0 .fp32 p.2) :
    HwDotBoundHolds ty ps.length BA BB unspecified envHw M0
      (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  obtain ⟨⟨code, hcode, htyAt⟩, hlenAt, hfacAt⟩ := (hruns.2.2.2.2.2.1 d hd).1 ty ps hdp
  have hFp8None : (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwProductsFp8 unspecified envHw M0 = none := by
    simp only [SymTerm.hwProductsFp8, Option.bind_eq_bind]
    cases tArg.hwVal unspecified envHw M0 with
    | none => rfl
    | some vt =>
      cases vt <;> try rfl
      cases kArg.hwVal unspecified envHw M0 with
      | none => rfl
      | some vk =>
        cases vk <;> try rfl
        simp only [Option.bind_some]
        rw [hag (.dotTyAt d.group d.site d.part) rfl, htyAt]
        rcases hty with rfl | rfl <;> (simp only [dotTyCode, Option.some.injEq] at hcode; subst hcode; simp)
  refine ⟨hty, hBA0, hBB0, fun ty' psHw hprods => ?_, hFp8None⟩
  simp only [SymTerm.hwProducts, Option.bind_eq_bind] at hprods
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hprods
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => cases vt <;> simp [ht, hk] at hprods
    | some vk =>
      simp only [ht, hk, Option.bind_some] at hprods
      cases vt <;> cases vk <;> try (simp at hprods)
      rename_i tv kv
      rw [hag (.dotTyAt d.group d.site d.part) rfl, htyAt,
          hag (.dotLenAt d.group d.site d.part) rfl, hlenAt] at hprods
      have hToNat : Int.toNat (ps.length : ℤ) = ps.length := rfl
      let f : Nat → Option (ℝ × ℝ) := fun j =>
        (envHw (.dotFactorHwAt d.group d.site d.part tv kv j false)).bind fun va =>
        (FP.ofVal .fp32 va).bind fun xaOpt =>
        match xaOpt.toReal? with
        | some x =>
          (envHw (.dotFactorHwAt d.group d.site d.part tv kv j true)).bind fun vb =>
          (FP.ofVal .fp32 vb).bind fun xbOpt =>
          match xbOpt.toReal? with
          | some y => some (x, y)
          | _ => none
        | _ => none
      have hMapEq : ty' = ty ∧ (List.range ps.length).mapM f = some psHw := by
        rcases hty with rfl | rfl <;> simp [dotTyCode] at hcode <;> subst hcode <;>
          (simp only [Option.bind_some, hToNat, ↓reduceIte,
            show (1 : ℤ) ≠ 0 by omega, Option.bind_eq_some_iff] at hprods;
           obtain ⟨ps', hMap, hEq⟩ := hprods;
           simp only [Option.some.injEq, Prod.mk.injEq] at hEq;
           obtain ⟨hTyEq, rfl⟩ := hEq;
           refine ⟨hTyEq.symm, ?_⟩;
           rw [← hMap]; congr 1; funext j; dsimp only [f];
           cases envHw _ <;> try rfl;
           simp only [Option.bind_some];
           cases FP.ofVal (𝕜 := ℝ) .fp32 _ <;> try rfl;
           simp only [Option.bind_some];
           cases ExtReal.toReal? _ <;> try rfl;
           cases envHw _ <;> try rfl;
           simp only [Option.bind_some];
           cases FP.ofVal (𝕜 := ℝ) .fp32 _ <;> try rfl;
           simp only [Option.bind_some];
           cases ExtReal.toReal? _ <;> rfl)
      obtain ⟨rfl, hMap⟩ := hMapEq
      obtain ⟨hLenHw, hItemHw⟩ := mapM_range_some_iff hMap
      refine ⟨rfl, hLenHw, fun p hp => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hjp : j < ps.length := by omega
      have hfj := hItemHw j hj
      dsimp only [f] at hfj
      have hfac := hfacAt tv kv j hjp
      rw [hag (.dotFactorHwAt d.group d.site d.part tv kv j false) rfl, hfac.1,
          hag (.dotFactorHwAt d.group d.site d.part tv kv j true) rfl, hfac.2] at hfj
      have hpair := hpairs tv kv (ps[j]'hjp) (List.getElem_mem hjp)
      simp only [Option.bind_eq_some_iff] at hfj
      obtain ⟨va, hva, xaOpt, hofa, hrest⟩ := hfj
      cases hxa : xaOpt.toReal? with
      | none => simp [hxa] at hrest
      | some x =>
        simp only [hxa, Option.bind_eq_some_iff] at hrest
        obtain ⟨vb, hvb, xbOpt, hofb, hrest2⟩ := hrest
        cases hxb : xbOpt.toReal? with
        | none => simp [hxb] at hrest2
        | some y =>
          simp only [hxb, Option.some.injEq] at hrest2
          obtain ⟨x1, hof1, hle1⟩ := hpair.1.2 va hva
          obtain ⟨x2, hof2, hle2⟩ := hpair.2.2 vb hvb
          rw [hofa, Option.some.injEq] at hof1; subst hof1
          rw [hofb, Option.some.injEq] at hof2; subst hof2
          simp only [ExtReal.toReal?_coe, Option.some.injEq] at hxa hxb
          subst hxa; subst hxb
          rw [← hrest2]
          exact ⟨hle1, hle2⟩

private theorem sum_abs_mul_le {BA BB : ℝ} (hBA0 : 0 ≤ BA) (hBB0 : 0 ≤ BB) :
    ∀ (ps : List (ℝ × ℝ)), (∀ p ∈ ps, |p.1| ≤ BA ∧ |p.2| ≤ BB) →
      (ps.map fun p => |p.1 * p.2|).sum ≤ (ps.length : ℝ) * (BA * BB) := by
  intro ps
  induction ps with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    have ha := h a (List.mem_cons_self ..)
    have h1 : |a.1 * a.2| ≤ BA * BB := by
      rw [abs_mul]; exact mul_le_mul ha.1 ha.2 (abs_nonneg _) hBA0
    have h2 := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    linarith

private theorem sum_mul_abs_le {ps : List (ℝ × ℝ)} :
    |(ps.map fun p => p.1 * p.2).sum| ≤ (ps.map fun p => |p.1 * p.2|).sum := by
  induction ps with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem rule_hw_mmaAcc {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {ty : FTy} {n : Nat} {c d : SymTerm} {Bc BA BB BOut : Dy}
    (hchk : checkHwMmaAcc ty n Bc BA BB BOut = true)
    (hc : HwBoundHolds Bc unspecified envHw M0 .fp32 c)
    (hd : HwDotBoundHolds ty n BA BB unspecified envHw M0 d) :
    HwBoundHolds BOut unspecified envHw M0 .fp32 (.app2 .mmaAcc c d) := by
  simp only [checkHwMmaAcc, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨_, hBc0⟩, hBA0⟩, hBB0⟩, hMaxF⟩, hLeOut⟩ := hchk
  have hBc0' : (0 : ℝ) ≤ Bc.toField := Dy.nonneg_sound hBc0
  have hBA0' : (0 : ℝ) ≤ BA.toField := Dy.nonneg_sound hBA0
  have hBB0' : (0 : ℝ) ≤ BB.toField := Dy.nonneg_sound hBB0
  let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
    ((2 : ℝ) ^ ty.fmt.emin * (BA.toField + BB.toField) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
  let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
  let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
  let su : ℝ := step + u
  let raw : ℝ := Bc.toField + (n : ℝ) * (BA.toField * BB.toField)
  have hCastN : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hBndEq : ((hwMmaAccBound ty n Bc BA BB).toField : ℝ) =
      raw * (1 + su) + (step * pad + (2 : ℝ) ^ (-148 : ℤ)) := by
    simp only [hwMmaAccBound, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Dy.toField_max, hCastN, Int.cast_natCast, raw, su, step, u, pad]
  have hPad0 : 0 ≤ pad := le_max_of_le_left (zpow_pos (by norm_num) _).le
  have hBnd0 : 0 ≤ raw * (1 + su) + (step * pad + (2 : ℝ) ^ (-148 : ℤ)) := by positivity
  have hMax : raw * (1 + su) + (step * pad + (2 : ℝ) ^ (-148 : ℤ)) ≤ FloatFormat.fp32.maxFinite := by
    have := Dy.le_sound (𝕜 := ℝ) hMaxF
    rwa [hBndEq, Dy.maxFinite_toField] at this
  have hOut : raw * (1 + su) + (step * pad + (2 : ℝ) ^ (-148 : ℤ)) ≤ BOut.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hLeOut
    rwa [hBndEq] at this
  refine ⟨hBnd0.trans hOut, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hvc : c.hwVal unspecified envHw M0 with
  | none => simp [hvc] at hv
  | some vc =>
    obtain ⟨cH, hofC, hcLe⟩ := hc.2 vc hvc
    cases hprods : d.hwProducts unspecified envHw M0 with
    | none => simp [hvc, hprods, hofC, hd.2.2.2.2] at hv
    | some tp =>
      rcases tp with ⟨ty', psHw⟩
      simp only [hvc, hprods, Option.bind_some, hofC, ExtReal.toReal?_coe] at hv
      obtain ⟨htyEq, hLen, hItems⟩ := hd.2.2.2.1 ty' psHw hprods
      subst ty'
      rw [htc.ofHalf ty cH psHw hd.1.symm] at hv
      have hFda := abs_fusedDotAdd_sub_le 25 ty cH psHw BA.toField BB.toField pad
        (fun p hp => (hItems p hp).1) (fun p hp => (hItems p hp).2)
        (le_max_left _ _) (le_max_right _ _)
      rw [hLen] at hFda
      have hFp32P : (FloatFormat.fp32.p : ℤ) = 24 := by decide
      have hFp32Emin : FloatFormat.fp32.emin = -126 := by decide
      rw [hFp32P, hFp32Emin] at hFda
      have hsub1 : (1 : ℤ) - 24 = -23 := by omega
      have hsub2 : (-126 : ℤ) - 24 + 1 = -149 := by omega
      have hsub3 : -((25 : ℕ) : ℤ) = (-25 : ℤ) := rfl
      have hFda' : |fusedDotAdd 25 ty cH psHw - (cH + (psHw.map fun p => p.1 * p.2).sum)| ≤
          su * (|cH| + (psHw.map fun p => |p.1 * p.2|).sum) + step * pad + (2 : ℝ) ^ (-149 : ℤ) := by
        simpa only [su, step, u, hsub1, hsub2, hsub3, add_mul] using hFda
      have hSumAbs : (psHw.map fun p => |p.1 * p.2|).sum ≤ (n : ℝ) * (BA.toField * BB.toField) := by
        rw [← hLen]; exact sum_abs_mul_le hBA0' hBB0' psHw hItems
      have hRawSum : |cH| + (psHw.map fun p => |p.1 * p.2|).sum ≤ raw := by
        dsimp only [raw]; linarith
      have hCenter : |cH + (psHw.map fun p => p.1 * p.2).sum| ≤ raw := by
        have := abs_add_le cH (psHw.map fun p => p.1 * p.2).sum
        have := sum_mul_abs_le (ps := psHw)
        linarith
      have hFdaAbs : |fusedDotAdd 25 ty cH psHw| + (2 : ℝ) ^ (-149 : ℤ) ≤
          raw * (1 + su) + (step * pad + (2 : ℝ) ^ (-148 : ℤ)) := by
        have htri := abs_sub_abs_le_abs_sub (fusedDotAdd 25 ty cH psHw) (cH + (psHw.map fun p => p.1 * p.2).sum)
        have hmul : su * (|cH| + (psHw.map fun p => |p.1 * p.2|).sum) ≤ su * raw :=
          mul_le_mul_of_nonneg_left hRawSum (by positivity)
        have h2 : (2 : ℝ) ^ (-149 : ℤ) + (2 : ℝ) ^ (-149 : ℤ) = (2 : ℝ) ^ (-148 : ℤ) := by norm_num
        linarith
      have hFdaMax : |fusedDotAdd 25 ty cH psHw| ≤ FloatFormat.fp32.maxFinite := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (-149 : ℤ) := by positivity
        linarith
      obtain ⟨rH, hrH⟩ := fit_some_of_abs_le .f32 false hFdaMax
      have hFitErr := fit_exact_le .f32 false hFdaMax hrH
      have hSubEq : ((Dy.flushEta .fp32 false).toField : ℝ) = (2 : ℝ) ^ (-149 : ℤ) := by
        rw [Dy.flushEta_toField]; simp [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
      rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hSubEq] at hFitErr
      have hrH' : FP.fit .f32 {} ((fusedDotAdd 25 ty cH psHw : ℝ) : ExtReal ℝ) = some (rH : ExtReal ℝ) := hrH
      rw [hrH'] at hv
      simp only [Option.map_some, Option.some.injEq] at hv; subst hv
      have hrAbs : |rH| ≤ BOut.toField := by
        have := abs_sub_abs_le_abs_sub rH (fusedDotAdd 25 ty cH psHw)
        linarith
      exact ⟨rH, by simp [FP.ofVal], hrAbs⟩

/-! ### Zero-Drift `phiVal` & Hardware Max Trees / Dominance -/

theorem flushVal_neg (F : FloatFormat) (ftz : Bool) (x : ℝ) :
    flushVal F ftz (-x) = -flushVal F ftz x := by
  unfold flushVal
  simp only [abs_neg]
  split_ifs <;> ring

theorem phiVal_neg (F : FloatFormat) (ftz : Bool) (x : ℝ) :
    phiVal F ftz (-x) = -phiVal F ftz x := by
  unfold phiVal
  dsimp only
  rw [flushVal_neg, roundTo_neg, abs_neg]
  split_ifs <;> ring

theorem phiVal_two_zpow (ftz : Bool) {kPow : ℕ} (hk : kPow ≤ 127) :
    phiVal .fp32 ftz ((2 : ℝ) ^ (kPow : ℤ)) = (2 : ℝ) ^ (kPow : ℤ) := by
  have hp : 1 ≤ FloatFormat.fp32.p := by decide
  have hemin : FloatFormat.fp32.emin = -126 := by decide
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (kPow : ℤ) := by
    have : (2 : ℝ) ^ (0 : ℤ) ≤ (2 : ℝ) ^ (kPow : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (kPow : ℤ) := by linarith
  have hfl : flushVal .fp32 ftz ((2 : ℝ) ^ (kPow : ℤ)) = (2 : ℝ) ^ (kPow : ℤ) := by
    unfold flushVal
    rw [hemin, abs_of_pos hpos]
    have hlt : ¬(ftz = true ∧ (2 : ℝ) ^ (kPow : ℤ) < (2 : ℝ) ^ (-126 : ℤ)) := by
      rintro ⟨_, h⟩
      have : (2 : ℝ) ^ (-126 : ℤ) < 1 := by norm_num
      linarith
    rw [if_neg hlt]
  unfold phiVal; dsimp only
  rw [hfl, roundTo_two_zpow hp FloatFormat.fp32.emin (kPow : ℤ) (by omega), abs_of_pos hpos]
  have hno0 : ¬((2 : ℝ) ^ (kPow : ℤ) ≤ FP.halfSubnormal .fp32 ∨
      (ftz = true ∧ (2 : ℝ) ^ (kPow : ℤ) < (2 : ℝ) ^ FloatFormat.fp32.emin - FP.halfSubnormal .fp32)) := by
    have hhs : FP.halfSubnormal (𝕜 := ℝ) .fp32 < 1 := by
      unfold FP.halfSubnormal; norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p, FloatFormat.bias]
    have he1 : (2 : ℝ) ^ FloatFormat.fp32.emin < 1 := by rw [hemin]; norm_num
    have hhs0 : (0 : ℝ) < FP.halfSubnormal .fp32 := zpow_pos (by norm_num) _
    rintro (h | ⟨_, h⟩) <;> linarith
  rw [if_neg hno0]

theorem two_zpow_le_fp32_maxFinite {kPow : ℕ} (hk : kPow ≤ 127) :
    (2 : ℝ) ^ (kPow : ℤ) ≤ FloatFormat.fp32.maxFinite := by
  have h1 : (2 : ℝ) ^ (kPow : ℤ) ≤ (2 : ℝ) ^ (127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (127 : ℤ) ≤ FloatFormat.fp32.maxFinite := by
    norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.bias, FloatFormat.p]
  exact h1.trans h2

/-- Every natural number `mBound ≤ 2 ^ 24` is exact in fp32 and therefore fixed by `phiVal .fp32 ftz`. -/
theorem phiVal_nat_eq (ftz : Bool) {mBound : ℕ} (hm : mBound ≤ 2 ^ 24) :
    phiVal .fp32 ftz (mBound : ℝ) = (mBound : ℝ) := by
  rcases Nat.eq_zero_or_pos mBound with rfl | hmPos
  · simpa using phiVal_zero (𝕜 := ℝ) .fp32 ftz
  rcases eq_or_lt_of_le hm with rfl | hmLt
  · have h := phiVal_two_zpow ftz (kPow := 24) (by decide)
    norm_num at h ⊢; exact h
  have hge1 : (1 : ℝ) ≤ (mBound : ℝ) := by exact_mod_cast hmPos
  have hpos : (0 : ℝ) < (mBound : ℝ) := by linarith
  have hemin : FloatFormat.fp32.emin = -126 := by decide
  have hp : FloatFormat.fp32.p = 24 := by decide
  have hfl : flushVal .fp32 ftz (mBound : ℝ) = (mBound : ℝ) := by
    unfold flushVal; rw [hemin, abs_of_pos hpos]
    split_ifs with h
    · have : (2 : ℝ) ^ (-126 : ℤ) < 1 := by norm_num
      linarith [h.2]
    · rfl
  have hlogGe : 0 ≤ Int.log 2 (mBound : ℝ) := by
    rw [← Int.zpow_le_iff_le_log (by norm_num) hpos]; simpa using hge1
  have hlogLt : Int.log 2 (mBound : ℝ) < 24 := by
    rw [← Int.lt_zpow_iff_log_lt (by norm_num) hpos]
    have hlt24 : (mBound : ℝ) < (2 : ℝ) ^ (24 : ℤ) := by norm_num; exact_mod_cast hmLt
    exact hlt24
  have hRnd : roundTo FloatFormat.fp32.p FloatFormat.fp32.emin (mBound : ℝ) = (mBound : ℝ) := by
    set e := Int.log 2 (mBound : ℝ)
    have hulp : ulp FloatFormat.fp32.p FloatFormat.fp32.emin (mBound : ℝ) = (2 : ℝ) ^ (e - 23) := by
      unfold ulp; rw [abs_of_pos hpos, hemin, hp, max_eq_left (by omega : (-126 : ℤ) ≤ e)]
      congr 1
    set k : ℕ := (23 - e).toNat
    have hk : (k : ℤ) = 23 - e := Int.toNat_of_nonneg (by omega)
    have hdiv : (mBound : ℝ) / ulp FloatFormat.fp32.p FloatFormat.fp32.emin (mBound : ℝ) =
        (((mBound * 2 ^ k : ℕ) : ℤ) : ℝ) := by
      rw [hulp, div_eq_mul_inv, ← zpow_neg, show -(e - 23) = (k : ℤ) by omega, zpow_natCast]
      push_cast; ring
    unfold roundTo
    rw [hdiv, roundEven_intCast, ← hdiv, mul_div_cancel₀ _ (ulp_pos _ _ _).ne']
  unfold phiVal; dsimp only
  rw [hfl, hRnd, abs_of_pos hpos]
  have hno0 : ¬((mBound : ℝ) ≤ FP.halfSubnormal .fp32 ∨
      (ftz = true ∧ (mBound : ℝ) < (2 : ℝ) ^ FloatFormat.fp32.emin - FP.halfSubnormal .fp32)) := by
    have hhs : FP.halfSubnormal (𝕜 := ℝ) .fp32 < 1 := by
      unfold FP.halfSubnormal; norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p, FloatFormat.bias]
    have he1 : (2 : ℝ) ^ FloatFormat.fp32.emin < 1 := by rw [hemin]; norm_num
    have hhs0 : (0 : ℝ) < FP.halfSubnormal .fp32 := zpow_pos (by norm_num) _
    rintro (h | ⟨_, h⟩) <;> linarith
  rw [if_neg hno0]

theorem abs_phiVal_le_nat (ftz : Bool) {mBound : ℕ} (hm : mBound ≤ 2 ^ 24) {x : ℝ}
    (hx : |x| ≤ (mBound : ℝ)) :
    |phiVal .fp32 ftz x| ≤ (mBound : ℝ) := by
  have hp : 1 ≤ FloatFormat.fp32.p := by decide
  obtain ⟨hxL, hxR⟩ := abs_le.mp hx
  have h1 := phiVal_mono .fp32 hp ftz hxL
  have h2 := phiVal_mono .fp32 hp ftz hxR
  rw [phiVal_neg, phiVal_nat_eq ftz hm] at h1
  rw [phiVal_nat_eq ftz hm] at h2
  exact abs_le.mpr ⟨h1, h2⟩

theorem nat_le_fp32_maxFinite {mBound : ℕ} (hm : mBound ≤ 2 ^ 24) :
    (mBound : ℝ) ≤ FloatFormat.fp32.maxFinite := by
  have h1 : (mBound : ℝ) ≤ (2 : ℝ) ^ (24 : ℤ) := by norm_num; exact_mod_cast hm
  exact h1.trans (two_zpow_le_fp32_maxFinite (kPow := 24) (by decide))

/-- A valid finite-or-`-∞` value inside `[-mBound, mBound]` already fixed by `phiExt .fp32 ftz`. -/
def MaxValOk (ftz : Bool) (mBound : ℕ) (x : ExtReal ℝ) : Prop :=
  x = ⊥ ∨ ∃ r : ℝ, x = (r : ExtReal ℝ) ∧ |r| ≤ (mBound : ℝ) ∧ phiVal .fp32 ftz r = r

theorem MaxValOk.phiExt_eq {ftz : Bool} {mBound : ℕ} {x : ExtReal ℝ} (h : MaxValOk ftz mBound x) :
    phiExt .fp32 ftz x = x := by
  rcases h with rfl | ⟨r, rfl, _, hphi⟩
  · rfl
  · simp [phiExt_coe, hphi]

/-- Hardware-only bound on a leaf or sub-expression feeding a `max` tree: `-∞` or finite `|r| ≤ mBound`. -/
def MaxTreeHolds (mBound : ℕ) (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ))
    (M0 : Mem ℝ) (t : SymTerm) : Prop :=
  ∀ vH : Val ℝ, t.hwVal unspecified envHw M0 = some vH →
    ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧
      (xH = ⊥ ∨ ∃ r : ℝ, xH = (r : ExtReal ℝ) ∧ |r| ≤ (mBound : ℝ))

/-- Hardware-only invariant on a `max{.ftz}.f32` tree output: `MaxValOk ftz mBound` (zero drift). -/
def MaxHwOk (ftz : Bool) (mBound : ℕ) (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ))
    (M0 : Mem ℝ) (t : SymTerm) : Prop :=
  ∀ vH : Val ℝ, t.hwVal unspecified envHw M0 = some vH →
    ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH

/-- Hardware dominance: `tree` is `MaxHwOk`, and `phiExt .fp32 ftz leaf^{hw} ≤ tree^{hw}`. -/
def MaxDomHolds (ftz : Bool) (mBound : ℕ) (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ))
    (M0 : Mem ℝ) (leaf tree : SymTerm) : Prop :=
  MaxHwOk ftz mBound unspecified envHw M0 tree ∧
  ∀ vL vT : Val ℝ,
    leaf.hwVal unspecified envHw M0 = some vL →
    tree.hwVal unspecified envHw M0 = some vT →
    ∃ xL xT : ExtReal ℝ,
      FP.ofVal .fp32 vL = some xL ∧ FP.ofVal .fp32 vT = some xT ∧
      (xL = ⊥ ∨ ∃ r : ℝ, xL = (r : ExtReal ℝ) ∧ |r| ≤ (mBound : ℝ)) ∧
      phiExt .fp32 ftz xL ≤ xT

theorem MaxHwOk.toMaxTree {ftz : Bool} {mBound : ℕ} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {t : SymTerm}
    (h : MaxHwOk ftz mBound unspecified envHw M0 t) :
    MaxTreeHolds mBound unspecified envHw M0 t := by
  intro vH hv
  obtain ⟨xH, hof, hok⟩ := h vH hv
  rcases hok with rfl | ⟨r, rfl, hle, _⟩
  · exact ⟨⊥, hof, Or.inl rfl⟩
  · exact ⟨(r : ExtReal ℝ), hof, Or.inr ⟨r, rfl, hle⟩⟩

theorem rule_maxHwOk_negInf {ftz : Bool} {mBound : ℕ} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} :
    MaxHwOk ftz mBound unspecified envHw M0 (.const 4286578688) := by
  intro vH hv
  simp only [SymTerm.hwVal, Option.some.injEq] at hv; subst hv
  exact ⟨⊥, ofVal_fp32_negInf, Or.inl rfl⟩

theorem rule_maxTree_hwBound {B : Dy} {mBound : ℕ} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {t : SymTerm}
    (hB : B.le (Dy.ofInt mBound) = true)
    (h : HwBoundHolds B unspecified envHw M0 .fp32 t) :
    MaxTreeHolds mBound unspecified envHw M0 t := by
  have hB' : (B.toField : ℝ) ≤ (mBound : ℝ) := by
    simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hB
  intro vH hv
  obtain ⟨xH, hof, hxB⟩ := h.2 vH hv
  exact ⟨(xH : ExtReal ℝ), hof, Or.inr ⟨xH, rfl, hxB.trans hB'⟩⟩

theorem rule_maxTree_selp {mBound : ℕ} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {c a b : SymTerm}
    (ha : MaxTreeHolds mBound unspecified envHw M0 a)
    (hb : MaxTreeHolds mBound unspecified envHw M0 b) :
    MaxTreeHolds mBound unspecified envHw M0 (.app3 .selp c a b) := by
  intro vH hv
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hc : c.hwVal unspecified envHw M0 with
  | none => simp [hc] at hv
  | some cv =>
    simp only [hc, Option.bind_some] at hv
    split_ifs at hv with h1
    · exact ha vH hv
    · exact hb vH hv

theorem rule_maxHwOk_selp {ftz : Bool} {mBound : ℕ} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {c a b : SymTerm}
    (ha : MaxHwOk ftz mBound unspecified envHw M0 a)
    (hb : MaxHwOk ftz mBound unspecified envHw M0 b) :
    MaxHwOk ftz mBound unspecified envHw M0 (.app3 .selp c a b) := by
  intro vH hv
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hc : c.hwVal unspecified envHw M0 with
  | none => simp [hc] at hv
  | some cv =>
    simp only [hc, Option.bind_some] at hv
    split_ifs at hv with h1
    · exact ha vH hv
    · exact hb vH hv

theorem rule_maxHwOk_assumed {ftz : Bool} {mBound : ℕ} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {s : Nat} {a : SymTerm}
    (ha : MaxHwOk ftz mBound unspecified envHw M0 a) :
    MaxHwOk ftz mBound unspecified envHw M0 (.app1 (.assumed s) a) := by
  intro vH hv
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hv
  | some va =>
    simp only [hva, Option.bind_some, Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal,
      Fn1.isData, Fn1.eval, Option.orElse_some, Option.some.injEq] at hv
    subst hv; exact ha va hva

theorem rule_maxHwOk_readCall {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {tArg kArg : SymTerm}
    (hbody : ∀ t k : ℤ, MaxHwOk ftz mBound unspecified (envAt env0 d.depth t k) M0 d.body) :
    MaxHwOk ftz mBound unspecified envHw M0 (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  intro vH hv
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => simp [ht, hk] at hv
    | some vk =>
      simp only [ht, hk, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval] at hv
      cases vt <;> cases vk <;> try (simp [Fn2.hwBeyond] at hv; done)
      rename_i tv kv
      simp only [Fn2.hwBeyond] at hv
      have hEnv : envHw (.readHwAt d.group d.site d.part tv kv) = some vH := by
        cases h : envHw (.readHwAt d.group d.site d.part tv kv) <;> simp [h] at hv; exact congrArg some hv
      rw [hag (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2] at hEnv
      exact hbody tv kv vH hEnv

theorem rule_maxHwOk_familyCall {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {tArg kArg iArg : SymTerm}
    (hiLen : idxTermLen iArg = some d.indices.length)
    (hbody : ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      MaxHwOk ftz mBound unspecified (envAtIndices env0 d.depth t k d.indices is) M0 d.body) :
    MaxHwOk ftz mBound unspecified envHw M0 (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  intro vH hv
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => simp [ht, hk] at hv
    | some vk =>
      cases hi : iArg.indexInts envHw with
      | none => simp [ht, hk, hi] at hv
      | some isv =>
        simp only [ht, hk, hi, Option.bind_some] at hv
        cases vt <;> cases vk <;> try (simp at hv)
        rename_i tv kv
        have hlen := indexInts_length_of_idxTermLen hiLen hi
        rw [hag (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2] at hv
        exact hbody tv kv isv hlen vH hv

private theorem hwVal_fmax_step {ftz : Bool} {mBound : ℕ} (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {a b : SymTerm} {va vb : Val ℝ} {xa xb : ExtReal ℝ}
    (ha : a.hwVal unspecified envHw M0 = some va) (hb : b.hwVal unspecified envHw M0 = some vb)
    (hofA : FP.ofVal .fp32 va = some xa) (hofB : FP.ofVal .fp32 vb = some xb)
    (hbndA : xa = ⊥ ∨ ∃ r : ℝ, xa = (r : ExtReal ℝ) ∧ |r| ≤ (mBound : ℝ))
    (hbndB : xb = ⊥ ∨ ∃ r : ℝ, xb = (r : ExtReal ℝ) ∧ |r| ≤ (mBound : ℝ)) :
    (SymTerm.app2 (.fbin .max { ftz := ftz } .f32) a b).hwVal unspecified envHw M0 =
      some (.num .fp32 (phiExt .fp32 ftz (max xa xb))) ∧
    MaxValOk ftz mBound (phiExt .fp32 ftz (max xa xb)) ∧
    phiExt .fp32 ftz xa ≤ phiExt .fp32 ftz (max xa xb) ∧
    phiExt .fp32 ftz xb ≤ phiExt .fp32 ftz (max xa xb) := by
  have hp : 1 ≤ FloatFormat.fp32.p := by decide
  have hPhiA : PhiBound ftz xa xa := by
    rcases hbndA with rfl | ⟨r, rfl, hle⟩
    · exact PhiBound.bot ftz
    · exact PhiBound.refl_fin ftz (hle.trans (nat_le_fp32_maxFinite hm))
  have hPhiB : PhiBound ftz xb xb := by
    rcases hbndB with rfl | ⟨r, rfl, hle⟩
    · exact PhiBound.bot ftz
    · exact PhiBound.refl_fin ftz (hle.trans (nat_le_fp32_maxFinite hm))
  have hStep := (PhiBound.max_step hPhiA hPhiB).1
  have hHw : (SymTerm.app2 (.fbin .max { ftz := ftz } .f32) a b).hwVal unspecified envHw M0 =
      some (.num .fp32 (phiExt .fp32 ftz (max xa xb))) := by
    simp only [SymTerm.hwVal, ha, hb, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl]
    simp only [elem_of_ofVal (ty := .f32) rfl hofA, elem_of_ofVal (ty := .f32) rfl hofB,
      Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, FP.bin,
      Bool.false_eq_true, ↓reduceIte]
    rw [hStep]; rfl
  have hOk : MaxValOk ftz mBound (phiExt .fp32 ftz (max xa xb)) := by
    rcases hbndA with rfl | ⟨ra, rfl, hleA⟩
    · rcases hbndB with rfl | ⟨rb, rfl, hleB⟩
      · exact Or.inl rfl
      · rw [max_eq_right bot_le, phiExt_coe]
        exact Or.inr ⟨phiVal .fp32 ftz rb, rfl, abs_phiVal_le_nat ftz hm hleB,
          phiVal_idem .fp32 hp ftz rb⟩
    · rcases hbndB with rfl | ⟨rb, rfl, hleB⟩
      · rw [max_eq_left bot_le, phiExt_coe]
        exact Or.inr ⟨phiVal .fp32 ftz ra, rfl, abs_phiVal_le_nat ftz hm hleA,
          phiVal_idem .fp32 hp ftz ra⟩
      · have hmaxCoe : max (ra : ExtReal ℝ) (rb : ExtReal ℝ) = ((max ra rb : ℝ) : ExtReal ℝ) := by
          rcases le_total ra rb with h | h
          · rw [max_eq_right h, max_eq_right (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h))]
          · rw [max_eq_left h, max_eq_left (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h))]
        have hleM : |max ra rb| ≤ (mBound : ℝ) := by
          rcases le_total ra rb with h | h
          · rwa [max_eq_right h]
          · rwa [max_eq_left h]
        rw [hmaxCoe, phiExt_coe]
        exact Or.inr ⟨phiVal .fp32 ftz (max ra rb), rfl, abs_phiVal_le_nat ftz hm hleM,
          phiVal_idem .fp32 hp ftz (max ra rb)⟩
  have hMono : ∀ {u v : ExtReal ℝ}, u ≤ v → phiExt .fp32 ftz u ≤ phiExt .fp32 ftz v := by
    intro u v huv
    cases u with
    | none => exact bot_le
    | some u' =>
      cases v with
      | none => exact absurd huv (not_le_of_gt (WithBot.bot_lt_coe u'))
      | some v' =>
        cases u' with
        | top =>
          cases v' with
          | top => exact le_rfl
          | coe vr =>
            have : (⊤ : WithTop ℝ) ≤ (vr : WithTop ℝ) := WithBot.coe_le_coe.mp huv
            exact absurd this (not_le_of_gt (WithTop.coe_lt_top vr))
        | coe ur =>
          cases v' with
          | top => exact WithBot.coe_le_coe.mpr le_top
          | coe vr =>
            have hle : ur ≤ vr := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp huv)
            exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (phiVal_mono .fp32 hp ftz hle))
  exact ⟨hHw, hOk, hMono (le_max_left xa xb), hMono (le_max_right xa xb)⟩

theorem rule_maxHwOk_maxBin {ftz : Bool} {mBound : ℕ} (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {a b : SymTerm}
    (ha : MaxTreeHolds mBound unspecified envHw M0 a)
    (hb : MaxTreeHolds mBound unspecified envHw M0 b) :
    MaxHwOk ftz mBound unspecified envHw M0 (.app2 (.fbin .max { ftz := ftz } .f32) a b) := by
  intro vH hv
  have hsub : ∃ va vb, a.hwVal unspecified envHw M0 = some va ∧ b.hwVal unspecified envHw M0 = some vb := by
    simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
    cases hva : a.hwVal unspecified envHw M0 with
    | none => simp [hva] at hv
    | some va =>
      cases hvb : b.hwVal unspecified envHw M0 with
      | none => simp [hva, hvb] at hv
      | some vb => exact ⟨va, vb, rfl, rfl⟩
  obtain ⟨va, vb, hva, hvb⟩ := hsub
  obtain ⟨xa, hofA, hbndA⟩ := ha va hva
  obtain ⟨xb, hofB, hbndB⟩ := hb vb hvb
  obtain ⟨hHw, hOk, _, _⟩ := hwVal_fmax_step (ftz := ftz) hm hva hvb hofA hofB hbndA hbndB
  rw [hHw, Option.some.injEq] at hv; subst hv
  exact ⟨phiExt .fp32 ftz (max xa xb), by simp [FP.ofVal], hOk⟩

theorem rule_maxDom_refl {ftz : Bool} {mBound : ℕ} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {t : SymTerm}
    (ht : MaxHwOk ftz mBound unspecified envHw M0 t) :
    MaxDomHolds ftz mBound unspecified envHw M0 t t := by
  refine ⟨ht, fun vL vT hL hT => ?_⟩
  rw [hL, Option.some.injEq] at hT; subst hT
  obtain ⟨x, hof, hok⟩ := ht vL hL
  refine ⟨x, x, hof, hof, ?_, by rw [hok.phiExt_eq]⟩
  rcases hok with rfl | ⟨r, rfl, hle, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨r, rfl, hle⟩

theorem rule_maxDom_negInf {ftz : Bool} {mBound : ℕ} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {tree : SymTerm}
    (ht : MaxHwOk ftz mBound unspecified envHw M0 tree) :
    MaxDomHolds ftz mBound unspecified envHw M0 (.const 4286578688) tree := by
  refine ⟨ht, fun vL vT hL hT => ?_⟩
  simp only [SymTerm.hwVal, Option.some.injEq] at hL; subst hL
  obtain ⟨xT, hofT, _⟩ := ht vT hT
  exact ⟨⊥, xT, ofVal_fp32_negInf, hofT, Or.inl rfl, bot_le⟩

theorem rule_maxDom_maxLeft {ftz : Bool} {mBound : ℕ} (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {a b : SymTerm}
    (ha : MaxTreeHolds mBound unspecified envHw M0 a)
    (hb : MaxTreeHolds mBound unspecified envHw M0 b) :
    MaxDomHolds ftz mBound unspecified envHw M0 a (.app2 (.fbin .max { ftz := ftz } .f32) a b) := by
  refine ⟨rule_maxHwOk_maxBin hm ha hb, fun vL vT hL hT => ?_⟩
  have hvb : ∃ vb, b.hwVal unspecified envHw M0 = some vb := by
    simp only [SymTerm.hwVal, hL, Option.bind_eq_bind, Option.bind_some] at hT
    cases h : b.hwVal unspecified envHw M0 with
    | none => simp [h] at hT
    | some vb => exact ⟨vb, rfl⟩
  obtain ⟨vb, hvb⟩ := hvb
  obtain ⟨xa, hofA, hbndA⟩ := ha vL hL
  obtain ⟨xb, hofB, hbndB⟩ := hb vb hvb
  obtain ⟨hHw, _, hleA, _⟩ := hwVal_fmax_step (ftz := ftz) hm hL hvb hofA hofB hbndA hbndB
  rw [hHw, Option.some.injEq] at hT; subst hT
  exact ⟨xa, phiExt .fp32 ftz (max xa xb), hofA, by simp [FP.ofVal], hbndA, hleA⟩

theorem rule_maxDom_maxRight {ftz : Bool} {mBound : ℕ} (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {a b : SymTerm}
    (ha : MaxTreeHolds mBound unspecified envHw M0 a)
    (hb : MaxTreeHolds mBound unspecified envHw M0 b) :
    MaxDomHolds ftz mBound unspecified envHw M0 b (.app2 (.fbin .max { ftz := ftz } .f32) a b) := by
  refine ⟨rule_maxHwOk_maxBin hm ha hb, fun vL vT hL hT => ?_⟩
  have hva : ∃ va, a.hwVal unspecified envHw M0 = some va := by
    simp only [SymTerm.hwVal, Option.bind_eq_bind] at hT
    cases h : a.hwVal unspecified envHw M0 with
    | none => simp [h] at hT
    | some va => exact ⟨va, rfl⟩
  obtain ⟨va, hva⟩ := hva
  obtain ⟨xa, hofA, hbndA⟩ := ha va hva
  obtain ⟨xb, hofB, hbndB⟩ := hb vL hL
  obtain ⟨hHw, _, _, hleB⟩ := hwVal_fmax_step (ftz := ftz) hm hva hL hofA hofB hbndA hbndB
  rw [hHw, Option.some.injEq] at hT; subst hT
  exact ⟨xb, phiExt .fp32 ftz (max xa xb), hofB, by simp [FP.ofVal], hbndB, hleB⟩

theorem rule_maxDom_trans {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {a b c : SymTerm}
    (hab : MaxDomHolds ftz mBound unspecified envHw M0 a b)
    (hbc : MaxDomHolds ftz mBound unspecified envHw M0 b c)
    (hbSome : ∀ vA vC, a.hwVal unspecified envHw M0 = some vA → c.hwVal unspecified envHw M0 = some vC →
      ∃ vB, b.hwVal unspecified envHw M0 = some vB) :
    MaxDomHolds ftz mBound unspecified envHw M0 a c := by
  refine ⟨hbc.1, fun vA vC hA hC => ?_⟩
  obtain ⟨vB, hB⟩ := hbSome vA vC hA hC
  obtain ⟨xA, xB1, hofA, hofB1, hbndA, hleAB⟩ := hab.2 vA vB hA hB
  obtain ⟨xB2, xC, hofB2, hofC, _, hleBC⟩ := hbc.2 vB vC hB hC
  obtain ⟨xB3, hofB3, hokB⟩ := hab.1 vB hB
  rw [hofB1, Option.some.injEq] at hofB2; subst hofB2
  rw [hofB1, Option.some.injEq] at hofB3; subst hofB3
  rw [hokB.phiExt_eq] at hleBC
  exact ⟨xA, xC, hofA, hofC, hbndA, hleAB.trans hleBC⟩

theorem rule_maxDom_inMaxLeft {ftz : Bool} {mBound : ℕ} (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {leaf a b : SymTerm}
    (hleaf : MaxDomHolds ftz mBound unspecified envHw M0 leaf a)
    (hb : MaxTreeHolds mBound unspecified envHw M0 b) :
    MaxDomHolds ftz mBound unspecified envHw M0 leaf (.app2 (.fbin .max { ftz := ftz } .f32) a b) := by
  apply rule_maxDom_trans hleaf (rule_maxDom_maxLeft hm hleaf.1.toMaxTree hb)
  intro _ vC _ hC
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hC
  cases ha : a.hwVal unspecified envHw M0 with
  | none => simp [ha] at hC
  | some va => exact ⟨va, rfl⟩

theorem rule_maxDom_inMaxRight {ftz : Bool} {mBound : ℕ} (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {leaf a b : SymTerm}
    (ha : MaxTreeHolds mBound unspecified envHw M0 a)
    (hleaf : MaxDomHolds ftz mBound unspecified envHw M0 leaf b) :
    MaxDomHolds ftz mBound unspecified envHw M0 leaf (.app2 (.fbin .max { ftz := ftz } .f32) a b) := by
  apply rule_maxDom_trans hleaf (rule_maxDom_maxRight hm ha hleaf.1.toMaxTree)
  intro _ vC _ hC
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hC
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hC
  | some va =>
    cases hvb : b.hwVal unspecified envHw M0 with
    | none => simp [hva, hvb] at hC
    | some vb => exact ⟨vb, rfl⟩

theorem rule_maxDom_assumedRight {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {leaf a : SymTerm} {s : Nat}
    (h : MaxDomHolds ftz mBound unspecified envHw M0 leaf a) :
    MaxDomHolds ftz mBound unspecified envHw M0 leaf (.app1 (.assumed s) a) := by
  refine ⟨rule_maxHwOk_assumed h.1, fun vL vT hL hT => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hT
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hT
  | some va =>
    simp only [hva, Option.bind_some, Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal,
      Fn1.isData, Fn1.eval, Option.orElse_some, Option.some.injEq] at hT
    subst hT; exact h.2 vL va hL hva

theorem rule_maxDom_selpLeft {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {c a b tree : SymTerm}
    (ha : MaxDomHolds ftz mBound unspecified envHw M0 a tree)
    (hb : MaxDomHolds ftz mBound unspecified envHw M0 b tree) :
    MaxDomHolds ftz mBound unspecified envHw M0 (.app3 .selp c a b) tree := by
  refine ⟨ha.1, fun vL vT hL hT => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hL
  cases hc : c.hwVal unspecified envHw M0 with
  | none => simp [hc] at hL
  | some cv =>
    simp only [hc, Option.bind_some] at hL
    split_ifs at hL with h1
    · exact ha.2 vL vT hL hT
    · exact hb.2 vL vT hL hT

/-- Helper: `hwVal` of `.app2 (.carried site g r) (.var .tid) (.var (.iter d))` at `envAt env0 d t k`. -/
theorem carried_hwVal_eq {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (site g r d : Nat) (t k : ℤ) :
    (SymTerm.app2 (.carried site g r) (.var .tid) (.var (.iter d))).hwVal
      unspecified (envAt env0 d t k) M0 = env0 (.carriedHwAt site g r t k) := by
  have hne : Var.iter d ≠ Var.tid := by intro h; cases h
  have hneq1 : Var.carriedHwAt site g r t k ≠ Var.tid := by intro h; cases h
  have hneq2 : Var.carriedHwAt site g r t k ≠ Var.iter d := by intro h; cases h
  simp only [SymTerm.hwVal, envAt, ↓reduceIte, hne, hneq1, hneq2,
    Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond]
  cases env0 (.carriedHwAt site g r t k) <;> rfl

/-- Helper: `shiftVal` of `.app2 (.carried site g r) (.var .tid) (.var (.iter d))` at `envAt`. -/
theorem carried_shiftVal_eq {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ} (site g r d : Nat) (t k : ℤ) :
    shiftVal sites unspecified (envAt envS0 d t k) (envAt envHw0 d t k) M0
      (.app2 (.carried site g r) (.var .tid) (.var (.iter d))) = envS0 (.carriedAt site g r t k) := by
  have hne : Var.iter d ≠ Var.tid := by intro h; cases h
  have hneq1 : Var.carriedAt site g r t k ≠ Var.tid := by intro h; cases h
  have hneq2 : Var.carriedAt site g r t k ≠ Var.iter d := by intro h; cases h
  simp only [shiftVal, readExpShift, shiftEvalVal, envAt, ↓reduceIte, hne, hneq1, hneq2,
    Option.bind_eq_bind, Option.bind_some, Fn2.evalVal]

/-- Helper: `f.update.hwVal` at `envAt env0 f.depth t k` equals `env0 (.carriedHwAt ... t (k + 1))`. -/
theorem foldUpdate_hwVal_eq {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) {f : FoldSummary} (hf : f ∈ S.folds)
    (hth : f.thread = .var .tid) (t : ℤ) (k : ℕ)
    (hlt : ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n)
    (hfDepth : f.depth = 0 := by rfl) :
    f.update.hwVal unspecified (envAt env0 f.depth t k) M0 =
      env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (k + 1)) := by
  have h := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hlt).2
  simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h.symm

/-- O(1) induction for a `row_max` fold: proves `MaxHwOk ftz mBound` at every iteration `0 ≤ k ≤ trips`
AND exact hardware monotonicity `M_k ≤ M_{k+1}` for every `0 ≤ k < trips`. -/
theorem rule_maxFold {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    (hinit : ∀ t : ℤ, MaxHwOk ftz mBound unspecified (envAt env0 f.depth t 0) M0 f.init)
    (hstep : ∀ t k : ℤ, 0 ≤ k →
      (∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t k) M0) = some (.int n) → k < n) →
      MaxHwOk ftz mBound unspecified (envAt env0 f.depth t k) M0
        (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) →
      MaxDomHolds ftz mBound unspecified (envAt env0 f.depth t k) M0
        (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) f.update)
    (hfDepth : f.depth = 0 := by rfl) :
    (∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) ∧
    (∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vP vC : Val ℝ,
        env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vP →
        env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (k + 1)) = some vC →
        ∃ xP xC : ExtReal ℝ, FP.ofVal .fp32 vP = some xP ∧ FP.ofVal .fp32 vC = some xC ∧ xP ≤ xC) := by
  have hSelfHw : ∀ (t k : ℤ),
      (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))).hwVal
        unspecified (envAt env0 f.depth t k) M0 =
      env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) :=
    fun t k => carried_hwVal_eq f.site f.reg.1 f.reg.2 f.depth t k
  have hOkAll : ∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH := by
    intro t k
    induction k with
    | zero =>
      intro _ vH hv
      simp only [Nat.cast_zero] at hv
      have h0 := (hruns.2.2.1 f hf hth t).2.1
      simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at h0
      rw [h0] at hv
      exact hinit t vH hv
    | succ k ih =>
      intro hlt vH hv
      have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n :=
        hlt k (Nat.lt_succ_self k)
      have hPrev : MaxHwOk ftz mBound unspecified (envAt env0 f.depth t k) M0
          (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) := by
        intro vP hvP
        rw [hSelfHw] at hvP
        exact ih (fun j hj => hlt j (Nat.lt_trans hj (Nat.lt_succ_self k))) vP hvP
      have hDom := hstep t k (Nat.cast_nonneg k) hltK hPrev
      have hUpd := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hltK).2
      simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hUpd
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hUpd] at hv
      exact hDom.1 vH hv
  refine ⟨hOkAll, fun t k hle vP vC hP hC => ?_⟩
  have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n :=
    hle k le_rfl
  have hPrev : MaxHwOk ftz mBound unspecified (envAt env0 f.depth t k) M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) := by
    intro v hv
    rw [hSelfHw] at hv
    exact hOkAll t k (fun j hj => hle j (Nat.le_of_lt hj)) v hv
  have hDom := hstep t k (Nat.cast_nonneg k) hltK hPrev
  have hUpd := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hltK).2
  simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hUpd
  rw [hUpd] at hC
  obtain ⟨xP, xC, hofP, hofC, _, hlePhi⟩ := hDom.2 vP vC (by rw [hSelfHw]; exact hP) hC
  obtain ⟨xP2, hofP2, hokP⟩ := hPrev vP (by rw [hSelfHw]; exact hP)
  rw [hofP, Option.some.injEq] at hofP2; subst hofP2
  rw [hokP.phiExt_eq] at hlePhi
  exact ⟨xP, xC, hofP, hofC, hlePhi⟩

/-- When a fold's `init` and `update` are both shift-site nodes (so `shiftVal = hwVal`), its
carried value agrees bit-for-bit between `envS0` and `envHw0` at every valid iteration `k`. -/
theorem rule_maxFold_shiftEq {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    (hinitEq : ∀ t : ℤ,
      shiftVal S.shiftSites unspecified (envAt envS0 f.depth t 0) (envAt envHw0 f.depth t 0) M0 f.init =
      f.init.hwVal unspecified (envAt envHw0 f.depth t 0) M0)
    (hupdEq : ∀ (t : ℤ) (k : ℕ),
      (∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n) →
      shiftVal S.shiftSites unspecified (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) M0 f.update =
      f.update.hwVal unspecified (envAt envHw0 f.depth t k) M0)
    (hfDepth : f.depth = 0 := by rfl) :
    ∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) := by
  intro t k hlt
  have hS := hshRuns.2.2.2 f hf hth t
  have hH := hruns.2.2.1 f hf hth t
  simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hS hH
  cases k with
  | zero =>
    simp only [Nat.cast_zero]
    rw [hS.1, hH.2.1]
    exact hinitEq t
  | succ k =>
    have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n :=
      hlt k (Nat.lt_succ_self k)
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
        hS.2 k (Nat.cast_nonneg k) hltK,
        (hH.2.2 k (Nat.cast_nonneg k) hltK).2]
    exact hupdEq t k hltK

/-- Lift a hardware `MaxHwOk` term at a shift site `s ∈ sites` directly into `ShiftInfHolds`
with ZERO error (`rel = 0, abs = 0`), range `[-mBound, mBound]`, `negInf = true, posInf = false`. -/
theorem rule_shift_maxShiftSite {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {s : Nat} {a : SymTerm}
    (hs : sites.contains s = true)
    (ha : MaxHwOk ftz mBound unspecified envHw M0 a) :
    ShiftInfHolds sites
      ⟨some ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩, true, false⟩
      unspecified envS envHw M0 .fp32 (.app1 (.assumed s) a) := by
  refine ⟨fun e he => by injection he with heq; subst heq; simp, fun vE hvE => ?_⟩
  have hShEq : shiftVal sites unspecified envS envHw M0 (.app1 (.assumed s) a) =
      a.hwVal unspecified envHw M0 := by
    simp only [shiftVal, readExpShift_assumed_mem hs, shiftEvalVal, hs, ↓reduceIte]
  rw [hShEq] at hvE
  have hHwEq : (SymTerm.app1 (.assumed s) a).hwVal unspecified envHw M0 = some vE := by
    simp only [SymTerm.hwVal, hvE, Option.bind_eq_bind, Option.bind_some, Fn1.hwEvalWithInf,
      Fn1.hwEval, Fn1.evalVal, Fn1.isData, Fn1.eval, Option.orElse_some]
  obtain ⟨xH, hof, hok⟩ := ha vE hvE
  refine ⟨vE, hHwEq, ?_⟩
  rcases hok with rfl | ⟨r, rfl, hle, _⟩
  · exact Or.inl ⟨rfl, hof, hof⟩
  · obtain ⟨hL, hR⟩ := abs_le.mp hle
    exact Or.inr (Or.inr ⟨⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩, rfl, r, r,
      hof, hof, by simpa [Dy.toField_neg, Dy.toField_ofInt] using hL,
      by simpa [Dy.toField_ofInt] using hR, by simp⟩)

/-- Lift a `row_max` fold call `.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg` into `ShiftInfHolds`
with ZERO error (`rel = 0, abs = 0`), range `[-mBound, mBound]`, `negInf = true, posInf = false`. -/
theorem rule_shift_maxFoldCall {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hkNonneg : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hFoldOk : ∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH)
    (hFoldEq : ∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k)) :
    ShiftInfHolds S.shiftSites
      ⟨some ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩, true, false⟩
      unspecified envS envHw M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
  refine ⟨fun e he => by injection he with heq; subst heq; simp, fun vE hvE => ?_⟩
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkNoR hkNe] at hvk
  cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
  rename_i tv kv
  simp only [Fn2.evalVal] at hf
  rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kv) rfl] at hf
  obtain ⟨hkv0, hltTrips⟩ := hkNonneg kv hvk
  set kNat : ℕ := kv.toNat
  have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
  have hltNat : ∀ (j : ℕ), j < kNat → ∀ n,
      (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n :=
    fun j hj => hltTrips tv hvt j (by omega)
  rw [← hkEq, hFoldEq tv kNat hltNat] at hf
  obtain ⟨xH, hof, hok⟩ := hFoldOk tv kNat hltNat vE hf
  have hHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg).hwVal unspecified envHw M0 = some vE := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt, hwVal_eq_evalVal _ _ _ _ hkNoR, hvk,
      Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kNat) rfl]
    exact hf
  refine ⟨vE, hHw, ?_⟩
  rcases hok with rfl | ⟨r, rfl, hle, _⟩
  · exact Or.inl ⟨rfl, hof, hof⟩
  · obtain ⟨hL, hR⟩ := abs_le.mp hle
    exact Or.inr (Or.inr ⟨⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩, rfl, r, r,
      hof, hof, by simpa [Dy.toField_neg, Dy.toField_ofInt] using hL,
      by simpa [Dy.toField_ofInt] using hR, by simp⟩)

end MaxTrees

/-! ## 6. Global `ex2.approx` Error, Score Shift & Rescale Rules -/

section Ex2Rules

private theorem ulpRel_fp32_two_le_tight :
    ((ulpRel .fp32 2 : ℚ) : ℝ) ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
  have hq : ulpRel .fp32 2 ≤ (21 / 4 : ℚ) * (2 : ℚ) ^ (-24 : ℤ) := by
    norm_num [ulpRel, FloatFormat.fp32, FloatFormat.p]
  have h : ((ulpRel .fp32 2 : ℚ) : ℝ) ≤ (((21 / 4 : ℚ) * (2 : ℚ) ^ (-24 : ℤ) : ℚ) : ℝ) := Rat.cast_le.mpr hq
  push_cast at h; exact h

private theorem ulpRel_fp32_two_le_5001 :
    ((ulpRel .fp32 2 : ℚ) : ℝ) ≤ (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
  have hq : ulpRel .fp32 2 ≤ (5001 / 1000 : ℚ) * (2 : ℚ) ^ (-24 : ℤ) := by
    norm_num [ulpRel, FloatFormat.fp32, FloatFormat.p]
  have h : ((ulpRel .fp32 2 : ℚ) : ℝ) ≤ (((5001 / 1000 : ℚ) * (2 : ℚ) ^ (-24 : ℤ) : ℚ) : ℝ) := Rat.cast_le.mpr hq
  push_cast at h; exact h

/-- Exact second-order exponential perturbation bound: whenever `|t| ≤ tHi` and `tHi * (1 + rExp) ≤ rExp`
with `0 ≤ rExp`, `|exp t - 1| ≤ rExp`. -/
theorem abs_exp_sub_one_le_of_mul {t tHi rExp : ℝ}
    (hr0 : 0 ≤ rExp) (ht : |t| ≤ tHi) (hCheck : tHi * (1 + rExp) ≤ rExp) :
    |Real.exp t - 1| ≤ rExp := by
  have ht0 : 0 ≤ tHi := (abs_nonneg t).trans ht
  have htLeR : tHi ≤ rExp := by nlinarith
  have htLt1 : tHi < 1 := by
    by_contra h
    push Not at h
    have : 1 + rExp ≤ tHi * (1 + rExp) := by nlinarith
    linarith
  rw [abs_le]
  constructor
  · have h1 := Real.add_one_le_exp t
    have h2 : -tHi ≤ t := (abs_le.mp ht).1
    linarith
  · have h1 := Real.add_one_le_exp (-t)
    rw [Real.exp_neg] at h1
    have h2 : t ≤ tHi := (abs_le.mp ht).2
    have h3 : 1 - tHi ≤ (Real.exp t)⁻¹ := by linarith
    have hPos : 0 < Real.exp t := Real.exp_pos t
    have h4 : (1 - tHi) * Real.exp t ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h3 hPos.le
      rwa [inv_mul_cancel₀ hPos.ne'] at hm
    have h5 : (1 - tHi) * (1 + rExp) ≥ 1 := by nlinarith
    have h6 : (1 - tHi) * Real.exp t ≤ (1 - tHi) * (1 + rExp) := by linarith
    have h7 : Real.exp t ≤ 1 + rExp := le_of_mul_le_mul_left h6 (by linarith)
    linarith

/-- Tight global hardware `ex2.approx{.ftz}.f32` error bound across all `xEx ≤ 1` when
`|xHw - xEx| ≤ δ ≤ 1/16` and `tHi = (δ + 2^-126) * ln2Hi` satisfies `tHi * (1 + rExp) ≤ rExp`:
`|rHw - 2^{xEx}| ≤ (rExp + (23 / 4) · 2^-24) · 2^{xEx} + 2^-125`. -/
theorem ex2_approx_hw_le {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    (ftz : Bool) {xEx xHw δ rExp : ℝ}
    (hδ0 : 0 ≤ δ) (hδMax : δ ≤ 1 / 16) (hr0 : 0 ≤ rExp) (hrMax : rExp ≤ 1 / 16)
    (hExpChk : (δ + (2 : ℝ) ^ (-126 : ℤ)) * (6931471808 / 10000000000 : ℝ) * (1 + rExp) ≤ rExp)
    (hUpper : xEx ≤ 1) (hDiff : |xHw - xEx| ≤ δ) :
    ∃ rHw : ℝ,
      FP.fit .f32 { ftz := ftz, approx := true }
        ((unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 (flushVal .fp32 ftz xHw) : ℝ) : ExtReal ℝ) =
        some (rHw : ExtReal ℝ) ∧
      |rHw - Real.exp (xEx * Real.log 2)| ≤
        (rExp + (5001 / 1000 : ℝ) * (1 + rExp) * (2 : ℝ) ^ (-24 : ℤ)) * Real.exp (xEx * Real.log 2) +
        (2 : ℝ) ^ (-125 : ℤ) := by
  have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
  have hlog2Lt : Real.log 2 < (6931471808 / 10000000000 : ℝ) := ln2_lt
  have hflBound : |flushVal .fp32 ftz xHw - xHw| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]
    split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  set pFl : ℝ := flushVal .fp32 ftz xHw
  have hpFlDiff : |pFl - xEx| ≤ δ + (2 : ℝ) ^ (-126 : ℤ) := by
    have := abs_sub_le pFl xHw xEx; linarith
  have hpFlLe2 : pFl ≤ 2 := by
    have h1 : pFl - xEx ≤ δ + (2 : ℝ) ^ (-126 : ℤ) := (abs_le.mp hpFlDiff).2
    calc pFl = (pFl - xEx) + xEx := by ring
      _ ≤ (δ + (2 : ℝ) ^ (-126 : ℤ)) + 1 := add_le_add h1 hUpper
      _ ≤ (1 / 16 + (2 : ℝ) ^ (-126 : ℤ)) + 1 := add_le_add (add_le_add hδMax le_rfl) le_rfl
      _ ≤ 2 := by norm_num
  set ex2Fl : ℝ := Real.exp (pFl * Real.log 2)
  set ex2Ex : ℝ := Real.exp (xEx * Real.log 2)
  have hex2FlPos : 0 < ex2Fl := Real.exp_pos _
  have hex2ExPos : 0 < ex2Ex := Real.exp_pos _
  have hex2FlLe4 : ex2Fl ≤ 4 := by
    have hmul : pFl * Real.log 2 ≤ 2 * Real.log 2 := mul_le_mul_of_nonneg_right hpFlLe2 hlog2Pos.le
    calc ex2Fl ≤ Real.exp (2 * Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = Real.exp (Real.log ((2 : ℝ) ^ (2 : ℕ))) := by rw [Real.log_pow]; norm_num
      _ = 4 := by rw [Real.exp_log (by norm_num)]; norm_num
  set yApprox : ℝ := unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 pFl
  have hWithin : withinUlps .fp32 2 ex2Fl yApprox :=
    hisa.1 .ex2 { ftz := ftz, approx := true } .f32 pFl ex2Fl rfl
  have hyErr := abs_sub_le_of_withinUlps .fp32 (k := 2) (by norm_num)
    (by norm_num [FloatFormat.fp32, FloatFormat.p]) hWithin
  rw [abs_of_pos hex2FlPos] at hyErr
  have hyErr2 : |yApprox - ex2Fl| ≤ (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex2Fl + (2 : ℝ) ^ (-147 : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_right ulpRel_fp32_two_le_5001 hex2FlPos.le
    have habs2 := ulpAbs_fp32_two_le
    exact hyErr.trans (add_le_add hmul habs2)
  have hmaxF : (2 : ℝ) ^ (24 : ℤ) ≤ FloatFormat.fp32.maxFinite := by
    norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.bias]
  have hyApproxMax : |yApprox| ≤ FloatFormat.fp32.maxFinite := by
    have h1 := abs_sub_abs_le_abs_sub yApprox ex2Fl
    rw [abs_of_pos hex2FlPos] at h1
    have hmul : (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex2Fl ≤ (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * 4 :=
      mul_le_mul_of_nonneg_left hex2FlLe4 (by positivity)
    have hconst : (4 : ℝ) + (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * 4 + (2 : ℝ) ^ (-147 : ℤ) ≤ (2 : ℝ) ^ (24 : ℤ) := by norm_num
    linarith
  have hfitEq : FP.fit .f32 { ftz := ftz, approx := true } (yApprox : ExtReal ℝ) =
      FP.fit .f32 { ftz := ftz } (yApprox : ExtReal ℝ) :=
    congrFun (fit_eq_ftz_nearest (𝕜 := ℝ) .f32 (m := { ftz := ftz, approx := true }) (Or.inl rfl)) _
  obtain ⟨rHw, hrHw0⟩ := fit_some_of_abs_le .f32 ftz hyApproxMax
  have hrHw : FP.fit .f32 { ftz := ftz, approx := true } (yApprox : ExtReal ℝ) = some (rHw : ExtReal ℝ) := by
    rw [hfitEq]; exact hrHw0
  have hrFitErr := fit_exact_le .f32 ftz hyApproxMax hrHw0
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl] at hrFitErr
  have hflEtaLe : ((Dy.flushEta .fp32 ftz).toField : ℝ) ≤ (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ) := by
    rw [Dy.flushEta_toField]
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    rw [hemin, hp]
    split_ifs <;> norm_num
  have hrDiffFl : |rHw - ex2Fl| ≤ (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex2Fl + (2 : ℝ) ^ (-125 : ℤ) := by
    have htri := abs_sub_le rHw yApprox ex2Fl
    have hconst : (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ) + (2 : ℝ) ^ (-147 : ℤ) ≤ (2 : ℝ) ^ (-125 : ℤ) := by norm_num
    have hstep := htri.trans (add_le_add (hrFitErr.trans hflEtaLe) hyErr2)
    linarith only [hstep, hconst]
  set t : ℝ := (pFl - xEx) * Real.log 2
  have htAbs : |t| ≤ (δ + (2 : ℝ) ^ (-126 : ℤ)) * (6931471808 / 10000000000 : ℝ) := by
    rw [abs_mul, abs_of_pos hlog2Pos]
    exact mul_le_mul hpFlDiff hlog2Lt.le hlog2Pos.le (by positivity)
  have hexpDiff : |ex2Fl - ex2Ex| ≤ rExp * ex2Ex := by
    have heq : ex2Fl - ex2Ex = (Real.exp t - 1) * ex2Ex := by
      simp only [ex2Fl, ex2Ex, t]
      rw [sub_mul, one_mul, ← Real.exp_add]
      congr 1; ring
    rw [heq, abs_mul, abs_of_pos hex2ExPos]
    exact mul_le_mul_of_nonneg_right (abs_exp_sub_one_le_of_mul hr0 htAbs hExpChk) hex2ExPos.le
  have hFlLe : ex2Fl ≤ (1 + rExp) * ex2Ex := by
    have h1 := (abs_le.mp hexpDiff).2
    linarith
  have hPart1 : (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex2Fl ≤
      (5001 / 1000 : ℝ) * (1 + rExp) * (2 : ℝ) ^ (-24 : ℤ) * ex2Ex := by
    have h1 : (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex2Fl ≤
        (5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ((1 + rExp) * ex2Ex) :=
      mul_le_mul_of_nonneg_left hFlLe (by positivity)
    have _ := hrMax
    linarith only [h1]
  refine ⟨rHw, hrHw, ?_⟩
  have htri := abs_sub_le rHw ex2Fl ex2Ex
  calc |rHw - ex2Ex| ≤ |rHw - ex2Fl| + |ex2Fl - ex2Ex| := htri
    _ ≤ ((5001 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex2Fl + (2 : ℝ) ^ (-125 : ℤ)) + rExp * ex2Ex :=
        add_le_add hrDiffFl hexpDiff
    _ ≤ ((5001 / 1000 : ℝ) * (1 + rExp) * (2 : ℝ) ^ (-24 : ℤ) * ex2Ex + (2 : ℝ) ^ (-125 : ℤ)) + rExp * ex2Ex :=
        add_le_add (add_le_add hPart1 le_rfl) le_rfl
    _ = (rExp + (5001 / 1000 : ℝ) * (1 + rExp) * (2 : ℝ) ^ (-24 : ℤ)) * ex2Ex + (2 : ℝ) ^ (-125 : ℤ) := by ring

/-- Tail lemma for `ex2.approx{.ftz}.f32` when `xEx < -130`, `eRel ≤ 2^-16`, `eAbs ≤ 1/16`:
both `ex2(xHw)` and `ex2(xEx)` underflow below `2^-128`, so `|rHw - 2^{xEx}| ≤ 2^-124`. -/
private theorem ex2_approx_hw_tail {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    (ftz : Bool) {xEx xHw eRel eAbs : ℝ}
    (hRel0 : 0 ≤ eRel) (hRelMax : eRel ≤ (2 : ℝ) ^ (-16 : ℤ))
    (hAbsMax : eAbs ≤ 1 / 16) (hTail : xEx < -130)
    (hDiff : |xHw - xEx| ≤ eRel * |xEx| + eAbs) :
    ∃ rHw : ℝ,
      FP.fit .f32 { ftz := ftz, approx := true }
        ((unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 (flushVal .fp32 ftz xHw) : ℝ) : ExtReal ℝ) =
        some (rHw : ExtReal ℝ) ∧
      |rHw - Real.exp (xEx * Real.log 2)| ≤ (2 : ℝ) ^ (-124 : ℤ) := by
  have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
  have hflBound : |flushVal .fp32 ftz xHw - xHw| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]
    split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  set pFl : ℝ := flushVal .fp32 ftz xHw
  have hpFlNeg : pFl ≤ -129 := by
    have h1 := (abs_le.mp hDiff).2
    rw [abs_of_neg (by linarith : xEx < 0)] at h1
    have h1' : xHw ≤ (1 - eRel) * xEx + eAbs := by
      have : xEx + eRel * (-xEx) = (1 - eRel) * xEx := by ring
      linarith only [h1, this]
    have h2 : (1 - eRel) * xEx ≤ (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130) := by
      have hA : (1 - eRel) * xEx ≤ (1 - eRel) * (-130) := mul_le_mul_of_nonneg_left hTail.le (by norm_num at hRelMax ⊢; linarith)
      have hB : (1 - eRel) * (-130) ≤ (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130) := by linarith
      exact hA.trans hB
    have hfl := (abs_le.mp hflBound).2
    have hconst : (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130 : ℝ) + 1 / 16 + (2 : ℝ) ^ (-126 : ℤ) ≤ -129 := by norm_num
    have hstep : pFl ≤ (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130 : ℝ) + 1 / 16 + (2 : ℝ) ^ (-126 : ℤ) := by
      calc pFl = xHw + (pFl - xHw) := by ring
        _ ≤ ((1 - eRel) * xEx + eAbs) + (2 : ℝ) ^ (-126 : ℤ) := add_le_add h1' hfl
        _ ≤ ((1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130) + 1 / 16) + (2 : ℝ) ^ (-126 : ℤ) := add_le_add (add_le_add h2 hAbsMax) le_rfl
        _ = (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130 : ℝ) + 1 / 16 + (2 : ℝ) ^ (-126 : ℤ) := by ring
    exact hstep.trans hconst
  set ex2Fl : ℝ := Real.exp (pFl * Real.log 2)
  set ex2Ex : ℝ := Real.exp (xEx * Real.log 2)
  have hex2FlPos : 0 < ex2Fl := Real.exp_pos _
  have hex2ExPos : 0 < ex2Ex := Real.exp_pos _
  have hex2FlLe : ex2Fl ≤ (2 : ℝ) ^ (-129 : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right hpFlNeg hlog2Pos.le
    calc ex2Fl ≤ Real.exp ((-129 : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hm
      _ = Real.exp (Real.log ((2 : ℝ) ^ (-129 : ℤ))) := by rw [Real.log_zpow]; norm_num
      _ = (2 : ℝ) ^ (-129 : ℤ) := Real.exp_log (zpow_pos (by norm_num) _)
  have hex2ExLe : ex2Ex ≤ (2 : ℝ) ^ (-130 : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right hTail.le hlog2Pos.le
    calc ex2Ex ≤ Real.exp ((-130 : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hm
      _ = Real.exp (Real.log ((2 : ℝ) ^ (-130 : ℤ))) := by rw [Real.log_zpow]; norm_num
      _ = (2 : ℝ) ^ (-130 : ℤ) := Real.exp_log (zpow_pos (by norm_num) _)
  set yApprox : ℝ := unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 pFl
  have hWithin : withinUlps .fp32 2 ex2Fl yApprox :=
    hisa.1 .ex2 { ftz := ftz, approx := true } .f32 pFl ex2Fl rfl
  have hyErr := abs_sub_le_of_withinUlps .fp32 (k := 2) (by norm_num)
    (by norm_num [FloatFormat.fp32, FloatFormat.p]) hWithin
  rw [abs_of_pos hex2FlPos] at hyErr
  have hyErr2 : |yApprox - ex2Fl| ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex2Fl + (2 : ℝ) ^ (-147 : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_right ulpRel_fp32_two_le_tight hex2FlPos.le
    have habs2 := ulpAbs_fp32_two_le
    exact hyErr.trans (add_le_add hmul habs2)
  have hyApproxMax : |yApprox| ≤ FloatFormat.fp32.maxFinite := by
    have h1 := abs_sub_abs_le_abs_sub yApprox ex2Fl
    rw [abs_of_pos hex2FlPos] at h1
    have hm := mul_le_mul_of_nonneg_left hex2FlLe (by positivity : (0 : ℝ) ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ))
    have hc : (2 : ℝ) ^ (-129 : ℤ) + (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-147 : ℤ) ≤
        (2 : ℝ) ^ (24 : ℤ) := by norm_num
    have hmaxF : (2 : ℝ) ^ (24 : ℤ) ≤ FloatFormat.fp32.maxFinite := two_zpow_le_fp32_maxFinite (kPow := 24) (by decide)
    linarith
  have hfitEq : FP.fit .f32 { ftz := ftz, approx := true } (yApprox : ExtReal ℝ) =
      FP.fit .f32 { ftz := ftz } (yApprox : ExtReal ℝ) :=
    congrFun (fit_eq_ftz_nearest (𝕜 := ℝ) .f32 (m := { ftz := ftz, approx := true }) (Or.inl rfl)) _
  obtain ⟨rHw, hrHw0⟩ := fit_some_of_abs_le .f32 ftz hyApproxMax
  have hrHw : FP.fit .f32 { ftz := ftz, approx := true } (yApprox : ExtReal ℝ) = some (rHw : ExtReal ℝ) := by
    rw [hfitEq]; exact hrHw0
  have hrFitErr := fit_exact_le .f32 ftz hyApproxMax hrHw0
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl] at hrFitErr
  have hflEtaLe : ((Dy.flushEta .fp32 ftz).toField : ℝ) ≤ (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ) := by
    rw [Dy.flushEta_toField]
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    rw [hemin, hp]; split_ifs <;> norm_num
  refine ⟨rHw, hrHw, ?_⟩
  have ht1 := abs_sub_le rHw yApprox ex2Fl
  have ht2 := abs_sub_le rHw ex2Fl ex2Ex
  have ht3 := abs_sub ex2Fl ex2Ex
  rw [abs_of_pos hex2FlPos, abs_of_pos hex2ExPos] at ht3
  have hm := mul_le_mul_of_nonneg_left hex2FlLe (by positivity : (0 : ℝ) ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ))
  have hc : ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ)) +
      ((21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-147 : ℤ)) +
      ((2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-130 : ℤ)) ≤ (2 : ℝ) ^ (-124 : ℤ) := by norm_num
  have hStep : |rHw - ex2Ex| ≤ ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ)) +
      ((21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-147 : ℤ)) +
      ((2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-130 : ℤ)) := by
    have hA : |rHw - ex2Fl| ≤ ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ)) +
        ((21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-147 : ℤ)) :=
      ht1.trans (add_le_add (hrFitErr.trans hflEtaLe) (hyErr2.trans (add_le_add hm le_rfl)))
    have hB : |ex2Fl - ex2Ex| ≤ (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-130 : ℤ) :=
      ht3.trans (add_le_add hex2FlLe hex2ExLe)
    exact ht2.trans (add_le_add hA hB)
  exact hStep.trans hc

/-- Tight decidable upper bound on `ln 2` (`2977044473 * 2^-32 ≈ 0.693147180802 > ln 2`). -/
def dyLn2HiTight : Dy := ⟨2977044473, -32⟩

theorem ln2_le_dyLn2HiTight : (6931471808 / 10000000000 : ℝ) ≤ dyLn2HiTight.toField := by
  norm_num [dyLn2HiTight, Dy.toField]

/-- Decidable check for `rule_shift_ex2_bounded`: splits `xEx < -130` vs `-130 ≤ xEx ≤ 1`,
using `δ = e.rel * min(e.size, 130) + e.abs` and exact `tHi * (1 + rExp) ≤ rExp`. -/
def checkShiftEx2 (ieArg : InfDyEst) (out : DyEst) : Bool :=
  !ieArg.posInf && out.valid && out.lo.le Dy.zero && Dy.zero.le out.hi &&
  match ieArg.fin with
  | none => Dy.zero.le out.hi
  | some e =>
    let szCap := e.size.min (Dy.ofInt 130)
    let δ := (e.rel.mul szCap).add e.abs
    let rExp := out.rel.sub ((Dy.ofInt 23).mul (Dy.pow2 (-26)))
    let tHi := (δ.add (Dy.pow2 (-126))).mul dyLn2HiTight
    let hiVal := if e.hi.le Dy.zero then Dy.one
                 else if e.hi.le (Dy.pow2 (-4)) then Dy.one.add (((Dy.ofInt 3).mul (Dy.pow2 (-2))).mul e.hi)
                 else Dy.ofInt 2
    e.valid && e.hi.le Dy.one && e.rel.le (Dy.pow2 (-16)) && e.abs.le (Dy.pow2 (-4)) &&
    δ.le (Dy.pow2 (-4)) && rExp.nonneg && rExp.le (Dy.pow2 (-4)) &&
    (tHi.mul (Dy.one.add rExp)).le rExp &&
    (Dy.pow2 (-124)).le out.abs && hiVal.le out.hi

/-- Rule: `ex2.approx{.ftz}.f32(arg)` under shift-reading when `arg` satisfies `ShiftInfHolds`
with `posInf = false`, `hi ≤ 1`, and tight second-order relative error `t / (1 - t) + (23/4)·2^-24`
(splitting at `xEx < -130` so large negative scores don't inflate `sub` rounding error!). -/
theorem rule_shift_ex2_bounded {sites : List Nat} {unspecified : Unspecified ℝ}
    (hisa : unspecified.WithinIsa)
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {ftz : Bool} {arg : SymTerm} {ieArg : InfDyEst} {out : DyEst}
    (hnm : readsMath (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) = false)
    (hchk : checkShiftEx2 ieArg out = true)
    (harg : ShiftInfHolds sites ieArg unspecified envS envHw M0 .fp32 arg) :
    ShiftDyHolds sites out unspecified envS envHw M0 .fp32
      (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) := by
  simp only [checkShiftEx2, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨hNoPos, hOutValid⟩, hOutLo0⟩, hOutHi0⟩, hFinChk⟩ := hchk
  simp only [DyEst.valid, Bool.and_eq_true] at hOutValid
  have hOutRel0 : (0 : ℝ) ≤ out.rel.toField := Dy.nonneg_sound hOutValid.1.1
  have hOutAbs0 : (0 : ℝ) ≤ out.abs.toField := Dy.nonneg_sound hOutValid.1.2
  have hOutLo0' : out.lo.toField ≤ (0 : ℝ) := by simpa using Dy.le_sound (𝕜 := ℝ) hOutLo0
  have hOutHi0' : (0 : ℝ) ≤ out.hi.toField := by simpa using Dy.le_sound (𝕜 := ℝ) hOutHi0
  refine ⟨hOutRel0, hOutAbs0, fun vE hvE => ?_⟩
  obtain ⟨va, hva, hf⟩ := shiftVal_app1_some hnm rfl hvE
  obtain ⟨vaH, haHw, hcase⟩ := harg.2 va hva
  rcases hcase with ⟨_, hofE, hofH⟩ | ⟨hPos, _, _⟩ | ⟨e, heFin, xE, xH, hofE, hofH, hxLo, hxHi, hxErr⟩
  · rw [evalVal_fun1_exact M0 .ex2 { ftz := ftz, approx := true } .f32 va,
      exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofE, Option.bind_some] at hf
    simp only [FP.un, Option.map_some, Option.some.injEq] at hf; subst hf
    have hHw : (SymTerm.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg).hwVal
        unspecified envHw M0 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
      simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
      apply fn1_hwEvalWithInf_of_some
      simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
        elem_of_ofVal (ty := .f32) rfl hofH, Option.bind_eq_bind, Option.bind_some, FP.flushIn, ExtReal.toReal?_bot,
        FP.un, Option.pure_def, approxLane, ExtReal.toReal?_coe, Option.map_some]
      have hfit0 : FP.fit (𝕜 := ℝ) .f32 { ftz := ftz, approx := true } ((0 : ℝ) : ExtReal ℝ) =
          some ((0 : ℝ) : ExtReal ℝ) := by
        unfold FP.fit; dsimp only
        simp only [ExtReal.toReal?_coe, FTy.fmt]
        rw [if_pos (Or.inl ⟨Or.inl trivial, by simp only [abs_zero, FP.halfSubnormal]; positivity⟩)]
      rw [hfit0]; rfl
    exact ⟨0, 0, .num .fp32 ((0 : ℝ) : ExtReal ℝ), hHw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
      hOutLo0', hOutHi0', by rw [sub_self, abs_zero]; positivity⟩
  · exact Bool.noConfusion (hNoPos.symm.trans hPos)
  · rw [heFin] at hFinChk
    simp only [Bool.and_eq_true, DyEst.valid] at hFinChk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hERel0, hEAbs0⟩, _⟩, hEHi1⟩, hERel16⟩, hEAbs4⟩, hδLe⟩, hrExp0⟩, hrExpMax⟩, hExpChk⟩, hAbsLe⟩, hHiLe⟩ := hFinChk
    have hERel0' : (0 : ℝ) ≤ e.rel.toField := Dy.nonneg_sound hERel0
    have hEAbs0' : (0 : ℝ) ≤ e.abs.toField := Dy.nonneg_sound hEAbs0
    have hERel16' : (e.rel.toField : ℝ) ≤ (2 : ℝ) ^ (-16 : ℤ) := by simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hERel16
    have hEAbs4' : (e.abs.toField : ℝ) ≤ 1 / 16 := by
      have := Dy.le_sound (𝕜 := ℝ) hEAbs4; norm_num [Dy.toField_pow2] at this ⊢; linarith
    have hxLe1 : xE ≤ 1 := hxHi.trans (by simpa using Dy.le_sound (𝕜 := ℝ) hEHi1)
    have hAbsBnd : (2 : ℝ) ^ (-124 : ℤ) ≤ out.abs.toField := by
      simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hAbsLe
    set yEx : ℝ := Real.exp (xE * Real.log 2)
    have hyExPos : 0 < yEx := Real.exp_pos _
    have hyExHi : yEx ≤ out.hi.toField := by
      have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
      have hlog2Lt : Real.log 2 < (6931471808 / 10000000000 : ℝ) := ln2_lt
      have hHiBnd : yEx ≤ (if e.hi.le Dy.zero then Dy.one
                 else if e.hi.le (Dy.pow2 (-4)) then Dy.one.add (((Dy.ofInt 3).mul (Dy.pow2 (-2))).mul e.hi)
                 else Dy.ofInt 2).toField := by
        split_ifs with h0 h16
        · have hle0 : xE ≤ 0 := hxHi.trans (by simpa using Dy.le_sound (𝕜 := ℝ) h0)
          have hmul : xE * Real.log 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 hlog2Pos.le
          simpa [yEx] using Real.exp_le_one_iff.mpr hmul
        · have hle16 : (e.hi.toField : ℝ) ≤ 1 / 16 := by
            have := Dy.le_sound (𝕜 := ℝ) h16; norm_num [Dy.toField_pow2] at this ⊢; linarith
          rcases le_or_gt (e.hi.toField : ℝ) 0 with hE0 | hgt0
          · exfalso
            have hm0 : e.hi.m ≤ 0 := by
              have h2 : (0 : ℝ) < (2 : ℝ) ^ e.hi.e := zpow_pos (by norm_num) _
              have h1 : (e.hi.m : ℝ) * (2 : ℝ) ^ e.hi.e ≤ 0 := hE0
              exact_mod_cast nonpos_of_mul_nonpos_left h1 h2
            exact h0 (by unfold Dy.le Dy.zero; by_cases h : e.hi.m = 0 <;> simp [h, hm0])
          · have hmul : xE * Real.log 2 ≤ e.hi.toField * Real.log 2 := mul_le_mul_of_nonneg_right hxHi hlog2Pos.le
            have ht : |e.hi.toField * Real.log 2| ≤ 1 / 16 := by
              rw [abs_of_pos (mul_pos hgt0 hlog2Pos)]
              have : e.hi.toField * Real.log 2 ≤ (1 / 16 : ℝ) * (6931471808 / 10000000000 : ℝ) :=
                mul_le_mul hle16 hlog2Lt.le hlog2Pos.le (by norm_num)
              linarith [show (1 / 16 : ℝ) * (6931471808 / 10000000000 : ℝ) ≤ 1 / 16 by norm_num]
            have hexp1 := (abs_le.mp (abs_exp_sub_one_le_tight ht)).2
            rw [abs_of_pos (mul_pos hgt0 hlog2Pos)] at hexp1
            have hStep : Real.exp (e.hi.toField * Real.log 2) ≤ 1 + (3 / 4 : ℝ) * e.hi.toField := by
              have : (17 / 16 : ℝ) * (e.hi.toField * Real.log 2) ≤ (3 / 4 : ℝ) * e.hi.toField := by nlinarith
              linarith
            have hleExp : yEx ≤ Real.exp (e.hi.toField * Real.log 2) := Real.exp_le_exp.mpr hmul
            have hRhs : (Dy.one.add (((Dy.ofInt 3).mul (Dy.pow2 (-2))).mul e.hi)).toField =
                (1 : ℝ) + (3 / 4 : ℝ) * e.hi.toField := by
              simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2]
              norm_num
            rw [hRhs]; linarith
        · have hmul : xE * Real.log 2 ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hxLe1 hlog2Pos.le
          have : yEx ≤ 2 := (Real.exp_le_exp.mpr hmul).trans (by rw [one_mul, Real.exp_log (by norm_num)])
          simpa [Dy.toField_ofInt] using this
      exact hHiBnd.trans (Dy.le_sound hHiLe)
    rw [evalVal_fun1_exact M0 .ex2 { ftz := ftz, approx := true } .f32 va,
      exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofE, Option.bind_some] at hf
    simp only [FP.un, Option.map_some, Option.some.injEq] at hf
    rw [show Spec.Transcendental.exp (xE * Spec.Transcendental.log 2) = Real.exp (xE * Real.log 2) from rfl] at hf
    subst hf
    have hWrapHw : ∀ rHw : ℝ,
        FP.fit .f32 { ftz := ftz, approx := true }
          ((unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 (flushVal .fp32 ftz xH) : ℝ) : ExtReal ℝ) =
          some (rHw : ExtReal ℝ) →
        (SymTerm.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg).hwVal
          unspecified envHw M0 = some (.num .fp32 (rHw : ExtReal ℝ)) := by
      intro rHw hrHw
      simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
      apply fn1_hwEvalWithInf_of_some
      simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
        elem_of_ofVal (ty := .f32) rfl hofH, Option.bind_eq_bind, Option.bind_some, flushIn_coe,
        show FTy.f32.fmt = FloatFormat.fp32 from rfl, FP.un, Option.pure_def, approxLane,
        ExtReal.toReal?_coe, hrHw, Option.map_some]
    rcases lt_or_ge xE (-130) with hTail | hBody
    · obtain ⟨rHw, hrHw, hrErr⟩ := ex2_approx_hw_tail hisa ftz hERel0' hERel16' hEAbs4' hTail hxErr
      refine ⟨yEx, rHw, .num .fp32 (rHw : ExtReal ℝ), hWrapHw rHw hrHw,
        by simp [FTy.fmt, FP.ofVal, yEx], by simp [FP.ofVal], hOutLo0'.trans hyExPos.le, hyExHi, ?_⟩
      rw [abs_of_pos hyExPos]
      have hpos : 0 ≤ out.rel.toField * yEx := mul_nonneg hOutRel0 hyExPos.le
      linarith
    · set δ : ℝ := e.rel.toField * min e.size.toField 130 + e.abs.toField
      set rExpR : ℝ := out.rel.toField - (23 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)
      have hSzCap0 : (0 : ℝ) ≤ min e.size.toField 130 := by
        have : (0 : ℝ) ≤ e.size.toField := by unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
        exact le_min this (by norm_num)
      have hδ0 : 0 ≤ δ := by positivity
      have hδMax : δ ≤ 1 / 16 := by
        have := Dy.le_sound (𝕜 := ℝ) hδLe
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_min, Dy.toField_ofInt, Dy.toField_pow2] at this
        norm_num at this ⊢; dsimp only [δ]; linarith
      have hrExpEq : ((out.rel.sub ((Dy.ofInt 23).mul (Dy.pow2 (-26)))).toField : ℝ) = rExpR := by
        simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, rExpR]
        norm_num
      have hr0 : 0 ≤ rExpR := by rw [← hrExpEq]; exact Dy.nonneg_sound hrExp0
      have hrMax : rExpR ≤ 1 / 16 := by
        have := Dy.le_sound (𝕜 := ℝ) hrExpMax
        rw [hrExpEq, Dy.toField_pow2] at this; norm_num at this ⊢; linarith
      have hExpChk' : (δ + (2 : ℝ) ^ (-126 : ℤ)) * (6931471808 / 10000000000 : ℝ) * (1 + rExpR) ≤ rExpR := by
        have h1 := Dy.le_sound (𝕜 := ℝ) hExpChk
        simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_min, Dy.toField_ofInt,
          Dy.toField_pow2, hrExpEq] at h1
        have h2 : (δ + (2 : ℝ) ^ (-126 : ℤ)) * (6931471808 / 10000000000 : ℝ) ≤
            (δ + (2 : ℝ) ^ (-126 : ℤ)) * dyLn2HiTight.toField :=
          mul_le_mul_of_nonneg_left ln2_le_dyLn2HiTight (by positivity)
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 1 + rExpR)
        dsimp only [δ] at h3; norm_num at h1 h3 ⊢; linarith
      have hxAbsLe : |xE| ≤ min e.size.toField 130 := by
        exact le_min (DyEst.abs_le_size hxLo hxHi) (abs_le.mpr ⟨hBody, by linarith⟩)
      have hxDiff : |xH - xE| ≤ δ := by
        have hmul := mul_le_mul_of_nonneg_left hxAbsLe hERel0'
        dsimp only [δ]; linarith
      obtain ⟨rHw, hrHw, hrErr⟩ := ex2_approx_hw_le hisa ftz hδ0 hδMax hr0 hrMax hExpChk' hxLe1 hxDiff
      refine ⟨yEx, rHw, .num .fp32 (rHw : ExtReal ℝ), hWrapHw rHw hrHw,
        by simp [FTy.fmt, FP.ofVal, yEx], by simp [FP.ofVal], hOutLo0'.trans hyExPos.le, hyExHi, ?_⟩
      rw [abs_of_pos hyExPos]
      have h125 : (2 : ℝ) ^ (-125 : ℤ) ≤ out.abs.toField := le_trans (by norm_num) hAbsBnd
      have hUlpLe : (5001 / 1000 : ℝ) * (1 + rExpR) ≤ 23 / 4 := by linarith
      have hRelLe : rExpR + (5001 / 1000 : ℝ) * (1 + rExpR) * (2 : ℝ) ^ (-24 : ℤ) ≤ out.rel.toField := by
        have hm := mul_le_mul_of_nonneg_right hUlpLe (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
        have hSumR : rExpR + (23 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) = out.rel.toField := by dsimp only [rExpR]; ring
        linarith only [hm, hSumR]
      have hmExp := mul_le_mul_of_nonneg_right hRelLe hyExPos.le
      exact hrErr.trans (add_le_add hmExp h125)

/-- Rule: `selp (fsetp cmp uo .f32 false (assumed s) (-inf)) a b` where `s ∈ sites` is a shift site
and `M = assumed s` has `MaxHwOk` (exact and hardware readings of `M` agree bit-for-bit).
Proves `ShiftDyHolds` for FA-2's `max == -inf ? 0 : max * scale` (always finite!). -/
theorem rule_shift_selpNegInfShift {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {s : Nat} {mInner cTerm a b : SymTerm} {cmp : Cmp} {uo : Bool} {out : DyEst}
    (hs : sites.contains s = true)
    (hcEq : cTerm = .app2 (.fsetp cmp uo .f32 false) (.app1 (.assumed s) mInner) (.const 4286578688))
    (hcmp : cmp = .eq ∨ cmp = .ne)
    (hm : MaxHwOk ftz mBound unspecified envHw M0 mInner)
    (hOut0 : (0 : ℝ) ≤ out.rel.toField ∧ (0 : ℝ) ≤ out.abs.toField)
    (hBotBranch : ∀ vM, mInner.hwVal unspecified envHw M0 = some vM → FP.ofVal .fp32 vM = some ⊥ →
      ShiftDyHolds sites out unspecified envS envHw M0 .fp32 (if cmp == .eq then a else b))
    (hFinBranch : ∀ vM (r : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (r : ExtReal ℝ) → |r| ≤ (mBound : ℝ) →
      ShiftDyHolds sites out unspecified envS envHw M0 .fp32 (if cmp == .eq then b else a)) :
    ShiftDyHolds sites out unspecified envS envHw M0 .fp32 (.app3 .selp cTerm a b) := by
  subst hcEq
  refine ⟨hOut0.1, hOut0.2, fun vE hvE => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvE
  have hShM : shiftVal sites unspecified envS envHw M0 (.app1 (.assumed s) mInner) =
      mInner.hwVal unspecified envHw M0 := by
    simp only [shiftVal, readExpShift_assumed_mem hs, shiftEvalVal, hs, ↓reduceIte]
  have hHwM : (SymTerm.app1 (.assumed s) mInner).hwVal unspecified envHw M0 =
      mInner.hwVal unspecified envHw M0 := by
    simp only [SymTerm.hwVal, Option.bind_eq_bind]
    cases h : mInner.hwVal unspecified envHw M0 with
    | none => rfl
    | some v => simp [Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal, Fn1.isData, Fn1.eval]
  obtain ⟨vm, vinf, hvm, hvinf, hf⟩ := shiftVal_app2_some rfl hcv
  rw [hShM] at hvm
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvinf; subst hvinf
  obtain ⟨xm, hofM, hokM⟩ := hm vm hvm
  rw [evalVal_fsetp_f32 envS M0 cmp uo hofM ofVal_fp32_negInf, Option.some.injEq] at hf; subst hf
  have hcvHw : (SymTerm.app2 (.fsetp cmp uo .f32 false) (.app1 (.assumed s) mInner) (.const 4286578688)).hwVal
      unspecified envHw M0 = some (.int (if cmp.eval xm ⊥ then 1 else 0)) := by
    conv_lhs => unfold SymTerm.hwVal
    rw [hHwM, hvm]
    simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    exact evalVal_fsetp_f32 envHw M0 cmp uo hofM ofVal_fp32_negInf
  have hSelpHw : ∀ t, (if (Val.int (if cmp.eval xm ⊥ then 1 else 0) : Val ℝ) = .int 1 then a else b) = t →
      ∀ vH, t.hwVal unspecified envHw M0 = some vH →
      (SymTerm.app3 .selp (.app2 (.fsetp cmp uo .f32 false) (.app1 (.assumed s) mInner) (.const 4286578688)) a b).hwVal
        unspecified envHw M0 = some vH := by
    intro t ht vH hvH
    rw [SymTerm.hwVal, hcvHw]
    simp only [Option.bind_eq_bind, Option.bind_some]
    split_ifs at ht ⊢ <;> (subst ht; exact hvH)
  rcases hokM with rfl | ⟨r, rfl, hle, _⟩
  · rcases hcmp with rfl | rfl
    · have hEval : Cmp.eval .eq (⊥ : ExtReal ℝ) ⊥ = true := rfl
      simp only [hEval, ↓reduceIte] at hbr
      have hBr := hBotBranch vm hvm hofM
      simp only [beq_self_eq_true, ↓reduceIte] at hBr
      obtain ⟨ex, hw, vH, hhw, rest⟩ := hBr.2.2 vE hbr
      exact ⟨ex, hw, vH, hSelpHw a (by simp [hEval]) vH hhw, rest⟩
    · have hEval : Cmp.eval .ne (⊥ : ExtReal ℝ) ⊥ = false := rfl
      simp only [hEval, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hbr
      have hBr := hBotBranch vm hvm hofM
      rw [show (Cmp.ne == Cmp.eq) = false from rfl] at hBr
      simp only [Bool.false_eq_true, ↓reduceIte] at hBr
      obtain ⟨ex, hw, vH, hhw, rest⟩ := hBr.2.2 vE hbr
      exact ⟨ex, hw, vH, hSelpHw b (by simp [hEval]) vH hhw, rest⟩
  · have hne : (r : ExtReal ℝ) ≠ ⊥ := WithBot.coe_ne_bot
    rcases hcmp with rfl | rfl
    · have hEval : Cmp.eval .eq (r : ExtReal ℝ) ⊥ = false := by simp [Cmp.eval, hne]
      simp only [hEval, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hbr
      have hBr := hFinBranch vm r hvm hofM hle
      simp only [beq_self_eq_true, ↓reduceIte] at hBr
      obtain ⟨ex, hw, vH, hhw, rest⟩ := hBr.2.2 vE hbr
      exact ⟨ex, hw, vH, hSelpHw b (by simp [hEval]) vH hhw, rest⟩
    · have hEval : Cmp.eval .ne (r : ExtReal ℝ) ⊥ = true := by simp [Cmp.eval, hne]
      simp only [hEval, ↓reduceIte] at hbr
      have hBr := hFinBranch vm r hvm hofM hle
      rw [show (Cmp.ne == Cmp.eq) = false from rfl] at hBr
      simp only [Bool.false_eq_true, ↓reduceIte] at hBr
      obtain ⟨ex, hw, vH, hhw, rest⟩ := hBr.2.2 vE hbr
      exact ⟨ex, hw, vH, hSelpHw a (by simp [hEval]) vH hhw, rest⟩

/-- Helper for FA-2's `mScaled = selp (fsetp .eq uo .f32 false (assumed s mInner) (-inf)) 0 (mul c m)`
(with `comm = false` for `mul m c` and `comm = true` for `mul c m`): produces `ShiftDyHolds eMS`,
the exact-value bridge `hMSVal`, and the existence bridge `hmSome` in ONE call! -/
theorem rule_shift_selpNegInfMul {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {s : Nat} {uo comm : Bool} {mInner cTerm : SymTerm} {eC eMS : DyEst}
    (hs : sites.contains s = true)
    (hm : MaxHwOk ftz mBound unspecified envHw M0 mInner)
    (hC : ShiftDyHolds sites eC unspecified envS envHw M0 .fp32 cTerm)
    (hnmMul : readsMath (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app1 (.assumed s) mInner)
                         else .app2 (.fbin .mul { ftz := ftz } .f32) (.app1 (.assumed s) mInner) cTerm) = false)
    (hChkZero : checkConst .fp32 0 eMS = true)
    (hChkMul : checkFbinArith .fp32 .mul ftz false
      (if comm then eC else ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩)
      (if comm then ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩ else eC) eMS = true) :
    let mScaled := SymTerm.app3 .selp
      (.app2 (.fsetp .eq uo .f32 false) (.app1 (.assumed s) mInner) (.const 4286578688))
      (.const 0)
      (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app1 (.assumed s) mInner)
       else .app2 (.fbin .mul { ftz := ftz } .f32) (.app1 (.assumed s) mInner) cTerm)
    ShiftDyHolds sites eMS unspecified envS envHw M0 .fp32 mScaled ∧
    (∀ vM (xm : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (xm : ExtReal ℝ) →
      ∀ vC (c : ℝ), shiftVal sites unspecified envS envHw M0 cTerm = some vC →
        FP.ofVal .fp32 vC = some (c : ExtReal ℝ) →
        ∀ vMS, shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
          FP.ofVal .fp32 vMS = some ((xm * c : ℝ) : ExtReal ℝ)) ∧
    (∀ (vS vMS : Val ℝ), vS = vS → shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
      ∃ vM, mInner.hwVal unspecified envHw M0 = some vM) := by
  intro mScaled
  have hZero := rule_shift_const (sites := sites) (unspecified := unspecified)
    (envS := envS) (envHw := envHw) (M0 := M0) hChkZero
  have hShM : shiftVal sites unspecified envS envHw M0 (.app1 (.assumed s) mInner) =
      mInner.hwVal unspecified envHw M0 := by
    simp only [shiftVal, readExpShift_assumed_mem hs, shiftEvalVal, hs, ↓reduceIte]
  have hHwM : (SymTerm.app1 (.assumed s) mInner).hwVal unspecified envHw M0 =
      mInner.hwVal unspecified envHw M0 := by
    simp only [SymTerm.hwVal, Option.bind_eq_bind]
    cases h : mInner.hwVal unspecified envHw M0 with
    | none => rfl
    | some v => simp [Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal, Fn1.isData, Fn1.eval]
  refine ⟨?_, ?_, ?_⟩
  · refine rule_shift_selpNegInfShift hs rfl (Or.inl rfl) hm ⟨hZero.1, hZero.2.1⟩
      (fun _ _ _ => hZero) (fun vM r hvM hofM hle => ?_)
    have hMFin : ShiftDyHolds sites ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩
        unspecified envS envHw M0 .fp32 (.app1 (.assumed s) mInner) := by
      refine ⟨by simp, by simp, fun vE hvE => ?_⟩
      rw [hShM, hvM, Option.some.injEq] at hvE; subst hvE
      obtain ⟨hL, hR⟩ := abs_le.mp hle
      exact ⟨r, r, vM, by rw [hHwM, hvM], hofM, hofM,
        by simpa [Dy.toField_neg, Dy.toField_ofInt] using hL,
        by simpa [Dy.toField_ofInt] using hR, by simp⟩
    cases comm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hnmMul hChkMul ⊢
      exact rule_shift_fbinArith rfl rfl rfl hnmMul (fun h => by cases h) hChkMul hMFin hC
    | true =>
      simp only [↓reduceIte] at hnmMul hChkMul ⊢
      exact rule_shift_fbinArith rfl rfl rfl hnmMul (fun h => by cases h) hChkMul hC hMFin
  · intro vM xm hvM hofM vC c hvC hofC vMS hvMS
    obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvMS
    obtain ⟨vm', vinf, hvm', hvinf, hf⟩ := shiftVal_app2_some rfl hcv
    rw [hShM, hvM, Option.some.injEq] at hvm'; subst hvm'
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvinf; subst hvinf
    rw [evalVal_fsetp_f32 envS M0 .eq uo hofM ofVal_fp32_negInf, Option.some.injEq] at hf; subst hf
    have hne : (xm : ExtReal ℝ) ≠ ⊥ := WithBot.coe_ne_bot
    simp only [Cmp.eval, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hbr
    cases comm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hnmMul hbr
      obtain ⟨va, vb, hva, hvb, hfm⟩ := shiftVal_app2_some hnmMul hbr
      rw [hShM, hvM, Option.some.injEq] at hva; subst hva
      rw [hvC, Option.some.injEq] at hvb; subst hvb
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vM vC, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofM, elem_of_ofVal (ty := .f32) rfl hofC,
        Option.bind_some, Option.bind_some] at hfm
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfm; subst hfm
      simp [FTy.fmt, FP.ofVal]
    | true =>
      simp only [↓reduceIte] at hnmMul hbr
      obtain ⟨va, vb, hva, hvb, hfm⟩ := shiftVal_app2_some hnmMul hbr
      rw [hvC, Option.some.injEq] at hva; subst hva
      rw [hShM, hvM, Option.some.injEq] at hvb; subst hvb
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC vM, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofC, elem_of_ofVal (ty := .f32) rfl hofM,
        Option.bind_some, Option.bind_some] at hfm
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfm; subst hfm
      rw [mul_comm c xm]; simp [FTy.fmt, FP.ofVal]
  · intro _ vMS _ hvMS
    obtain ⟨cv, hcv, _⟩ := shiftVal_selp_some hvMS
    obtain ⟨vM, _, hvM, _, _⟩ := shiftVal_app2_some rfl hcv
    rw [hShM] at hvM
    exact ⟨vM, hvM⟩

/-- Helper for Hopper's `mScaled = mul(c, selp (fsetp .eq uo .f32 false (assumed s mInner) (-inf)) 0 (assumed s mInner))`
(or commuted when `comm = false`): produces `ShiftDyHolds eMS`, the exact-value bridge `hMSVal`,
and the existence bridge `hmSome` in ONE call! -/
theorem rule_shift_mulSelpNegInf {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {s : Nat} {uo comm : Bool} {mInner cTerm : SymTerm} {eC eMS : DyEst}
    (hs : sites.contains s = true)
    (hm : MaxHwOk ftz mBound unspecified envHw M0 mInner)
    (hC : ShiftDyHolds sites eC unspecified envS envHw M0 .fp32 cTerm)
    (hnmMul : readsMath
      (let mSel := SymTerm.app3 .selp
          (.app2 (.fsetp .eq uo .f32 false) (.app1 (.assumed s) mInner) (.const 4286578688))
          (.const 0) (.app1 (.assumed s) mInner)
       if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm mSel
       else .app2 (.fbin .mul { ftz := ftz } .f32) mSel cTerm) = false)
    (hChkMul : checkFbinArith .fp32 .mul ftz false
      (if comm then eC else ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩)
      (if comm then ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩ else eC) eMS = true) :
    let mSel := SymTerm.app3 .selp
      (.app2 (.fsetp .eq uo .f32 false) (.app1 (.assumed s) mInner) (.const 4286578688))
      (.const 0) (.app1 (.assumed s) mInner)
    let mScaled := if comm then SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) cTerm mSel
                   else SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) mSel cTerm
    ShiftDyHolds sites eMS unspecified envS envHw M0 .fp32 mScaled ∧
    (∀ vM (xm : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (xm : ExtReal ℝ) →
      ∀ vC (c : ℝ), shiftVal sites unspecified envS envHw M0 cTerm = some vC →
        FP.ofVal .fp32 vC = some (c : ExtReal ℝ) →
        ∀ vMS, shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
          FP.ofVal .fp32 vMS = some ((xm * c : ℝ) : ExtReal ℝ)) ∧
    (∀ (vS vMS : Val ℝ), vS = vS → shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
      ∃ vM, mInner.hwVal unspecified envHw M0 = some vM) := by
  intro mSel mScaled
  have hShM : shiftVal sites unspecified envS envHw M0 (.app1 (.assumed s) mInner) =
      mInner.hwVal unspecified envHw M0 := by
    simp only [shiftVal, readExpShift_assumed_mem hs, shiftEvalVal, hs, ↓reduceIte]
  have hHwM : (SymTerm.app1 (.assumed s) mInner).hwVal unspecified envHw M0 =
      mInner.hwVal unspecified envHw M0 := by
    simp only [SymTerm.hwVal, Option.bind_eq_bind]
    cases h : mInner.hwVal unspecified envHw M0 with
    | none => rfl
    | some v => simp [Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal, Fn1.isData, Fn1.eval]
  set eM : DyEst := ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩
  have hZeroM : ShiftDyHolds sites eM unspecified envS envHw M0 .fp32 (.const 0) := by
    refine ⟨by simp [eM], by simp [eM], fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE; subst hvE
    have h0 : FP.ofVal (𝕜 := ℝ) .fp32 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := ofVal_fp32_zero
    exact ⟨0, 0, .int 0, rfl, h0, h0,
      by simp [eM, Dy.toField_neg, Dy.toField_ofInt],
      by simp [eM, Dy.toField_ofInt], by simp [eM]⟩
  have hSelHolds : ShiftDyHolds sites eM unspecified envS envHw M0 .fp32 mSel := by
    refine rule_shift_selpNegInfShift hs rfl (Or.inl rfl) hm ⟨by simp [eM], by simp [eM]⟩
      (fun _ _ _ => hZeroM) (fun vM r hvM hofM hle => ?_)
    refine ⟨by simp [eM], by simp [eM], fun vE hvE => ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte] at hvE ⊢
    rw [hShM, hvM, Option.some.injEq] at hvE; subst hvE
    obtain ⟨hL, hR⟩ := abs_le.mp hle
    exact ⟨r, r, vM, by rw [hHwM, hvM], hofM, hofM,
      by simpa [eM, Dy.toField_neg, Dy.toField_ofInt] using hL,
      by simpa [eM, Dy.toField_ofInt] using hR, by simp [eM]⟩
  refine ⟨?_, ?_, ?_⟩
  · cases comm with
    | false =>
      simp only [mScaled, Bool.false_eq_true, ↓reduceIte] at hnmMul hChkMul ⊢
      exact rule_shift_fbinArith rfl rfl rfl hnmMul (fun h => by cases h) hChkMul hSelHolds hC
    | true =>
      simp only [mScaled, ↓reduceIte] at hnmMul hChkMul ⊢
      exact rule_shift_fbinArith rfl rfl rfl hnmMul (fun h => by cases h) hChkMul hC hSelHolds
  · intro vM xm hvM hofM vC c hvC hofC vMS hvMS
    have hSelVal : ∀ vSel, shiftVal sites unspecified envS envHw M0 mSel = some vSel →
        FP.ofVal .fp32 vSel = some (xm : ExtReal ℝ) := by
      intro vSel hvSel
      obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvSel
      obtain ⟨vm', vinf, hvm', hvinf, hf⟩ := shiftVal_app2_some rfl hcv
      rw [hShM, hvM, Option.some.injEq] at hvm'; subst hvm'
      simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvinf; subst hvinf
      rw [evalVal_fsetp_f32 envS M0 .eq uo hofM ofVal_fp32_negInf, Option.some.injEq] at hf; subst hf
      have hne : (xm : ExtReal ℝ) ≠ ⊥ := WithBot.coe_ne_bot
      simp only [Cmp.eval, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hbr
      rw [hShM, hvM, Option.some.injEq] at hbr; subst hbr; exact hofM
    cases comm with
    | false =>
      simp only [mScaled, Bool.false_eq_true, ↓reduceIte] at hnmMul hvMS
      obtain ⟨vSel, vC', hvSel, hvC', hfm⟩ := shiftVal_app2_some hnmMul hvMS
      rw [hvC, Option.some.injEq] at hvC'; subst hvC'
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vSel vC, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl (hSelVal vSel hvSel), elem_of_ofVal (ty := .f32) rfl hofC,
        Option.bind_some, Option.bind_some] at hfm
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfm; subst hfm
      simp [FTy.fmt, FP.ofVal]
    | true =>
      simp only [mScaled, ↓reduceIte] at hnmMul hvMS
      obtain ⟨vC', vSel, hvC', hvSel, hfm⟩ := shiftVal_app2_some hnmMul hvMS
      rw [hvC, Option.some.injEq] at hvC'; subst hvC'
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC vSel, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofC, elem_of_ofVal (ty := .f32) rfl (hSelVal vSel hvSel),
        Option.bind_some, Option.bind_some] at hfm
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfm; subst hfm
      rw [mul_comm c xm]; simp [FTy.fmt, FP.ofVal]
  · intro _ vMS _ hvMS
    have hvSel : ∃ vSel, shiftVal sites unspecified envS envHw M0 mSel = some vSel := by
      cases comm with
      | false =>
        simp only [mScaled, Bool.false_eq_true, ↓reduceIte] at hnmMul hvMS
        obtain ⟨vSel, _, h, _, _⟩ := shiftVal_app2_some hnmMul hvMS; exact ⟨vSel, h⟩
      | true =>
        simp only [mScaled, ↓reduceIte] at hnmMul hvMS
        obtain ⟨_, vSel, _, h, _⟩ := shiftVal_app2_some hnmMul hvMS; exact ⟨vSel, h⟩
    obtain ⟨vSel, hvSel⟩ := hvSel
    obtain ⟨cv, hcv, _⟩ := shiftVal_selp_some hvSel
    obtain ⟨vM, _, hvM, _, _⟩ := shiftVal_app2_some rfl hcv
    rw [hShM] at hvM
    exact ⟨vM, hvM⟩

/-- Decidable check for `rule_shift_sub_maxDom`: reuses standard `checkFbinArith` for `S * c` and
`(S * c) - mScaled`, then narrows the exact upper bound using `MaxDomHolds S mInner`. -/
def checkSubMaxDom (ftz : Bool) (mBound : ℕ) (ieS : InfDyEst) (eC eMul eMS eSub : DyEst)
    (out : InfDyEst) : Bool :=
  !ieS.posInf && !out.posInf && out.nonnegB &&
  eC.valid && (Dy.pow2 (-126)).le eC.lo && eC.rel.m == 0 && eC.abs.m == 0 &&
  (!ieS.negInf || out.negInf) &&
  match ieS.fin, out.fin with
  | none, _ => true
  | some eS, some eOut =>
    let errS := (eS.rel.mul eS.size).add eS.abs
    let sHwMax := eS.size.add errS
    let slackS := errS.add (((Dy.pow2 (-24)).mul sHwMax).add (Dy.pow2 (-124)))
    let hiTight := slackS.mul eC.hi
    eS.valid && mBound ≤ 2 ^ 24 &&
    checkFbinArith .fp32 .mul ftz false eS eC eMul &&
    checkFbinArith .fp32 .sub ftz false eMul eMS eSub &&
    eSub.rel.le eOut.rel && eSub.abs.le eOut.abs &&
    eOut.lo.le eSub.lo && hiTight.le eOut.hi && eOut.valid
  | some _, none => false

private theorem checkFbinArith_step_f32 {op : FBin} {ftz : Bool} {ea eb out : DyEst}
    {x xHw y yHw : ℝ}
    (hchk : checkFbinArith .fp32 op ftz false ea eb out = true)
    (haRel : (0 : ℝ) ≤ ea.rel.toField) (haAbs : (0 : ℝ) ≤ ea.abs.toField)
    (hbRel : (0 : ℝ) ≤ eb.rel.toField) (hbAbs : (0 : ℝ) ≤ eb.abs.toField)
    (hxLo : ea.lo.toField ≤ x) (hxHi : x ≤ ea.hi.toField) (hxE : |xHw - x| ≤ ea.rel.toField * |x| + ea.abs.toField)
    (hyLo : eb.lo.toField ≤ y) (hyHi : y ≤ eb.hi.toField) (hyE : |yHw - y| ≤ eb.rel.toField * |y| + eb.abs.toField) :
    ∃ z zHw rHw : ℝ,
      FP.bin op (x : ExtReal ℝ) (y : ExtReal ℝ) = some (z : ExtReal ℝ) ∧
      FP.bin op ((flushVal .fp32 ftz xHw : ℝ) : ExtReal ℝ) ((flushVal .fp32 ftz yHw : ℝ) : ExtReal ℝ) = some (zHw : ExtReal ℝ) ∧
      hwFit .f32 { ftz := ftz } (zHw : ExtReal ℝ) = some (rHw : ExtReal ℝ) ∧
      (0 : ℝ) ≤ out.rel.toField ∧ (0 : ℝ) ≤ out.abs.toField ∧
      out.lo.toField ≤ z ∧ z ≤ out.hi.toField ∧
      |rHw - z| ≤ out.rel.toField * |z| + out.abs.toField := by
  unfold checkFbinArith at hchk; dsimp only at hchk
  cases hp : propagateArithDy op false (ea.flush .fp32 ftz) (eb.flush .fp32 ftz) with
  | none => simp [hp] at hchk
  | some q =>
    obtain ⟨rel, abs, lo, hi⟩ := q
    rw [hp] at hchk
    have hflX := DyEst.flush_sound .fp32 ftz haRel haAbs hxLo hxHi hxE
    have hflY := DyEst.flush_sound .fp32 ftz hbRel hbAbs hyLo hyHi hyE
    obtain ⟨z, zHw, hbinE, hbinH, hzLo, hzHi, hzE⟩ :=
      propagateArithDy_sound hp hflX.1 hflX.2.1 hflY.1 hflY.2.1 hflX.2.2.1 hflX.2.2.2.1
        hflY.2.2.1 hflY.2.2.2.1 hflX.2.2.2.2 hflY.2.2.2.2 (by intro h; cases h)
    obtain ⟨hOutRel, hOutAbs, rHw, hrHw, hoLo, hoHi, hoE⟩ := checkFit_sound .f32 hchk hzLo hzHi hzE
    exact ⟨z, zHw, rHw, hbinE, hbinH, hrHw, hOutRel, hOutAbs, hoLo, hoHi, hoE⟩

/-- Rule: `sub.ftz(mul.ftz(S, c), mScaled)` under shift-reading where `S` is dominated by `mInner`
(`MaxDomHolds ftz kPow S mInner`), `c ≥ 2^-126` is exact, and `mScaled` is always finite
(`ShiftDyHolds eMS`) and equals `xm * c` in shift-reading whenever `mInner` is finite `xm`.
Reuses `checkFbinArith` for rounding and narrows the upper bound to `slackS * cHi` (near 0),
while handling `-∞` masked scores cleanly! -/
theorem rule_shift_sub_maxDom {sites : List Nat} {ftz : Bool} {mBound : ℕ} (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {S_term mInner cTerm mScaled : SymTerm} {ieS out : InfDyEst} {eC eMul eMS eSub : DyEst}
    (hnmSub : readsMath (.app2 (.fbin .sub { ftz := ftz } .f32)
      (.app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm) mScaled) = false)
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm) = false)
    (hchk : checkSubMaxDom ftz mBound ieS eC eMul eMS eSub out = true)
    (hDom : MaxDomHolds ftz mBound unspecified envHw M0 S_term mInner)
    (hS : ShiftInfHolds sites ieS unspecified envS envHw M0 .fp32 S_term)
    (hC : ShiftDyHolds sites eC unspecified envS envHw M0 .fp32 cTerm)
    (hMS : ShiftDyHolds sites eMS unspecified envS envHw M0 .fp32 mScaled)
    (hMSVal : ∀ vM (xm : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (xm : ExtReal ℝ) →
      ∀ vC (c : ℝ), shiftVal sites unspecified envS envHw M0 cTerm = some vC →
        FP.ofVal .fp32 vC = some (c : ExtReal ℝ) →
        ∀ vMS, shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
          FP.ofVal .fp32 vMS = some ((xm * c : ℝ) : ExtReal ℝ))
    (hmSome : ∀ vS vMS, S_term.hwVal unspecified envHw M0 = some vS →
      shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
      ∃ vM, mInner.hwVal unspecified envHw M0 = some vM) :
    ShiftInfHolds sites out unspecified envS envHw M0 .fp32
      (.app2 (.fbin .sub { ftz := ftz } .f32)
        (.app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm) mScaled) := by
  simp only [checkSubMaxDom, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hNoPosS, hNoPosO⟩, hOutNn⟩, hCValid⟩, hCLoMin⟩, hCRel0⟩, hCAbs0⟩, hNegImp⟩, hFinChk⟩ := hchk
  have hOutNn' : ∀ e, out.fin = some e → (0 : ℝ) ≤ e.rel.toField ∧ (0 : ℝ) ≤ e.abs.toField := by
    intro e he
    simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hOutNn
    exact ⟨Dy.nonneg_sound hOutNn.1, Dy.nonneg_sound hOutNn.2⟩
  refine ⟨hOutNn', fun vE hvE => ?_⟩
  obtain ⟨vMul, vMS, hvMul, hvMS, hfSub⟩ := shiftVal_app2_some hnmSub hvE
  obtain ⟨vS, vC, hvS, hvC, hfMul⟩ := shiftVal_app2_some hnmMul hvMul
  obtain ⟨c, cH, vCH, hcHw, hofCE, hofCH, hcLo, hcHi, hcErr⟩ := hC.2.2 vC hvC
  have hcRelZ : (eC.rel.toField : ℝ) = 0 := by simp [Dy.toField, hCRel0]
  have hcAbsZ : (eC.abs.toField : ℝ) = 0 := by simp [Dy.toField, hCAbs0]
  rw [hcRelZ, hcAbsZ, zero_mul, add_zero] at hcErr
  have hcEq : cH = c := by have := abs_nonpos_iff.mp hcErr; linarith
  rw [hcEq] at hofCH
  have hCLoMin' : (2 : ℝ) ^ (-126 : ℤ) ≤ eC.lo.toField := by
    simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hCLoMin
  have hcGeMin : (2 : ℝ) ^ (-126 : ℤ) ≤ c := hCLoMin'.trans hcLo
  have hcPos : 0 < c := lt_of_lt_of_le (zpow_pos (by norm_num) _) hcGeMin
  obtain ⟨msE, msH, vMSH, hmsHw, hofMSE, hofMSH, hmsLo, hmsHi, hmsErr⟩ := hMS.2.2 vMS hvMS
  obtain ⟨vSH, hsHw, hScase⟩ := hS.2 vS hvS
  rcases hScase with ⟨hNegS, hofSE, hofSH⟩ | ⟨hPosS, _, _⟩ | ⟨eS, heSFin, xS, xSH, hofSE, hofSH, hxSLo, hxSHi, hxSErr⟩
  · -- `-∞` masked score: `S * c = -∞` (since `c ≥ 2^-126 > 0`), `sub (-∞) (finite) = -∞` in BOTH readings!
    have hNegO : out.negInf = true := by simp [hNegS] at hNegImp; exact hNegImp
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vS vC, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofSE, elem_of_ofVal (ty := .f32) rfl hofCE,
      Option.bind_some, Option.bind_some] at hfMul
    simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf] at hfMul; subst hfMul
    rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ⊥) vMS, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]), elem_of_ofVal (ty := .f32) rfl hofMSE,
      Option.bind_some, Option.bind_some] at hfSub
    simp only [FP.bin, FP.sub, FP.add, FP.neg, Option.map_some, Option.some.injEq] at hfSub; subst hfSub
    have hflC : FP.flushIn .f32 { ftz := ftz } (c : ExtReal ℝ) = (c : ExtReal ℝ) := by
      unfold FP.flushIn
      simp only [ExtReal.toReal?_coe, Bool.and_eq_true, decide_eq_true_eq]
      have hnot : ¬(ftz = true ∧ |c| < (2 : ℝ) ^ FTy.f32.fmt.emin) := by
        rintro ⟨_, h⟩
        rw [abs_of_pos hcPos, show FTy.f32.fmt.emin = -126 by decide] at h
        linarith
      rw [if_neg hnot]
    have hMulHw : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm).hwVal
        unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
      conv_lhs => unfold SymTerm.hwVal
      rw [hsHw, hcHw]
      simp only [Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofSH, elem_of_ofVal (ty := .f32) rfl hofCH,
        Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
      rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hflC]
      simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
    have hSubHw : (SymTerm.app2 (.fbin .sub { ftz := ftz } .f32)
        (.app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm) mScaled).hwVal
        unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
      conv_lhs => unfold SymTerm.hwVal
      rw [hMulHw, hmsHw]
      simp only [Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofBot, elem_of_ofVal (ty := .f32) rfl hofMSH,
        Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
      rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl]
      rw [show FP.bin (𝕜 := ℝ) .sub ⊥ ((flushVal FTy.f32.fmt ftz msH : ℝ) : ExtReal ℝ) = some ⊥ from rfl]
      simp [hwFit, FP.fit, roundBy, FTy.fmt]
    exact ⟨.num .fp32 (⊥ : ExtReal ℝ), hSubHw, Or.inl ⟨hNegO, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
  · rw [hNoPosS] at hPosS; cases hPosS
  · -- Finite `S_term = xS`: reuse `checkFbinArith_step_f32` on `mul` and `sub`, then tighten `hi` via `hDom`!
    cases hOFin : out.fin with
    | none => rw [heSFin, hOFin] at hFinChk; simp at hFinChk
    | some eOut =>
      rw [heSFin, hOFin] at hFinChk
      simp only [Bool.and_eq_true, DyEst.valid] at hFinChk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hESRel0, hESAbs0⟩, _⟩, _⟩, hChkMul⟩, hChkSub⟩, hRelLe⟩, hAbsLe⟩, hLoLe⟩, hHiLe⟩, _⟩ := hFinChk
      have hESRel0' : (0 : ℝ) ≤ eS.rel.toField := Dy.nonneg_sound hESRel0
      have hESAbs0' : (0 : ℝ) ≤ eS.abs.toField := Dy.nonneg_sound hESAbs0
      obtain ⟨mEx, mHwIn, mHw, hmBinE, hmBinH, hmHwFit, hmRel0, hmAbs0, hmLo, hmHi, hmErr⟩ :=
        checkFbinArith_step_f32 hChkMul hESRel0' hESAbs0' hC.1 hC.2.1 hxSLo hxSHi hxSErr hcLo hcHi
          (by rw [sub_self, abs_zero]; positivity)
      have hmExEq : mEx = xS * c := by
        simp only [FP.bin, FP.mul, Option.some.injEq] at hmBinE
        exact (WithTop.coe_inj.mp (WithBot.coe_inj.mp hmBinE)).symm
      subst hmExEq
      obtain ⟨sEx, sHwIn, sHw, hsBinE, hsBinH, hsHwFit, _, _, hsLo, hsHi, hsErr⟩ :=
        checkFbinArith_step_f32 hChkSub hmRel0 hmAbs0 hMS.1 hMS.2.1 hmLo hmHi hmErr hmsLo hmsHi hmsErr
      have hsExEq : sEx = xS * c - msE := by
        simp only [FP.bin, FP.sub, Option.some.injEq] at hsBinE
        exact (WithTop.coe_inj.mp (WithBot.coe_inj.mp hsBinE)).symm
      subst hsExEq
      -- Evaluate exact `vE` and hardware `hwVal`:
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vS vC, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofSE, elem_of_ofVal (ty := .f32) rfl hofCE,
        Option.bind_some, Option.bind_some] at hfMul
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfMul; subst hfMul
      rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ((xS * c : ℝ) : ExtReal ℝ)) vMS,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ((xS * c : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]),
        elem_of_ofVal (ty := .f32) rfl hofMSE, Option.bind_some, Option.bind_some] at hfSub
      simp only [FP.bin, FP.sub, Option.map_some, Option.some.injEq] at hfSub; subst hfSub
      have hMulHw : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm).hwVal
          unspecified envHw M0 = some (.num .fp32 (mHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hsHw, hcHw]
        simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofSH, elem_of_ofVal (ty := .f32) rfl hofCH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
        rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hmBinH]
        simp only [Option.bind_some, hmHwFit]; rfl
      have hSubHw : (SymTerm.app2 (.fbin .sub { ftz := ftz } .f32)
          (.app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm) mScaled).hwVal
          unspecified envHw M0 = some (.num .fp32 (sHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hMulHw, hmsHw]
        simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        have hofM : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (mHw : ExtReal ℝ)) = some (mHw : ExtReal ℝ) := by simp [FP.ofVal]
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofM, elem_of_ofVal (ty := .f32) rfl hofMSH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
        rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hsBinH]
        simp only [Option.bind_some, hsHwFit]; rfl
      -- Now tighten the upper bound `xS * c - msE ≤ eOut.hi` using `hDom`!
      obtain ⟨vM, hmHw⟩ := hmSome vSH vMS hsHw hvMS
      obtain ⟨xL, xT, hofL, hofT, hbndL, hphiLe⟩ := hDom.2 vSH vM hsHw hmHw
      obtain ⟨xT2, hofT2, hokT⟩ := hDom.1 vM hmHw
      rw [hofSH, Option.some.injEq] at hofL; subst hofL
      rw [hofT, Option.some.injEq] at hofT2; subst hofT2
      -- `xT` cannot be `⊥` because `phiExt (xSH) = phiVal xSH ≤ xT`!
      have hxTFin : ∃ xm : ℝ, xT = (xm : ExtReal ℝ) ∧ phiVal .fp32 ftz xSH ≤ xm := by
        rcases hokT with rfl | ⟨xm, rfl, _, _⟩
        · rw [phiExt_coe] at hphiLe
          exact absurd hphiLe (not_le_of_gt (WithBot.bot_lt_coe _))
        · rw [phiExt_coe] at hphiLe
          exact ⟨xm, rfl, WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hphiLe)⟩
      obtain ⟨xm, rfl, hphiXm⟩ := hxTFin
      have hmsEq : msE = xm * c := by
        have h1 := hMSVal vM xm hmHw hofT vC c hvC hofCE vMS hvMS
        rw [hofMSE, Option.some.injEq] at h1
        exact WithTop.coe_inj.mp (WithBot.coe_inj.mp h1)
      have hxSHMax : |xSH| ≤ FloatFormat.fp32.maxFinite := by
        rcases hbndL with hbot | ⟨r, hr, hle⟩
        · exact absurd hbot WithBot.coe_ne_bot
        · have : xSH = r := WithTop.coe_inj.mp (WithBot.coe_inj.mp hr)
          rw [this]; exact hle.trans (nat_le_fp32_maxFinite hm)
      have hPhiDiff := abs_phiVal_sub_le .f32 ftz hxSHMax
      have hSubPhi : xSH - xm ≤ (2 : ℝ) ^ (-24 : ℤ) * |xSH| + (2 : ℝ) ^ (-124 : ℤ) := by
        have h1 := (abs_le.mp hPhiDiff).1
        have hp : (FloatFormat.fp32.p : ℤ) = 24 := by decide
        have he : FloatFormat.fp32.emin = -126 := by decide
        rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hp, he] at h1
        have hc : (2 : ℝ) ^ (-126 - (24 : ℤ)) + (if ftz then 2 * (2 : ℝ) ^ (-126 : ℤ) else 0) ≤ (2 : ℝ) ^ (-124 : ℤ) := by
          split_ifs <;> norm_num
        linarith
      have hESRel0' : (0 : ℝ) ≤ eS.rel.toField := Dy.nonneg_sound hESRel0
      have hESAbs0' : (0 : ℝ) ≤ eS.abs.toField := Dy.nonneg_sound hESAbs0
      have hErrS : |xSH - xS| ≤ eS.rel.toField * eS.size.toField + eS.abs.toField := by
        have hsz := DyEst.abs_le_size hxSLo hxSHi
        have hmul := mul_le_mul_of_nonneg_left hsz hESRel0'
        linarith
      have hSHwAbs : |xSH| ≤ eS.size.toField + (eS.rel.toField * eS.size.toField + eS.abs.toField) := by
        have hsz := DyEst.abs_le_size hxSLo hxSHi
        have := abs_sub_abs_le_abs_sub xSH xS; linarith
      have hSlackS : xS - xm ≤ (eS.rel.toField * eS.size.toField + eS.abs.toField) +
          ((2 : ℝ) ^ (-24 : ℤ) * (eS.size.toField + (eS.rel.toField * eS.size.toField + eS.abs.toField)) +
            (2 : ℝ) ^ (-124 : ℤ)) := by
        have h1 := (abs_le.mp hErrS).1
        have h2 := mul_le_mul_of_nonneg_left hSHwAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
        linarith
      have hHiBound : xS * c - msE ≤ eOut.hi.toField := by
        rw [hmsEq, show xS * c - xm * c = (xS - xm) * c by ring]
        set sl : ℝ := (eS.rel.toField * eS.size.toField + eS.abs.toField) +
          ((2 : ℝ) ^ (-24 : ℤ) * (eS.size.toField + (eS.rel.toField * eS.size.toField + eS.abs.toField)) +
            (2 : ℝ) ^ (-124 : ℤ))
        have hsl0 : 0 ≤ sl := by
          have hsz0 : (0 : ℝ) ≤ eS.size.toField := by
            unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
          positivity
        have h1 : (xS - xm) * c ≤ sl * c := mul_le_mul_of_nonneg_right hSlackS hcPos.le
        have h2 : sl * c ≤ sl * eC.hi.toField := mul_le_mul_of_nonneg_left hcHi hsl0
        have h3 : sl * eC.hi.toField ≤ eOut.hi.toField := by
          have := Dy.le_sound (𝕜 := ℝ) hHiLe
          simpa only [Dy.toField_add, Dy.toField_mul, Dy.toField_pow2, sl] using this
        exact (h1.trans h2).trans h3
      refine ⟨.num .fp32 (sHw : ExtReal ℝ), hSubHw, Or.inr (Or.inr ⟨eOut, rfl, xS * c - msE, sHw,
        by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
        (Dy.le_sound hLoLe).trans hsLo, hHiBound, ?_⟩)⟩
      have hRel' := Dy.le_sound (𝕜 := ℝ) hRelLe
      have hAbs' := Dy.le_sound (𝕜 := ℝ) hAbsLe
      have hmul := mul_le_mul_of_nonneg_right hRel' (abs_nonneg (xS * c - msE))
      linarith

/-- Commuted variant of `rule_shift_sub_maxDom` for Hopper's `sub(mul(c, S), mScaled)`. -/
theorem rule_shift_sub_maxDom_comm {sites : List Nat} {ftz : Bool} {mBound : ℕ} (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {S_term mInner cTerm mScaled : SymTerm} {ieS out : InfDyEst} {eC eMul eMS eSub : DyEst}
    (hnmSub : readsMath (.app2 (.fbin .sub { ftz := ftz } .f32)
      (.app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term) mScaled) = false)
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term) = false)
    (hchk : checkSubMaxDom ftz mBound ieS eC eMul eMS eSub out = true)
    (hDom : MaxDomHolds ftz mBound unspecified envHw M0 S_term mInner)
    (hS : ShiftInfHolds sites ieS unspecified envS envHw M0 .fp32 S_term)
    (hC : ShiftDyHolds sites eC unspecified envS envHw M0 .fp32 cTerm)
    (hMS : ShiftDyHolds sites eMS unspecified envS envHw M0 .fp32 mScaled)
    (hMSVal : ∀ vM (xm : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (xm : ExtReal ℝ) →
      ∀ vC (c : ℝ), shiftVal sites unspecified envS envHw M0 cTerm = some vC →
        FP.ofVal .fp32 vC = some (c : ExtReal ℝ) →
        ∀ vMS, shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
          FP.ofVal .fp32 vMS = some ((xm * c : ℝ) : ExtReal ℝ))
    (hmSome : ∀ vS vMS, S_term.hwVal unspecified envHw M0 = some vS →
      shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
      ∃ vM, mInner.hwVal unspecified envHw M0 = some vM) :
    ShiftInfHolds sites out unspecified envS envHw M0 .fp32
      (.app2 (.fbin .sub { ftz := ftz } .f32)
        (.app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term) mScaled) := by
  have hchk' := hchk
  simp only [checkSubMaxDom, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hNoPosS, hNoPosO⟩, hOutNn⟩, hCValid⟩, hCLoMin⟩, hCRel0⟩, hCAbs0⟩, hNegImp⟩, hFinChk⟩ := hchk
  have hOutNn' : ∀ e, out.fin = some e → (0 : ℝ) ≤ e.rel.toField ∧ (0 : ℝ) ≤ e.abs.toField := by
    intro e he
    simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hOutNn
    exact ⟨Dy.nonneg_sound hOutNn.1, Dy.nonneg_sound hOutNn.2⟩
  refine ⟨hOutNn', fun vE hvE => ?_⟩
  obtain ⟨vMul, vMS, hvMul, hvMS, hfSub⟩ := shiftVal_app2_some hnmSub hvE
  obtain ⟨vC, vS, hvC, hvS, hfMul⟩ := shiftVal_app2_some hnmMul hvMul
  obtain ⟨c, cH, vCH, hcHw, hofCE, hofCH, hcLo, hcHi, hcErr⟩ := hC.2.2 vC hvC
  have hcRelZ : (eC.rel.toField : ℝ) = 0 := by simp [Dy.toField, hCRel0]
  have hcAbsZ : (eC.abs.toField : ℝ) = 0 := by simp [Dy.toField, hCAbs0]
  rw [hcRelZ, hcAbsZ, zero_mul, add_zero] at hcErr
  have hcEq : cH = c := by have := abs_nonpos_iff.mp hcErr; linarith
  rw [hcEq] at hofCH
  have hCLoMin' : (2 : ℝ) ^ (-126 : ℤ) ≤ eC.lo.toField := by
    simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hCLoMin
  have hcGeMin : (2 : ℝ) ^ (-126 : ℤ) ≤ c := hCLoMin'.trans hcLo
  have hcPos : 0 < c := lt_of_lt_of_le (zpow_pos (by norm_num) _) hcGeMin
  obtain ⟨msE, msH, vMSH, hmsHw, hofMSE, hofMSH, hmsLo, hmsHi, hmsErr⟩ := hMS.2.2 vMS hvMS
  obtain ⟨vSH, hsHw, hScase⟩ := hS.2 vS hvS
  rcases hScase with ⟨hNegS, hofSE, hofSH⟩ | ⟨hPosS, _, _⟩ | ⟨eS, heSFin, xS, xSH, hofSE, hofSH, hxSLo, hxSHi, hxSErr⟩
  · have hNegO : out.negInf = true := by simp [hNegS] at hNegImp; exact hNegImp
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC vS, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofCE, elem_of_ofVal (ty := .f32) rfl hofSE,
      Option.bind_some, Option.bind_some] at hfMul
    simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf] at hfMul; subst hfMul
    rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ⊥) vMS, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]), elem_of_ofVal (ty := .f32) rfl hofMSE,
      Option.bind_some, Option.bind_some] at hfSub
    simp only [FP.bin, FP.sub, FP.add, FP.neg, Option.map_some, Option.some.injEq] at hfSub; subst hfSub
    have hflC : FP.flushIn .f32 { ftz := ftz } (c : ExtReal ℝ) = (c : ExtReal ℝ) := by
      unfold FP.flushIn
      simp only [ExtReal.toReal?_coe, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by rintro ⟨_, h⟩; rw [abs_of_pos hcPos, show FTy.f32.fmt.emin = -126 by decide] at h; linarith)]
    have hMulHw : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term).hwVal
        unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
      conv_lhs => unfold SymTerm.hwVal
      rw [hcHw, hsHw]; simp only [Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofCH, elem_of_ofVal (ty := .f32) rfl hofSH,
        Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
      rw [hflC, show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl]
      simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
    have hSubHw : (SymTerm.app2 (.fbin .sub { ftz := ftz } .f32)
        (.app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term) mScaled).hwVal
        unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
      conv_lhs => unfold SymTerm.hwVal
      rw [hMulHw, hmsHw]; simp only [Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofBot, elem_of_ofVal (ty := .f32) rfl hofMSH,
        Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
      rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl]
      rw [show FP.bin (𝕜 := ℝ) .sub ⊥ ((flushVal FTy.f32.fmt ftz msH : ℝ) : ExtReal ℝ) = some ⊥ from rfl]
      simp [hwFit, FP.fit, roundBy, FTy.fmt]
    exact ⟨.num .fp32 (⊥ : ExtReal ℝ), hSubHw, Or.inl ⟨hNegO, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
  · rw [hNoPosS] at hPosS; cases hPosS
  · cases hOFin : out.fin with
    | none => rw [heSFin, hOFin] at hFinChk; simp at hFinChk
    | some eOut =>
      rw [heSFin, hOFin] at hFinChk
      simp only [Bool.and_eq_true, DyEst.valid] at hFinChk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hESRel0, hESAbs0⟩, _⟩, _⟩, hChkMul⟩, hChkSub⟩, hRelLe⟩, hAbsLe⟩, hLoLe⟩, hHiLe⟩, _⟩ := hFinChk
      have hESRel0' : (0 : ℝ) ≤ eS.rel.toField := Dy.nonneg_sound hESRel0
      have hESAbs0' : (0 : ℝ) ≤ eS.abs.toField := Dy.nonneg_sound hESAbs0
      obtain ⟨mEx, mHwIn, mHw, hmBinE, hmBinH, hmHwFit, hmRel0, hmAbs0, hmLo, hmHi, hmErr⟩ :=
        checkFbinArith_step_f32 hChkMul hESRel0' hESAbs0' hC.1 hC.2.1 hxSLo hxSHi hxSErr hcLo hcHi
          (by rw [sub_self, abs_zero]; positivity)
      have hmExEq : mEx = xS * c := by
        simp only [FP.bin, FP.mul, Option.some.injEq] at hmBinE
        exact (WithTop.coe_inj.mp (WithBot.coe_inj.mp hmBinE)).symm
      subst hmExEq
      obtain ⟨sEx, sHwIn, sHw, hsBinE, hsBinH, hsHwFit, _, _, hsLo, hsHi, hsErr⟩ :=
        checkFbinArith_step_f32 hChkSub hmRel0 hmAbs0 hMS.1 hMS.2.1 hmLo hmHi hmErr hmsLo hmsHi hmsErr
      have hsExEq : sEx = xS * c - msE := by
        simp only [FP.bin, FP.sub, Option.some.injEq] at hsBinE
        exact (WithTop.coe_inj.mp (WithBot.coe_inj.mp hsBinE)).symm
      subst hsExEq
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC vS, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofCE, elem_of_ofVal (ty := .f32) rfl hofSE,
        Option.bind_some, Option.bind_some] at hfMul
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfMul
      rw [mul_comm c xS] at hfMul; subst hfMul
      rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ((xS * c : ℝ) : ExtReal ℝ)) vMS,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ((xS * c : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]),
        elem_of_ofVal (ty := .f32) rfl hofMSE, Option.bind_some, Option.bind_some] at hfSub
      simp only [FP.bin, FP.sub, Option.map_some, Option.some.injEq] at hfSub; subst hfSub
      have hMulHw : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term).hwVal
          unspecified envHw M0 = some (.num .fp32 (mHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hcHw, hsHw]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofCH, elem_of_ofVal (ty := .f32) rfl hofSH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
        have hmBinH' : FP.bin .mul ((flushVal .fp32 ftz c : ℝ) : ExtReal ℝ)
            ((flushVal .fp32 ftz xSH : ℝ) : ExtReal ℝ) = some (mHwIn : ExtReal ℝ) := by
          simpa [FP.bin, FP.mul, mul_comm] using hmBinH
        rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hmBinH']
        simp only [Option.bind_some, hmHwFit]; rfl
      have hSubHw : (SymTerm.app2 (.fbin .sub { ftz := ftz } .f32)
          (.app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term) mScaled).hwVal
          unspecified envHw M0 = some (.num .fp32 (sHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hMulHw, hmsHw]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        have hofM : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (mHw : ExtReal ℝ)) = some (mHw : ExtReal ℝ) := by simp [FP.ofVal]
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofM, elem_of_ofVal (ty := .f32) rfl hofMSH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
        rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hsBinH]
        simp only [Option.bind_some, hsHwFit]; rfl
      obtain ⟨vM, hmHw⟩ := hmSome vSH vMS hsHw hvMS
      obtain ⟨xL, xT, hofL, hofT, hbndL, hphiLe⟩ := hDom.2 vSH vM hsHw hmHw
      obtain ⟨xT2, hofT2, hokT⟩ := hDom.1 vM hmHw
      rw [hofSH, Option.some.injEq] at hofL; subst hofL
      rw [hofT, Option.some.injEq] at hofT2; subst hofT2
      have hxTFin : ∃ xm : ℝ, xT = (xm : ExtReal ℝ) ∧ phiVal .fp32 ftz xSH ≤ xm := by
        rcases hokT with rfl | ⟨xm, rfl, _, _⟩
        · rw [phiExt_coe] at hphiLe; exact absurd hphiLe (not_le_of_gt (WithBot.bot_lt_coe _))
        · rw [phiExt_coe] at hphiLe; exact ⟨xm, rfl, WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hphiLe)⟩
      obtain ⟨xm, rfl, hphiXm⟩ := hxTFin
      have hmsEq : msE = xm * c := by
        have h1 := hMSVal vM xm hmHw hofT vC c hvC hofCE vMS hvMS
        rw [hofMSE, Option.some.injEq] at h1
        exact WithTop.coe_inj.mp (WithBot.coe_inj.mp h1)
      have hxSHMax : |xSH| ≤ FloatFormat.fp32.maxFinite := by
        rcases hbndL with hbot | ⟨r, hr, hle⟩
        · exact absurd hbot WithBot.coe_ne_bot
        · have : xSH = r := WithTop.coe_inj.mp (WithBot.coe_inj.mp hr)
          rw [this]; exact hle.trans (nat_le_fp32_maxFinite hm)
      have hPhiDiff := abs_phiVal_sub_le .f32 ftz hxSHMax
      have hSubPhi : xSH - xm ≤ (2 : ℝ) ^ (-24 : ℤ) * |xSH| + (2 : ℝ) ^ (-124 : ℤ) := by
        have h1 := (abs_le.mp hPhiDiff).1
        have hp : (FloatFormat.fp32.p : ℤ) = 24 := by decide
        have he : FloatFormat.fp32.emin = -126 := by decide
        rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hp, he] at h1
        have hc : (2 : ℝ) ^ (-126 - (24 : ℤ)) + (if ftz then 2 * (2 : ℝ) ^ (-126 : ℤ) else 0) ≤ (2 : ℝ) ^ (-124 : ℤ) := by
          split_ifs <;> norm_num
        linarith
      have hErrS : |xSH - xS| ≤ eS.rel.toField * eS.size.toField + eS.abs.toField := by
        have hsz := DyEst.abs_le_size hxSLo hxSHi
        have hmul := mul_le_mul_of_nonneg_left hsz hESRel0'
        linarith
      have hSHwAbs : |xSH| ≤ eS.size.toField + (eS.rel.toField * eS.size.toField + eS.abs.toField) := by
        have hsz := DyEst.abs_le_size hxSLo hxSHi
        have := abs_sub_abs_le_abs_sub xSH xS; linarith
      have hSlackS : xS - xm ≤ (eS.rel.toField * eS.size.toField + eS.abs.toField) +
          ((2 : ℝ) ^ (-24 : ℤ) * (eS.size.toField + (eS.rel.toField * eS.size.toField + eS.abs.toField)) +
            (2 : ℝ) ^ (-124 : ℤ)) := by
        have h1 := (abs_le.mp hErrS).1
        have h2 := mul_le_mul_of_nonneg_left hSHwAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
        linarith
      have hHiBound : xS * c - msE ≤ eOut.hi.toField := by
        rw [hmsEq, show xS * c - xm * c = (xS - xm) * c by ring]
        set sl : ℝ := (eS.rel.toField * eS.size.toField + eS.abs.toField) +
          ((2 : ℝ) ^ (-24 : ℤ) * (eS.size.toField + (eS.rel.toField * eS.size.toField + eS.abs.toField)) +
            (2 : ℝ) ^ (-124 : ℤ))
        have hsl0 : 0 ≤ sl := by
          have hsz0 : (0 : ℝ) ≤ eS.size.toField := by
            unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
          positivity
        have h1 : (xS - xm) * c ≤ sl * c := mul_le_mul_of_nonneg_right hSlackS hcPos.le
        have h2 : sl * c ≤ sl * eC.hi.toField := mul_le_mul_of_nonneg_left hcHi hsl0
        have h3 : sl * eC.hi.toField ≤ eOut.hi.toField := by
          have := Dy.le_sound (𝕜 := ℝ) hHiLe
          simpa only [Dy.toField_add, Dy.toField_mul, Dy.toField_pow2, sl] using this
        exact (h1.trans h2).trans h3
      refine ⟨.num .fp32 (sHw : ExtReal ℝ), hSubHw, Or.inr (Or.inr ⟨eOut, rfl, xS * c - msE, sHw,
        by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
        (Dy.le_sound hLoLe).trans hsLo, hHiBound, ?_⟩)⟩
      have hRel' := Dy.le_sound (𝕜 := ℝ) hRelLe
      have hAbs' := Dy.le_sound (𝕜 := ℝ) hAbsLe
      have hmul := mul_le_mul_of_nonneg_right hRel' (abs_nonneg (xS * c - msE))
      linarith

/-! ### Rescale Factor `s_k = ex2.approx.ftz((M_prev - M_cur) * c)` -/

/-- Delta-max helper for telescoping potential steps: `mc - mp` when both are finite, else `0`. -/
def deltaMaxVal (xP xC : ExtReal ℝ) : ℝ :=
  match (xP : Option (Option ℝ)), (xC : Option (Option ℝ)) with
  | some (some mp), some (some mc) => mc - mp
  | _, _ => 0

/-- Option-lifted delta-max helper over optional hardware `Val ℝ` values. -/
noncomputable def deltaMaxOpt (vP? vC? : Option (Val ℝ)) : ℝ :=
  match vP?.bind (FP.ofVal .fp32), vC?.bind (FP.ofVal .fp32) with
  | some xP, some xC => deltaMaxVal xP xC
  | _, _ => 0

/-- Rescale factor contract relating monotonic `mPrev ≤ mCur` (`MaxHwOk ftz mBound`) and `sTerm`:
`0 ≤ sEx ≤ 1`, and `|sHw - sEx| ≤ (ηRes + ηM · (mCur - mPrev)) · sEx + 2^-124` (with `mCur - mPrev = 0`
when either maximum is `-∞`). -/
def RescaleHolds (sites : List Nat) (ftz : Bool) (mBound : ℕ) (ηRes ηM : Dy)
    (unspecified : Unspecified ℝ) (envS envHw : Var → Option (Val ℝ)) (M0 : Mem ℝ)
    (mPrev mCur sTerm : SymTerm) : Prop :=
  (0 : ℝ) ≤ ηRes.toField ∧ (0 : ℝ) ≤ ηM.toField ∧
  MaxHwOk ftz mBound unspecified envHw M0 mPrev ∧
  MaxHwOk ftz mBound unspecified envHw M0 mCur ∧
  (∀ vP vC, mPrev.hwVal unspecified envHw M0 = some vP → mCur.hwVal unspecified envHw M0 = some vC →
    ∃ xP xC : ExtReal ℝ, FP.ofVal .fp32 vP = some xP ∧ FP.ofVal .fp32 vC = some xC ∧ xP ≤ xC) ∧
  (∀ vE, shiftVal sites unspecified envS envHw M0 sTerm = some vE →
    ∃ sEx sHw : ℝ, ∃ vH : Val ℝ,
      sTerm.hwVal unspecified envHw M0 = some vH ∧
      FP.ofVal .fp32 vE = some (sEx : ExtReal ℝ) ∧
      FP.ofVal .fp32 vH = some (sHw : ExtReal ℝ) ∧
      0 ≤ sEx ∧ sEx ≤ 1 ∧
      ∃ vP xP, mPrev.hwVal unspecified envHw M0 = some vP ∧ FP.ofVal .fp32 vP = some xP ∧
        ((xP = ⊥ ∧ |sHw - sEx| ≤ ηRes.toField * sEx + (2 : ℝ) ^ (-124 : ℤ)) ∨
         (∃ vC xC, mCur.hwVal unspecified envHw M0 = some vC ∧ FP.ofVal .fp32 vC = some xC ∧
           |sHw - sEx| ≤ (ηRes.toField + ηM.toField * deltaMaxVal xP xC) * sEx + (2 : ℝ) ^ (-124 : ℤ))))

/-- Extract option-lifted error, non-negativity, `2 * mBound` upper bound, and no-drop condition
from `RescaleHolds` whenever `shiftVal ... sTerm = some vE`. -/
theorem RescaleHolds.errOpt {sites : List Nat} {ftz : Bool} {mBound : ℕ} {ηRes ηM : Dy}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur sTerm : SymTerm}
    (hRes : RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur sTerm)
    {vE : Val ℝ} (hvE : shiftVal sites unspecified envS envHw M0 sTerm = some vE) :
    ∃ sEx sHw : ℝ, ∃ vH : Val ℝ,
      sTerm.hwVal unspecified envHw M0 = some vH ∧
      FP.ofVal .fp32 vE = some (sEx : ExtReal ℝ) ∧
      FP.ofVal .fp32 vH = some (sHw : ExtReal ℝ) ∧
      0 ≤ sEx ∧ sEx ≤ 1 ∧
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      0 ≤ deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) ∧
      deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) ≤ (2 * mBound : ℕ) ∧
      |sHw - sEx| ≤
        (ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * sEx +
        (2 : ℝ) ^ (-124 : ℤ) := by
  obtain ⟨sEx, sHw, vH, hsHw, hofE, hofH, hs0, hs1, vP, xP, hvP, hofP, hCases⟩ := hRes.2.2.2.2.2 vE hvE
  rcases hCases with ⟨rfl, herr⟩ | ⟨vC, xC, hvC, hofC, herr⟩
  · have hD0 : deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) = 0 := by
      unfold deltaMaxOpt; rw [hvP]; simp only [Option.bind_some, hofP]
      cases (mCur.hwVal unspecified envHw M0).bind (FP.ofVal .fp32) <;> rfl
    refine ⟨sEx, sHw, vH, hsHw, hofE, hofH, hs0, hs1, ?_, by rw [hD0], by rw [hD0]; positivity,
      by rw [hD0, mul_zero, add_zero]; exact herr⟩
    intro _ vP' hvP'; rw [hvP, Option.some.injEq] at hvP'; subst hvP'; exact hofP
  · have hDEq : deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) = deltaMaxVal xP xC := by
      unfold deltaMaxOpt; rw [hvP, hvC]; simp only [Option.bind_some, hofP, hofC]
    obtain ⟨xP', hofP', hokP⟩ := hRes.2.2.1 vP hvP
    obtain ⟨xC', hofC', hokC⟩ := hRes.2.2.2.1 vC hvC
    obtain ⟨xP2, xC2, hofP2, hofC2, hle⟩ := hRes.2.2.2.2.1 vP vC hvP hvC
    rw [hofP, Option.some.injEq] at hofP' hofP2; subst hofP'; subst hofP2
    rw [hofC, Option.some.injEq] at hofC' hofC2; subst hofC'; subst hofC2
    have hDM0 : 0 ≤ deltaMaxVal xP xC := by
      unfold deltaMaxVal
      rcases hokP with rfl | ⟨mp, rfl, _, _⟩ <;> rcases hokC with rfl | ⟨mc, rfl, _, _⟩
      · exact le_rfl
      · exact le_rfl
      · exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
      · have : mp ≤ mc := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle)
        dsimp only; linarith
    have hDMLe : deltaMaxVal xP xC ≤ (2 * mBound : ℕ) := by
      unfold deltaMaxVal
      rcases hokP with rfl | ⟨mp, rfl, hmp, _⟩ <;> rcases hokC with rfl | ⟨mc, rfl, hmc, _⟩
      · dsimp only; positivity
      · dsimp only; positivity
      · dsimp only; positivity
      · have h1 := (abs_le.mp hmp).1; have h2 := (abs_le.mp hmc).2; dsimp only; push_cast; linarith
    refine ⟨sEx, sHw, vH, hsHw, hofE, hofH, hs0, hs1, ?_, by rwa [hDEq], by rwa [hDEq], by rwa [hDEq]⟩
    intro hNone; rw [hvC] at hNone; cases hNone

/-- Tight decidable check for `rule_shift_ex2Rescale` (`mBound ≤ 2^24`, `2^-126 ≤ cLo ≤ cHi ≤ 2`,
`(2049/1024) · 2^-24 · cHi · (2 · mBound) + (cHi + 2) · 2^-124 ≤ 1/64`,
`ηRes ≥ (81/16) · 2^-24`, `ηM ≥ (45/32) · 2^-24 · cHi`). -/
def checkEx2Rescale (mBound : ℕ) (eC : DyEst) (ηRes ηM : Dy) : Bool :=
  let dMax : Dy := Dy.ofInt (2 * mBound)
  let deltaMax : Dy := (((Dy.ofInt 2049).mul (Dy.pow2 (-34))).mul (eC.hi.mul dMax)).add
    ((eC.hi.add (Dy.ofInt 2)).mul (Dy.pow2 (-124)))
  let etaResReq : Dy := (Dy.ofInt 81).mul (Dy.pow2 (-28))
  let etaMReq : Dy := ((Dy.ofInt 45).mul (Dy.pow2 (-29))).mul eC.hi
  mBound ≤ 2 ^ 24 && eC.valid && (Dy.pow2 (-126)).le eC.lo && eC.hi.le (Dy.ofInt 2) &&
  eC.rel.m == 0 && eC.abs.m == 0 &&
  deltaMax.le (Dy.pow2 (-6)) &&
  etaResReq.le ηRes && etaMReq.le ηM

private theorem ex2Rescale_finite_core {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    (ftz ftzEx : Bool) {mBound : ℕ} (hm : mBound ≤ 2 ^ 24) {mp mc c cHi ηRes ηM : ℝ}
    (hmpAbs : |mp| ≤ (mBound : ℝ)) (hmcAbs : |mc| ≤ (mBound : ℝ))
    (hle : mp ≤ mc) (hcLo : (2 : ℝ) ^ (-126 : ℤ) ≤ c) (hcHi : c ≤ cHi) (hcHi2 : cHi ≤ 2)
    (hDeltaMax : (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (cHi * (2 * (mBound : ℝ))) +
      (cHi + 2) * (2 : ℝ) ^ (-124 : ℤ) ≤ 1 / 64)
    (hEtaRes : (81 / 16 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤ ηRes)
    (hEtaM : (45 / 32 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * cHi ≤ ηM) :
    ∃ dHw pHw rHw : ℝ,
      hwFit .f32 { ftz := ftz } ((flushVal .fp32 ftz mp - flushVal .fp32 ftz mc : ℝ) : ExtReal ℝ) =
        some (dHw : ExtReal ℝ) ∧
      hwFit .f32 { ftz := ftz } ((flushVal .fp32 ftz dHw * flushVal .fp32 ftz c : ℝ) : ExtReal ℝ) =
        some (pHw : ExtReal ℝ) ∧
      FP.fit .f32 { ftz := ftzEx, approx := true }
        ((unspecified.approx1 .ex2 { ftz := ftzEx, approx := true } .f32 (flushVal .fp32 ftzEx pHw) : ℝ) : ExtReal ℝ) =
        some (rHw : ExtReal ℝ) ∧
      0 ≤ Real.exp (((mp - mc) * c) * Real.log 2) ∧
      Real.exp (((mp - mc) * c) * Real.log 2) ≤ 1 ∧
      |rHw - Real.exp (((mp - mc) * c) * Real.log 2)| ≤
        (ηRes + ηM * (mc - mp)) * Real.exp (((mp - mc) * c) * Real.log 2) + (2 : ℝ) ^ (-124 : ℤ) := by
  have hcPos : 0 < c := lt_of_lt_of_le (zpow_pos (by norm_num) _) hcLo
  have hcHiPos : 0 < cHi := lt_of_lt_of_le hcPos hcHi
  have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
  have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]
    split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ) := by
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    simp only [fitEta, roundEta, hemin, hp]
    split_ifs <;> norm_num
  have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by
    simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
  have hd0 : 0 ≤ mc - mp := by linarith
  have hdMax : mc - mp ≤ 2 * (mBound : ℝ) := by
    have h1 := (abs_le.mp hmpAbs).1
    have h2 := (abs_le.mp hmcAbs).2
    linarith
  have hmLe24 : (mBound : ℝ) ≤ (2 : ℝ) ^ (24 : ℤ) := by norm_num; exact_mod_cast hm
  have hflC : flushVal .fp32 ftz c = c := by
    unfold flushVal
    have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |c| := by
      rw [abs_of_pos hcPos, show FloatFormat.fp32.emin = -126 by decide]; exact hcLo
    split_ifs with h
    · linarith
    · rfl
  have hmaxF127 : (2 : ℝ) ^ (127 : ℤ) ≤ FloatFormat.fp32.maxFinite := two_zpow_le_fp32_maxFinite le_rfl
  -- Step 1: `dIn = flush(mp) - flush(mc)`
  set dIn : ℝ := flushVal .fp32 ftz mp - flushVal .fp32 ftz mc
  have hdInDiff : |dIn - (mp - mc)| ≤ (2 : ℝ) ^ (-125 : ℤ) := by
    have h1 := hflBound mp; have h2 := hflBound mc
    have h3 : dIn - (mp - mc) = (flushVal .fp32 ftz mp - mp) - (flushVal .fp32 ftz mc - mc) := by simp [dIn]; ring
    rw [h3]; have h4 := abs_sub (flushVal .fp32 ftz mp - mp) (flushVal .fp32 ftz mc - mc)
    have h5 : (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-126 : ℤ) = (2 : ℝ) ^ (-125 : ℤ) := by norm_num
    linarith
  have hdInAbs : |dIn| ≤ (mc - mp) + (2 : ℝ) ^ (-125 : ℤ) := by
    have := abs_sub_abs_le_abs_sub dIn (mp - mc)
    rw [show |mp - mc| = mc - mp by rw [abs_of_nonpos (by linarith)]; ring] at this
    linarith
  have hdInMax : |dIn| ≤ FloatFormat.fp32.maxFinite := by
    have hconst : 2 * (2 : ℝ) ^ (24 : ℤ) + (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ (127 : ℤ) := by norm_num
    linarith
  obtain ⟨dHw, hdHw⟩ := hwFit_some_of_abs_le .f32 ftz hdInMax
  have hdRound := abs_hwFit_sub_le .f32 { ftz := ftz } hdHw hdInMax
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hdRound
  have hdHwDiff : |dHw - (mp - mc)| ≤ (2 : ℝ) ^ (-24 : ℤ) * (mc - mp) + (2 : ℝ) ^ (-124 : ℤ) := by
    have htri := abs_sub_le dHw dIn (mp - mc)
    have hmul : (2 : ℝ) ^ (-24 : ℤ) * |dIn| ≤ (2 : ℝ) ^ (-24 : ℤ) * (mc - mp) + (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-125 : ℤ) := by
      have := mul_le_mul_of_nonneg_left hdInAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
      linarith
    have hconst : (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-125 : ℤ) + ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) +
        (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ (-124 : ℤ) := by norm_num
    linarith
  -- Step 2: `pIn = flush(dHw) * c`
  set pIn : ℝ := flushVal .fp32 ftz dHw * c
  have hpInDiff : |pIn - (mp - mc) * c| ≤ ((2 : ℝ) ^ (-24 : ℤ) * (mc - mp) + (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c := by
    have heq : pIn - (mp - mc) * c = (flushVal .fp32 ftz dHw - (mp - mc)) * c := by simp [pIn]; ring
    rw [heq, abs_mul, abs_of_pos hcPos]
    have htri := abs_sub_le (flushVal .fp32 ftz dHw) dHw (mp - mc)
    have hflD := hflBound dHw
    exact mul_le_mul_of_nonneg_right (by linarith) hcPos.le
  have hpInAbs : |pIn| ≤ (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((mc - mp) * c) + ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c := by
    have := abs_sub_abs_le_abs_sub pIn ((mp - mc) * c)
    have habs : |(mp - mc) * c| = (mc - mp) * c := by
      rw [abs_mul, abs_of_pos hcPos, show |mp - mc| = mc - mp by rw [abs_of_nonpos (by linarith)]; ring]
    rw [habs] at this
    linarith
  have hdMulC : (mc - mp) * c ≤ cHi * (2 * (mBound : ℝ)) := by
    have h1 : (mc - mp) * c ≤ (2 * (mBound : ℝ)) * c := mul_le_mul_of_nonneg_right hdMax hcPos.le
    have h2 : (2 * (mBound : ℝ)) * c ≤ (2 * (mBound : ℝ)) * cHi :=
      mul_le_mul_of_nonneg_left hcHi (by positivity)
    linarith
  have hcPow26 : cHi * (2 * (mBound : ℝ)) ≤ (2 : ℝ) ^ (26 : ℤ) := by
    have h1 : cHi * (2 * (mBound : ℝ)) ≤ 2 * (2 * (2 : ℝ) ^ (24 : ℤ)) := by nlinarith
    have h2 : (2 : ℝ) * (2 * (2 : ℝ) ^ (24 : ℤ)) = (2 : ℝ) ^ (26 : ℤ) := by norm_num
    linarith
  have hpInMax : |pIn| ≤ FloatFormat.fp32.maxFinite := by
    have h1 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((mc - mp) * c) ≤ (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (26 : ℤ) :=
      mul_le_mul_of_nonneg_left (hdMulC.trans hcPow26) (by positivity)
    have h2 : ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c ≤ ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * 2 :=
      mul_le_mul_of_nonneg_left (hcHi.trans hcHi2) (by positivity)
    have h3 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (26 : ℤ) + ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * 2 ≤
        (2 : ℝ) ^ (127 : ℤ) := by norm_num
    linarith
  obtain ⟨pHw, hpHw⟩ := hwFit_some_of_abs_le .f32 ftz hpInMax
  have hpRound := abs_hwFit_sub_le .f32 { ftz := ftz } hpHw hpInMax
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hpRound
  set δ : ℝ := (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ((mc - mp) * cHi) + (cHi + 2) * (2 : ℝ) ^ (-124 : ℤ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδLe64 : δ ≤ 1 / 64 := by
    have h1 : (mc - mp) * cHi ≤ cHi * (2 * (mBound : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hdMax hcHiPos.le; linarith
    have h2 : (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ((mc - mp) * cHi) ≤
        (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (cHi * (2 * (mBound : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    dsimp only [δ]; linarith
  have hδLe : δ ≤ 1 / 16 := hδLe64.trans (by norm_num)
  have hpHwDiff : |pHw - (mp - mc) * c| ≤ δ := by
    have htri := abs_sub_le pHw pIn ((mp - mc) * c)
    have hmul : (2 : ℝ) ^ (-24 : ℤ) * |pIn| ≤
        (2 : ℝ) ^ (-24 : ℤ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((mc - mp) * c) +
        (2 : ℝ) ^ (-24 : ℤ) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c := by
      have := mul_le_mul_of_nonneg_left hpInAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
      linarith
    have hCoeff : (2 : ℝ) ^ (-24 : ℤ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-24 : ℤ) ≤
        (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    have hTerm1 : ((2 : ℝ) ^ (-24 : ℤ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-24 : ℤ)) * ((mc - mp) * c) ≤
        (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ((mc - mp) * cHi) := by
      have hA := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hd0 hcPos.le)
      have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcHi hd0) (by positivity : (0 : ℝ) ≤ (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ))
      exact hA.trans hB
    have hTerm2 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c +
        ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) ≤ (cHi + 2) * (2 : ℝ) ^ (-124 : ℤ) := by
      have hc1 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c ≤
          (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * cHi :=
        mul_le_mul_of_nonneg_left hcHi (by positivity)
      have hc2 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) ≤
          (3 / 2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) := by norm_num
      have hc3 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * cHi ≤
          (3 / 2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) * cHi :=
        mul_le_mul_of_nonneg_right hc2 hcHiPos.le
      have hc4 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) * cHi + ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) ≤
          (2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) := by
        have hm := mul_le_mul_of_nonneg_left hcHi2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ))
        have hc5 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) * 2 + ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) ≤
            (2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) := by norm_num
        linarith only [hm, hc5]
      calc (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c +
            ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ))
          ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) * cHi + ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) :=
            add_le_add (hc1.trans hc3) le_rfl
        _ = cHi * (2 : ℝ) ^ (-124 : ℤ) +
            ((1 / 2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) * cHi + ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ))) := by ring
        _ ≤ cHi * (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) * (2 : ℝ) ^ (-124 : ℤ) := add_le_add le_rfl hc4
        _ = (cHi + 2) * (2 : ℝ) ^ (-124 : ℤ) := by ring
    have hStep1 : |pHw - (mp - mc) * c| ≤
        (2 : ℝ) ^ (-24 : ℤ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((mc - mp) * c) +
        (2 : ℝ) ^ (-24 : ℤ) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c +
        ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) +
        ((2 : ℝ) ^ (-24 : ℤ) * (mc - mp) + (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c := by
      have hA : |pHw - pIn| ≤ (2 : ℝ) ^ (-24 : ℤ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((mc - mp) * c) +
          (2 : ℝ) ^ (-24 : ℤ) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c +
          ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) :=
        hpRound.trans (add_le_add hmul hfitEtaLe)
      exact htri.trans (add_le_add hA hpInDiff)
    have hStep2 : (2 : ℝ) ^ (-24 : ℤ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((mc - mp) * c) +
        (2 : ℝ) ^ (-24 : ℤ) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c +
        ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) +
        ((2 : ℝ) ^ (-24 : ℤ) * (mc - mp) + (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c =
        ((2 : ℝ) ^ (-24 : ℤ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-24 : ℤ)) * ((mc - mp) * c) +
        ((1 + (2 : ℝ) ^ (-24 : ℤ)) * ((2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * c +
          ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ))) := by ring
    exact hStep1.trans (hStep2.le.trans (add_le_add hTerm1 hTerm2))
  -- Step 3: `ex2.approx.ftz(pHw)` via tight `ex2_approx_hw_le` with `rExp = (90/89) * ln2Hi * (δ + 2^-126)`!
  set ln2C : ℝ := 6931471808 / 10000000000
  set rExp : ℝ := (90 / 89 : ℝ) * ln2C * (δ + (2 : ℝ) ^ (-126 : ℤ))
  have hrExp0 : 0 ≤ rExp := by dsimp only [rExp, ln2C]; positivity
  have hrExp88 : rExp ≤ 1 / 88 := by
    have h1 : δ + (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 64 + (2 : ℝ) ^ (-126 : ℤ) := by linarith
    have h2 : (90 / 89 : ℝ) * ln2C * (1 / 64 + (2 : ℝ) ^ (-126 : ℤ)) ≤ 1 / 88 := by norm_num [ln2C]
    have h3 : rExp ≤ (90 / 89 : ℝ) * ln2C * (1 / 64 + (2 : ℝ) ^ (-126 : ℤ)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num [ln2C])
    linarith
  have hrExpMax : rExp ≤ 1 / 16 := hrExp88.trans (by norm_num)
  have hrExpChk : (δ + (2 : ℝ) ^ (-126 : ℤ)) * ln2C * (1 + rExp) ≤ rExp := by
    have htSmall : (δ + (2 : ℝ) ^ (-126 : ℤ)) * ln2C ≤ 1 / 90 := by
      have h1 : (1 / 64 + (2 : ℝ) ^ (-126 : ℤ)) * ln2C ≤ 1 / 90 := by norm_num [ln2C]
      have h2 := mul_le_mul_of_nonneg_right (by linarith : δ + (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 64 + (2 : ℝ) ^ (-126 : ℤ))
        (by norm_num [ln2C] : (0 : ℝ) ≤ ln2C)
      linarith
    have h1r : 1 + rExp ≤ 90 / 89 := by
      dsimp only [rExp]
      have : (90 / 89 : ℝ) * ((δ + (2 : ℝ) ^ (-126 : ℤ)) * ln2C) ≤ (90 / 89 : ℝ) * (1 / 90) :=
        mul_le_mul_of_nonneg_left htSmall (by norm_num)
      linarith
    have hm := mul_le_mul_of_nonneg_left h1r (by positivity : (0 : ℝ) ≤ (δ + (2 : ℝ) ^ (-126 : ℤ)) * ln2C)
    exact hm.trans_eq (by dsimp only [rExp]; ring)
  have hArgLe0 : (mp - mc) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcPos.le
  obtain ⟨rHw, hrHw, hrErr⟩ := ex2_approx_hw_le hisa ftzEx hδ0 hδLe hrExp0 hrExpMax hrExpChk (hArgLe0.trans zero_le_one) hpHwDiff
  have hexpPos : 0 < Real.exp (((mp - mc) * c) * Real.log 2) := Real.exp_pos _
  have hexpLe1 : Real.exp (((mp - mc) * c) * Real.log 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hArgLe0 hlog2Pos.le)
  have hRelStep : rExp + (5001 / 1000 : ℝ) * (1 + rExp) * (2 : ℝ) ^ (-24 : ℤ) ≤ ηRes + ηM * (mc - mp) := by
    have hcM : (90 / 89 : ℝ) * ln2C * ((2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) ≤ (45 / 32 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
      norm_num [ln2C]
    have hPartM : (90 / 89 : ℝ) * ln2C * ((2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ((mc - mp) * cHi)) ≤ ηM * (mc - mp) := by
      have h1 := mul_le_mul_of_nonneg_right hcM (mul_nonneg hd0 hcHiPos.le)
      have h2 := mul_le_mul_of_nonneg_right hEtaM hd0
      linarith
    have hPartC : (90 / 89 : ℝ) * ln2C * ((cHi + 2) * (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) ≤
        (1 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
      have h1 : (cHi + 2) * (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ) ≤
          (2 + 2) * (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ) := by
        have := mul_le_mul_of_nonneg_right (by linarith : cHi + 2 ≤ 2 + 2) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-124 : ℤ))
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num [ln2C] : (0 : ℝ) ≤ (90 / 89 : ℝ) * ln2C)
      have h3 : (90 / 89 : ℝ) * ln2C * ((2 + 2) * (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) ≤
          (1 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num [ln2C]
      linarith
    have hPartUlp : (5001 / 1000 : ℝ) * (1 + rExp) * (2 : ℝ) ^ (-24 : ℤ) ≤ (5059 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
      have h1 : (5001 / 1000 : ℝ) * (1 + rExp) ≤ 5059 / 1000 := by linarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hSplitR : rExp = (90 / 89 : ℝ) * ln2C * ((2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ((mc - mp) * cHi)) +
        (90 / 89 : ℝ) * ln2C * ((cHi + 2) * (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) := by
      dsimp only [rExp, δ]; ring
    have h81 : (1 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (5059 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤
        (81 / 16 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    calc rExp + (5001 / 1000 : ℝ) * (1 + rExp) * (2 : ℝ) ^ (-24 : ℤ)
        = (90 / 89 : ℝ) * ln2C * ((2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ((mc - mp) * cHi)) +
          ((90 / 89 : ℝ) * ln2C * ((cHi + 2) * (2 : ℝ) ^ (-124 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) +
           (5001 / 1000 : ℝ) * (1 + rExp) * (2 : ℝ) ^ (-24 : ℤ)) := by rw [hSplitR]; ring
      _ ≤ ηM * (mc - mp) + ((1 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (5059 / 1000 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) :=
          add_le_add hPartM (add_le_add hPartC hPartUlp)
      _ ≤ ηM * (mc - mp) + (81 / 16 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := add_le_add le_rfl h81
      _ = (81 / 16 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + ηM * (mc - mp) := by ring
      _ ≤ ηRes + ηM * (mc - mp) := add_le_add hEtaRes le_rfl
  refine ⟨dHw, pHw, rHw, hdHw, by simpa only [hflC] using hpHw, hrHw, hexpPos.le, hexpLe1, ?_⟩
  have h125 : (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ (-124 : ℤ) := by norm_num
  exact hrErr.trans (add_le_add (mul_le_mul_of_nonneg_right hRelStep hexpPos.le) h125)

/-- Rule: raw rescale factor `ex2.approx{.ftz}.f32(mul{.ftz}(sub{.ftz}(mPrev, mCur), c))` (`comm = false`)
or `ex2.approx{.ftz}.f32(mul{.ftz}(c, sub{.ftz}(mPrev, mCur)))` (`comm = true`), where `mPrev` and `mCur`
agree between shift and hardware readings (`mPrev ≤ mCur`). -/
theorem rule_shift_ex2Rescale_raw {sites : List Nat} {ftz comm : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur cTerm : SymTerm} {eC : DyEst} {ηRes ηM : Dy}
    (hnmEx2 : readsMath (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32)
      (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur)
       else .app2 (.fbin .mul { ftz := ftz } .f32) (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) cTerm)) = false)
    (hnmMul : readsMath
      (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur)
       else .app2 (.fbin .mul { ftz := ftz } .f32) (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) cTerm) = false)
    (hnmSub : readsMath (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) = false)
    (hchk : checkEx2Rescale mBound eC ηRes ηM = true)
    (hPrevEq : shiftVal sites unspecified envS envHw M0 mPrev = mPrev.hwVal unspecified envHw M0)
    (hCurEq : shiftVal sites unspecified envS envHw M0 mCur = mCur.hwVal unspecified envHw M0)
    (hPrevOk : MaxHwOk ftz mBound unspecified envHw M0 mPrev)
    (hCurOk : MaxHwOk ftz mBound unspecified envHw M0 mCur)
    (hMono : ∀ vP vC, mPrev.hwVal unspecified envHw M0 = some vP → mCur.hwVal unspecified envHw M0 = some vC →
      ∃ xP xC : ExtReal ℝ, FP.ofVal .fp32 vP = some xP ∧ FP.ofVal .fp32 vC = some xC ∧ xP ≤ xC)
    (hC : ShiftDyHolds sites eC unspecified envS envHw M0 .fp32 cTerm) :
    RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur
      (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32)
        (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur)
         else .app2 (.fbin .mul { ftz := ftz } .f32) (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) cTerm)) := by
  simp only [checkEx2Rescale, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm24, hCValid⟩, hCLo⟩, hCHi2⟩, hCRel0⟩, hCAbs0⟩, hDelta⟩, hEtaRes⟩, hEtaM⟩ := hchk
  have hCLo' : (2 : ℝ) ^ (-126 : ℤ) ≤ eC.lo.toField := by simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hCLo
  have hCHi2' : (eC.hi.toField : ℝ) ≤ 2 := by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hCHi2
  have hEtaRes' : (81 / 16 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤ ηRes.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hEtaRes
    simp only [Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_ofNat] at this
    have hpow : (81 : ℝ) * (2 : ℝ) ^ (-28 : ℤ) = (81 / 16 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    rwa [hpow] at this
  have hEtaM' : (45 / 32 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * eC.hi.toField ≤ ηM.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hEtaM
    simp only [Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_ofNat] at this
    have hpow : (45 : ℝ) * (2 : ℝ) ^ (-29 : ℤ) = (45 / 32 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    rwa [hpow] at this
  have hCLoLeHi : (eC.lo.toField : ℝ) ≤ eC.hi.toField := Dy.le_sound (by simp [DyEst.valid] at hCValid; exact hCValid.2)
  have hCHi0 : (0 : ℝ) ≤ eC.hi.toField := le_trans (zpow_pos (by norm_num) _).le (hCLo'.trans hCLoLeHi)
  refine ⟨le_trans (by positivity) hEtaRes', le_trans (by positivity) hEtaM', hPrevOk, hCurOk, hMono, fun vE hvE => ?_⟩
  obtain ⟨vMul, hvMul, hfEx2⟩ := shiftVal_app1_some hnmEx2 rfl hvE
  have hMulDecomp : ∃ vSub vC,
      shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) = some vSub ∧
      shiftVal sites unspecified envS envHw M0 cTerm = some vC ∧
      (if comm then Fn2.evalVal envS M0 (.fbin .mul { ftz := ftz } .f32) vC vSub = some vMul
       else Fn2.evalVal envS M0 (.fbin .mul { ftz := ftz } .f32) vSub vC = some vMul) := by
    cases comm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hnmMul hvMul ⊢
      obtain ⟨vSub, vC, h1, h2, h3⟩ := shiftVal_app2_some hnmMul hvMul
      exact ⟨vSub, vC, h1, h2, h3⟩
    | true =>
      simp only [↓reduceIte] at hnmMul hvMul ⊢
      obtain ⟨vC, vSub, h1, h2, h3⟩ := shiftVal_app2_some hnmMul hvMul
      exact ⟨vSub, vC, h2, h1, h3⟩
  obtain ⟨vSub, vC, hvSub, hvC, hfMul⟩ := hMulDecomp
  obtain ⟨vP, vC', hvP, hvCur, hfSub⟩ := shiftVal_app2_some hnmSub hvSub
  rw [hPrevEq] at hvP
  rw [hCurEq] at hvCur
  obtain ⟨c, cH, vCH, hcHw, hofCE, hofCH, hcLo, hcHi, hcErr⟩ := hC.2.2 vC hvC
  have hcRelZ : (eC.rel.toField : ℝ) = 0 := by simp [Dy.toField, hCRel0]
  have hcAbsZ : (eC.abs.toField : ℝ) = 0 := by simp [Dy.toField, hCAbs0]
  rw [hcRelZ, hcAbsZ, zero_mul, add_zero] at hcErr
  have hcEq : cH = c := by have := abs_nonpos_iff.mp hcErr; linarith
  rw [hcEq] at hofCH
  have hcGeMin : (2 : ℝ) ^ (-126 : ℤ) ≤ c := hCLo'.trans hcLo
  have hcPos : 0 < c := lt_of_lt_of_le (zpow_pos (by norm_num) _) hcGeMin
  obtain ⟨xP, hofP, hokP⟩ := hPrevOk vP hvP
  obtain ⟨xC, hofCur, hokCur⟩ := hCurOk vC' hvCur
  obtain ⟨xP2, xC2, hofP2, hofC2, hlePC⟩ := hMono vP vC' hvP hvCur
  rw [hofP, Option.some.injEq] at hofP2; subst hofP2
  rw [hofCur, Option.some.injEq] at hofC2; subst hofC2
  have hflC_ext : FP.flushIn .f32 { ftz := ftz } (c : ExtReal ℝ) = (c : ExtReal ℝ) := by
    unfold FP.flushIn; simp only [ExtReal.toReal?_coe, Bool.and_eq_true, decide_eq_true_eq]
    rw [if_neg (by rintro ⟨_, h⟩; rw [abs_of_pos hcPos, show FTy.f32.fmt.emin = -126 by decide] at h; linarith)]
  rcases hokP with rfl | ⟨mp, rfl, hmpAbs, _⟩
  · rcases hokCur with rfl | ⟨mc, rfl, hmcAbs, _⟩
    · rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 vP vC', exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofCur,
        Option.bind_some, Option.bind_some] at hfSub
      simp [FP.bin, FP.sub, FP.add, FP.neg] at hfSub
    · rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 vP vC', exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofCur,
        Option.bind_some, Option.bind_some] at hfSub
      simp only [FP.bin, FP.sub, FP.add, FP.neg, Option.map_some, Option.some.injEq] at hfSub; subst hfSub
      have hvMulBot : vMul = .num FTy.f32.fmt ⊥ := by
        cases comm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hfMul
          rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ⊥) vC, exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]), elem_of_ofVal (ty := .f32) rfl hofCE,
            Option.bind_some, Option.bind_some] at hfMul
          simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf] at hfMul; exact hfMul.symm
        | true =>
          simp only [↓reduceIte] at hfMul
          rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC (.num FTy.f32.fmt ⊥), exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofCE, elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]),
            Option.bind_some, Option.bind_some] at hfMul
          simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf] at hfMul; exact hfMul.symm
      subst hvMulBot
      rw [evalVal_fun1_exact M0 .ex2 { ftz := ftz, approx := true } .f32 (.num FTy.f32.fmt ⊥),
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]), Option.bind_some] at hfEx2
      simp only [FP.un, Option.map_some, Option.some.injEq] at hfEx2; subst hfEx2
      have hSubHw : (SymTerm.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur).hwVal
          unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hvP, hvCur]
        simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofCur,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
        rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl]
        rw [show FP.bin (𝕜 := ℝ) .sub ⊥ ((flushVal FTy.f32.fmt ftz mc : ℝ) : ExtReal ℝ) = some ⊥ from rfl]
        simp [hwFit, FP.fit, roundBy, FTy.fmt]
      have hMulHw : (if comm then SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur)
          else SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) cTerm).hwVal
          unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
        have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
        cases comm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          rw [hSubHw, hcHw]; simp only [Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofBot, elem_of_ofVal (ty := .f32) rfl hofCH,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
          rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hflC_ext]
          simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
        | true =>
          simp only [↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          rw [hcHw, hSubHw]; simp only [Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofCH, elem_of_ofVal (ty := .f32) rfl hofBot,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
          rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hflC_ext]
          simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
      have hEx2Hw : (SymTerm.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32)
          (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur)
           else .app2 (.fbin .mul { ftz := ftz } .f32) (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) cTerm)).hwVal
          unspecified envHw M0 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hMulHw]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn1_hwEvalWithInf_of_some
        have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
        simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
          elem_of_ofVal (ty := .f32) rfl hofBot, Option.bind_eq_bind, Option.bind_some,
          FP.flushIn, ExtReal.toReal?_bot, FP.un, Option.pure_def, approxLane, ExtReal.toReal?_coe, Option.map_some]
        have hfit0 : FP.fit (𝕜 := ℝ) .f32 { ftz := ftz, approx := true } ((0 : ℝ) : ExtReal ℝ) =
            some ((0 : ℝ) : ExtReal ℝ) := by
          unfold FP.fit; dsimp only; simp only [ExtReal.toReal?_coe, FTy.fmt]
          rw [if_pos (Or.inl ⟨Or.inl trivial, by simp only [abs_zero, FP.halfSubnormal]; positivity⟩)]
        rw [hfit0]; rfl
      refine ⟨0, 0, .num .fp32 ((0 : ℝ) : ExtReal ℝ), hEx2Hw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
        le_rfl, zero_le_one, vP, ⊥, hvP, hofP, Or.inl ⟨rfl, by simp only [sub_self, abs_zero, mul_zero, zero_add]; positivity⟩⟩
  · rcases hokCur with rfl | ⟨mc, rfl, hmcAbs, _⟩
    · exact absurd hlePC (not_le_of_gt (WithBot.bot_lt_coe _))
    · have hleR : mp ≤ mc := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hlePC)
      have hDelta' : (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (eC.hi.toField * (2 * (mBound : ℝ))) +
          (eC.hi.toField + 2) * (2 : ℝ) ^ (-124 : ℤ) ≤ 1 / 64 := by
        have := Dy.le_sound (𝕜 := ℝ) hDelta
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, Nat.cast_mul,
          Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
        have hpow : (2049 : ℝ) * (2 : ℝ) ^ (-34 : ℤ) = (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
        rw [hpow] at this; norm_num at this ⊢; linarith
      obtain ⟨dHw, pHw, rHw, hdHw, hpHw, hrHw, hexp0, hexp1, hErr⟩ :=
        ex2Rescale_finite_core hisa ftz ftz hm24 hmpAbs hmcAbs hleR hcGeMin hcHi hCHi2' hDelta' hEtaRes' hEtaM'
      rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 vP vC', exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofCur,
        Option.bind_some, Option.bind_some] at hfSub
      simp only [FP.bin, FP.sub, Option.map_some, Option.some.injEq] at hfSub; subst hfSub
      have hvMulEq : vMul = .num FTy.f32.fmt (((mp - mc) * c : ℝ) : ExtReal ℝ) := by
        cases comm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hfMul
          rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ((mp - mc : ℝ) : ExtReal ℝ)) vC,
            exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ((mp - mc : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]),
            elem_of_ofVal (ty := .f32) rfl hofCE, Option.bind_some, Option.bind_some] at hfMul
          simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfMul; exact hfMul.symm
        | true =>
          simp only [↓reduceIte] at hfMul
          rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC (.num FTy.f32.fmt ((mp - mc : ℝ) : ExtReal ℝ)),
            exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofCE,
            elem_of_ofVal (ty := .f32) (x := ((mp - mc : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]),
            Option.bind_some, Option.bind_some] at hfMul
          simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfMul
          rw [mul_comm c (mp - mc)] at hfMul; exact hfMul.symm
      subst hvMulEq
      rw [evalVal_fun1_exact M0 .ex2 { ftz := ftz, approx := true } .f32 (.num FTy.f32.fmt (((mp - mc) * c : ℝ) : ExtReal ℝ)),
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := (((mp - mc) * c : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]), Option.bind_some] at hfEx2
      simp only [FP.un, Option.map_some, Option.some.injEq] at hfEx2
      rw [show Spec.Transcendental.exp (((mp - mc) * c) * Spec.Transcendental.log 2) =
        Real.exp (((mp - mc) * c) * Real.log 2) from rfl] at hfEx2
      subst hfEx2
      have hSubHw : (SymTerm.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur).hwVal
          unspecified envHw M0 = some (.num .fp32 (dHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hvP, hvCur]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofCur,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
        simp only [FP.bin, FP.sub, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
        rw [hdHw]; rfl
      have hMulHw : (if comm then SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur)
          else SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) cTerm).hwVal
          unspecified envHw M0 = some (.num .fp32 (pHw : ExtReal ℝ)) := by
        have hofD : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (dHw : ExtReal ℝ)) = some (dHw : ExtReal ℝ) := by simp [FP.ofVal]
        cases comm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          rw [hSubHw, hcHw]; simp only [Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofD, elem_of_ofVal (ty := .f32) rfl hofCH,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
          simp only [FP.bin, FP.mul, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
          rw [hpHw]; rfl
        | true =>
          simp only [↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          rw [hcHw, hSubHw]; simp only [Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofCH, elem_of_ofVal (ty := .f32) rfl hofD,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
          simp only [FP.bin, FP.mul, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
          rw [mul_comm (flushVal .fp32 ftz c) (flushVal .fp32 ftz dHw), hpHw]; rfl
      have hEx2Hw : (SymTerm.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32)
          (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur)
           else .app2 (.fbin .mul { ftz := ftz } .f32) (.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCur) cTerm)).hwVal
          unspecified envHw M0 = some (.num .fp32 (rHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hMulHw]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn1_hwEvalWithInf_of_some
        have hofP : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (pHw : ExtReal ℝ)) = some (pHw : ExtReal ℝ) := by simp [FP.ofVal]
        simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
          elem_of_ofVal (ty := .f32) rfl hofP, Option.bind_eq_bind, Option.bind_some, flushIn_coe]
        simp only [FP.un, Option.bind_some, Option.pure_def, approxLane, ExtReal.toReal?_coe,
          show FTy.f32.fmt = FloatFormat.fp32 from rfl, hrHw, Option.map_some]
      refine ⟨Real.exp (((mp - mc) * c) * Real.log 2), rHw, .num .fp32 (rHw : ExtReal ℝ), hEx2Hw,
        by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal], hexp0, hexp1,
        vP, (mp : ExtReal ℝ), hvP, hofP, Or.inr ⟨vC', (mc : ExtReal ℝ), hvCur, hofCur,
          by simpa [deltaMaxVal] using hErr⟩⟩

private theorem ofVal_fp32_one :
    FP.ofVal (𝕜 := ℝ) .fp32 (.int 1065353216) = some ((1 : ℝ) : ExtReal ℝ) := by
  have h := decodeDy_sound (𝕜 := ℝ) (F := .fp32) (z := 1065353216) (d := ⟨8388608, -23⟩) (by decide)
  have h1 : ((⟨8388608, -23⟩ : Dy).toField : ℝ) = 1 := by norm_num [Dy.toField]
  rwa [h1] at h

/-- Rule: guarded rescale factor `selp (mPrev == -inf) 1.0 rawRescale` (used when `mPrev` may be `-∞`,
avoiding `-∞ - (-∞)` NaN and selecting exact `1.0` when `mPrev = -∞`). -/
theorem rule_shift_ex2Rescale_guarded {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur rawS : SymTerm} {cmp : Cmp} {uo : Bool} {ηRes ηM : Dy}
    (hcmp : cmp = .eq ∨ cmp = .ne)
    (hPrevEq : shiftVal sites unspecified envS envHw M0 mPrev = mPrev.hwVal unspecified envHw M0)
    (hraw : RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur rawS) :
    RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur
      (.app3 .selp (.app2 (.fsetp cmp uo .f32 false) mPrev (.const 4286578688))
        (if cmp == .eq then .const 1065353216 else rawS)
        (if cmp == .eq then rawS else .const 1065353216)) := by
  have h10 : FP.ofVal (𝕜 := ℝ) .fp32 (.int 1065353216) = some ((1 : ℝ) : ExtReal ℝ) := ofVal_fp32_one
  refine ⟨hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2.1, hraw.2.2.2.2.1, fun vE hvE => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvE
  obtain ⟨vm, vinf, hvm, hvinf, hf⟩ := shiftVal_app2_some rfl hcv
  rw [hPrevEq] at hvm
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvinf; subst hvinf
  obtain ⟨xm, hofM, hokM⟩ := hraw.2.2.1 vm hvm
  rw [evalVal_fsetp_f32 envS M0 cmp uo hofM ofVal_fp32_negInf, Option.some.injEq] at hf; subst hf
  have hcvHw : (SymTerm.app2 (.fsetp cmp uo .f32 false) mPrev (.const 4286578688)).hwVal
      unspecified envHw M0 = some (.int (if cmp.eval xm ⊥ then 1 else 0)) := by
    conv_lhs => unfold SymTerm.hwVal
    rw [hvm]
    simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    exact evalVal_fsetp_f32 envHw M0 cmp uo hofM ofVal_fp32_negInf
  rcases hokM with rfl | ⟨r, rfl, _, _⟩
  · have hbr' : shiftVal sites unspecified envS envHw M0 (.const 1065353216) = some vE := by
      rcases hcmp with rfl | rfl <;> simpa [Cmp.eval] using hbr
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hbr'; subst hbr'
    have hHw : (SymTerm.app3 .selp (.app2 (.fsetp cmp uo .f32 false) mPrev (.const 4286578688))
        (if cmp == .eq then .const 1065353216 else rawS)
        (if cmp == .eq then rawS else .const 1065353216)).hwVal unspecified envHw M0 = some (.int 1065353216) := by
      rw [SymTerm.hwVal, hcvHw]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rcases hcmp with rfl | rfl <;> simp [Cmp.eval, SymTerm.hwVal]
    refine ⟨1, 1, .int 1065353216, hHw, h10, h10, zero_le_one, le_rfl,
      vm, ⊥, hvm, hofM, Or.inl ⟨rfl, by simp only [sub_self, abs_zero, mul_one]; have := hraw.1; positivity⟩⟩
  · have hne : (r : ExtReal ℝ) ≠ ⊥ := WithBot.coe_ne_bot
    have hbr' : shiftVal sites unspecified envS envHw M0 rawS = some vE := by
      rcases hcmp with rfl | rfl <;> simpa [Cmp.eval, hne] using hbr
    obtain ⟨sEx, sHw, vH, hHwRaw, rest⟩ := hraw.2.2.2.2.2 vE hbr'
    have hHw : (SymTerm.app3 .selp (.app2 (.fsetp cmp uo .f32 false) mPrev (.const 4286578688))
        (if cmp == .eq then .const 1065353216 else rawS)
        (if cmp == .eq then rawS else .const 1065353216)).hwVal unspecified envHw M0 = some vH := by
      rw [SymTerm.hwVal, hcvHw]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rcases hcmp with rfl | rfl <;> simpa [Cmp.eval, hne] using hHwRaw
    exact ⟨sEx, sHw, vH, hHw, rest⟩

/-- Rule: Hopper rescale factor `ex2.approx[ftzEx](mul[ftz](c, sub[ftz](mPrev, selp (mCur == -∞) 0 mCur)))`
(or commuted when `comm = false`), where `mPrev` and `mCur` agree between shift and hardware readings
with `mPrev ≤ mCur`. Replaces `mCur = -∞` by `0`, avoiding `-∞ - (-∞)` NaN and evaluating to `0`
whenever `mPrev = -∞`! -/
theorem rule_shift_ex2Rescale_selpCur {sites : List Nat} {ftz ftzEx comm uo : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur cTerm : SymTerm} {eC : DyEst} {ηRes ηM : Dy}
    (hnmEx2 : readsMath
      (let mCurSel := SymTerm.app3 .selp (.app2 (.fsetp .eq uo .f32 false) mCur (.const 4286578688)) (.const 0) mCur
       let subT := SymTerm.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCurSel
       .app1 (.fun1 .ex2 { ftz := ftzEx, approx := true } .f32)
         (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm subT
          else .app2 (.fbin .mul { ftz := ftz } .f32) subT cTerm)) = false)
    (hnmMul : readsMath
      (let mCurSel := SymTerm.app3 .selp (.app2 (.fsetp .eq uo .f32 false) mCur (.const 4286578688)) (.const 0) mCur
       let subT := SymTerm.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCurSel
       if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm subT
       else .app2 (.fbin .mul { ftz := ftz } .f32) subT cTerm) = false)
    (hnmSub : readsMath
      (let mCurSel := SymTerm.app3 .selp (.app2 (.fsetp .eq uo .f32 false) mCur (.const 4286578688)) (.const 0) mCur
       .app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCurSel) = false)
    (hchk : checkEx2Rescale mBound eC ηRes ηM = true)
    (hPrevEq : shiftVal sites unspecified envS envHw M0 mPrev = mPrev.hwVal unspecified envHw M0)
    (hCurEq : shiftVal sites unspecified envS envHw M0 mCur = mCur.hwVal unspecified envHw M0)
    (hPrevOk : MaxHwOk ftz mBound unspecified envHw M0 mPrev)
    (hCurOk : MaxHwOk ftz mBound unspecified envHw M0 mCur)
    (hMono : ∀ vP vC, mPrev.hwVal unspecified envHw M0 = some vP → mCur.hwVal unspecified envHw M0 = some vC →
      ∃ xP xC : ExtReal ℝ, FP.ofVal .fp32 vP = some xP ∧ FP.ofVal .fp32 vC = some xC ∧ xP ≤ xC)
    (hC : ShiftDyHolds sites eC unspecified envS envHw M0 .fp32 cTerm) :
    let mCurSel := SymTerm.app3 .selp (.app2 (.fsetp .eq uo .f32 false) mCur (.const 4286578688)) (.const 0) mCur
    let subT := SymTerm.app2 (.fbin .sub { ftz := ftz } .f32) mPrev mCurSel
    RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur
      (.app1 (.fun1 .ex2 { ftz := ftzEx, approx := true } .f32)
        (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm subT
         else .app2 (.fbin .mul { ftz := ftz } .f32) subT cTerm)) := by
  intro mCurSel subT
  simp only [checkEx2Rescale, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm24, hCValid⟩, hCLo⟩, hCHi2⟩, hCRel0⟩, hCAbs0⟩, hDelta⟩, hEtaRes⟩, hEtaM⟩ := hchk
  have hCLo' : (2 : ℝ) ^ (-126 : ℤ) ≤ eC.lo.toField := by simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hCLo
  have hCHi2' : (eC.hi.toField : ℝ) ≤ 2 := by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hCHi2
  have hEtaRes' : (81 / 16 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤ ηRes.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hEtaRes
    simp only [Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_ofNat] at this
    have hpow : (81 : ℝ) * (2 : ℝ) ^ (-28 : ℤ) = (81 / 16 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    rwa [hpow] at this
  have hEtaM' : (45 / 32 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * eC.hi.toField ≤ ηM.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hEtaM
    simp only [Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_ofNat] at this
    have hpow : (45 : ℝ) * (2 : ℝ) ^ (-29 : ℤ) = (45 / 32 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    rwa [hpow] at this
  have hCLoLeHi : (eC.lo.toField : ℝ) ≤ eC.hi.toField := Dy.le_sound (by simp [DyEst.valid] at hCValid; exact hCValid.2)
  have hCHi0 : (0 : ℝ) ≤ eC.hi.toField := le_trans (by positivity) (hCLo'.trans hCLoLeHi)
  refine ⟨le_trans (by positivity) hEtaRes', le_trans (by positivity) hEtaM', hPrevOk, hCurOk, hMono, fun vE hvE => ?_⟩
  obtain ⟨vMul, hvMul, hfEx2⟩ := shiftVal_app1_some hnmEx2 rfl hvE
  have hMulDecomp : ∃ vSub vC,
      shiftVal sites unspecified envS envHw M0 subT = some vSub ∧
      shiftVal sites unspecified envS envHw M0 cTerm = some vC ∧
      (if comm then Fn2.evalVal envS M0 (.fbin .mul { ftz := ftz } .f32) vC vSub = some vMul
       else Fn2.evalVal envS M0 (.fbin .mul { ftz := ftz } .f32) vSub vC = some vMul) := by
    cases comm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hnmMul hvMul ⊢
      obtain ⟨vSub, vC, h1, h2, h3⟩ := shiftVal_app2_some hnmMul hvMul
      exact ⟨vSub, vC, h1, h2, h3⟩
    | true =>
      simp only [↓reduceIte] at hnmMul hvMul ⊢
      obtain ⟨vC, vSub, h1, h2, h3⟩ := shiftVal_app2_some hnmMul hvMul
      exact ⟨vSub, vC, h2, h1, h3⟩
  obtain ⟨vSub, vC, hvSub, hvC, hfMul⟩ := hMulDecomp
  obtain ⟨vP, vSel, hvP, hvSel, hfSub⟩ := shiftVal_app2_some hnmSub hvSub
  rw [hPrevEq] at hvP
  -- Unpack `mCurSel`: `mCur.hwVal = some vC'`
  obtain ⟨vCond, hvCond, hbrSel⟩ := shiftVal_selp_some hvSel
  obtain ⟨vC', vInf, hvCur, hvInf, hfCmp⟩ := shiftVal_app2_some rfl hvCond
  rw [hCurEq] at hvCur
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvInf; subst hvInf
  obtain ⟨c, cH, vCH, hcHw, hofCE, hofCH, hcLo, hcHi, hcErr⟩ := hC.2.2 vC hvC
  have hcRelZ : (eC.rel.toField : ℝ) = 0 := by simp [Dy.toField, hCRel0]
  have hcAbsZ : (eC.abs.toField : ℝ) = 0 := by simp [Dy.toField, hCAbs0]
  rw [hcRelZ, hcAbsZ, zero_mul, add_zero] at hcErr
  have hcEq : cH = c := by have := abs_nonpos_iff.mp hcErr; linarith
  rw [hcEq] at hofCH
  have hcGeMin : (2 : ℝ) ^ (-126 : ℤ) ≤ c := hCLo'.trans hcLo
  have hcPos : 0 < c := lt_of_lt_of_le (zpow_pos (by norm_num) _) hcGeMin
  obtain ⟨xP, hofP, hokP⟩ := hPrevOk vP hvP
  obtain ⟨xC, hofCur, hokCur⟩ := hCurOk vC' hvCur
  obtain ⟨xP2, xC2, hofP2, hofC2, hlePC⟩ := hMono vP vC' hvP hvCur
  rw [hofP, Option.some.injEq] at hofP2; subst hofP2
  rw [hofCur, Option.some.injEq] at hofC2; subst hofC2
  rw [evalVal_fsetp_f32 envS M0 .eq uo hofCur ofVal_fp32_negInf, Option.some.injEq] at hfCmp; subst hfCmp
  have hCondHw : (SymTerm.app2 (.fsetp .eq uo .f32 false) mCur (.const 4286578688)).hwVal unspecified envHw M0 =
      some (.int (if Cmp.eval .eq xC ⊥ then 1 else 0)) := by
    conv_lhs => unfold SymTerm.hwVal; rw [hvCur]
    simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some; simp only [Fn2.hwEval]
    exact evalVal_fsetp_f32 envHw M0 .eq uo hofCur ofVal_fp32_negInf
  have hflC_ext : FP.flushIn .f32 { ftz := ftz } (c : ExtReal ℝ) = (c : ExtReal ℝ) := by
    unfold FP.flushIn; simp only [ExtReal.toReal?_coe]
    rw [ite_eq_right_iff]; rintro ⟨_, h⟩
    rw [abs_of_pos hcPos, show FTy.f32.fmt.emin = -126 by decide] at h; linarith
  have hSelFin : ∃ (mc' : ℝ), FP.ofVal .fp32 vSel = some (mc' : ExtReal ℝ) ∧
      mCurSel.hwVal unspecified envHw M0 = some vSel ∧
      (xC = ⊥ → mc' = 0) ∧ (∀ mc : ℝ, xC = (mc : ExtReal ℝ) → mc' = mc) := by
    rcases hokCur with rfl | ⟨mc, rfl, _, _⟩
    · simp only [Cmp.eval, decide_true, ↓reduceIte] at hbrSel hCondHw
      simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hbrSel; subst hbrSel
      refine ⟨0, ofVal_fp32_zero, ?_, fun _ => rfl, fun _ h => absurd h WithBot.coe_ne_bot.symm⟩
      conv_lhs => dsimp only [mCurSel]; unfold SymTerm.hwVal
      rw [hCondHw]; rfl
    · have hne : (mc : ExtReal ℝ) ≠ ⊥ := WithBot.coe_ne_bot
      simp only [Cmp.eval, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hbrSel hCondHw
      rw [hCurEq, hvCur, Option.some.injEq] at hbrSel; subst hbrSel
      refine ⟨mc, hofCur, ?_, fun h => absurd h hne, fun mc2 h => WithTop.coe_inj.mp (WithBot.coe_inj.mp h)⟩
      conv_lhs => dsimp only [mCurSel]; unfold SymTerm.hwVal
      rw [hCondHw]
      simp only [Option.bind_eq_bind, Option.bind_some, Val.int.injEq, zero_ne_one, ↓reduceIte, hvCur]
  obtain ⟨mc', hofSel, hSelHw, hmc'Bot, hmc'Fin⟩ := hSelFin
  rcases hokP with rfl | ⟨mp, rfl, hmpAbs, _⟩
  · -- `mPrev = ⊥`: `sub ⊥ mc' = ⊥` (both when `mCur = ⊥` and when `mCur` is finite!), so `ex2 = 0`!
    rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 vP vSel, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofSel,
      Option.bind_some, Option.bind_some] at hfSub
    simp only [FP.bin, FP.sub, FP.add, FP.neg, Option.map_some, Option.some.injEq] at hfSub; subst hfSub
    have hvMulBot : vMul = .num FTy.f32.fmt ⊥ := by
      cases comm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hfMul
        rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ⊥) vC, exactLanes_scalar _ _ rfl,
          elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]), elem_of_ofVal (ty := .f32) rfl hofCE,
          Option.bind_some, Option.bind_some] at hfMul
        simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf] at hfMul; exact hfMul.symm
      | true =>
        simp only [↓reduceIte] at hfMul
        rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC (.num FTy.f32.fmt ⊥), exactLanes_scalar _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofCE, elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]),
          Option.bind_some, Option.bind_some] at hfMul
        simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf] at hfMul; exact hfMul.symm
    subst hvMulBot
    rw [evalVal_fun1_exact M0 .ex2 { ftz := ftzEx, approx := true } .f32 (.num FTy.f32.fmt ⊥),
      exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]), Option.bind_some] at hfEx2
    simp only [FP.un, Option.map_some, Option.some.injEq] at hfEx2; subst hfEx2
    have hSubHw : subT.hwVal unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
      conv_lhs => dsimp only [subT]; unfold SymTerm.hwVal
      rw [hvP, hSelHw]; simp only [Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofSel,
        Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
      rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl]
      rw [show FP.bin (𝕜 := ℝ) .sub ⊥ ((flushVal FTy.f32.fmt ftz mc' : ℝ) : ExtReal ℝ) = some ⊥ from rfl]
      simp [hwFit, FP.fit, roundBy, FTy.fmt]
    have hMulHw : (if comm then SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) cTerm subT
        else SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) subT cTerm).hwVal
        unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
      have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
      cases comm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; conv_lhs => unfold SymTerm.hwVal
        rw [hSubHw, hcHw]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofBot, elem_of_ofVal (ty := .f32) rfl hofCH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
        rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hflC_ext]
        simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
      | true =>
        simp only [↓reduceIte]; conv_lhs => unfold SymTerm.hwVal
        rw [hcHw, hSubHw]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofCH, elem_of_ofVal (ty := .f32) rfl hofBot,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
        rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hflC_ext]
        simp [FP.bin, FP.mul, hcPos, hcPos.ne', not_lt_of_gt hcPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
    have hEx2Hw : (SymTerm.app1 (.fun1 .ex2 { ftz := ftzEx, approx := true } .f32)
        (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm subT
         else .app2 (.fbin .mul { ftz := ftz } .f32) subT cTerm)).hwVal
        unspecified envHw M0 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
      conv_lhs => unfold SymTerm.hwVal
      rw [hMulHw]; simp only [Option.bind_eq_bind, Option.bind_some]
      apply fn1_hwEvalWithInf_of_some
      have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
      simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
        elem_of_ofVal (ty := .f32) rfl hofBot, Option.bind_eq_bind, Option.bind_some,
        FP.flushIn, ExtReal.toReal?_bot, FP.un, Option.pure_def, approxLane, ExtReal.toReal?_coe, Option.map_some]
      have hfit0 : FP.fit (𝕜 := ℝ) .f32 { ftz := ftzEx, approx := true } ((0 : ℝ) : ExtReal ℝ) =
          some ((0 : ℝ) : ExtReal ℝ) := by
        unfold FP.fit; dsimp only; simp only [ExtReal.toReal?_coe, FTy.fmt]
        rw [if_pos (Or.inl ⟨Or.inl trivial, by simp only [abs_zero, FP.halfSubnormal]; positivity⟩)]
      rw [hfit0]; rfl
    refine ⟨0, 0, .num .fp32 ((0 : ℝ) : ExtReal ℝ), hEx2Hw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
      le_rfl, zero_le_one, vP, ⊥, hvP, hofP, Or.inl ⟨rfl, by simp only [sub_self, abs_zero, mul_zero, zero_add]; positivity⟩⟩
  · -- `mPrev` finite ⇒ `mCur` finite by `hMono`, so `mc' = mc`!
    rcases hokCur with rfl | ⟨mc, rfl, hmcAbs, _⟩
    · exact absurd hlePC (not_le_of_gt (WithBot.bot_lt_coe _))
    · have hmc'Eq : mc' = mc := hmc'Fin mc rfl
      subst mc'
      have hleR : mp ≤ mc := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hlePC)
      have hDelta' : (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (eC.hi.toField * (2 * (mBound : ℝ))) +
          (eC.hi.toField + 2) * (2 : ℝ) ^ (-124 : ℤ) ≤ 1 / 64 := by
        have := Dy.le_sound (𝕜 := ℝ) hDelta
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, Nat.cast_mul,
          Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
        have hpow : (2049 : ℝ) * (2 : ℝ) ^ (-34 : ℤ) = (2049 / 1024 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
        rw [hpow] at this; norm_num at this ⊢; linarith
      obtain ⟨dHw, pHw, rHw, hdHw, hpHw, hrHw, hexp0, hexp1, hErr⟩ :=
        ex2Rescale_finite_core hisa ftz ftzEx hm24 hmpAbs hmcAbs hleR hcGeMin hcHi hCHi2' hDelta' hEtaRes' hEtaM'
      rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 vP vSel, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofSel,
        Option.bind_some, Option.bind_some] at hfSub
      simp only [FP.bin, FP.sub, Option.map_some, Option.some.injEq] at hfSub; subst hfSub
      have hvMulEq : vMul = .num FTy.f32.fmt (((mp - mc) * c : ℝ) : ExtReal ℝ) := by
        cases comm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hfMul
          rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ((mp - mc : ℝ) : ExtReal ℝ)) vC,
            exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ((mp - mc : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]),
            elem_of_ofVal (ty := .f32) rfl hofCE, Option.bind_some, Option.bind_some] at hfMul
          simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfMul; exact hfMul.symm
        | true =>
          simp only [↓reduceIte] at hfMul
          rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC (.num FTy.f32.fmt ((mp - mc : ℝ) : ExtReal ℝ)),
            exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofCE,
            elem_of_ofVal (ty := .f32) (x := ((mp - mc : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]),
            Option.bind_some, Option.bind_some] at hfMul
          simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfMul
          rw [mul_comm c (mp - mc)] at hfMul; exact hfMul.symm
      subst hvMulEq
      rw [evalVal_fun1_exact M0 .ex2 { ftz := ftzEx, approx := true } .f32 (.num FTy.f32.fmt (((mp - mc) * c : ℝ) : ExtReal ℝ)),
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := (((mp - mc) * c : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]), Option.bind_some] at hfEx2
      simp only [FP.un, Option.map_some, Option.some.injEq] at hfEx2
      rw [show Spec.Transcendental.exp (((mp - mc) * c) * Spec.Transcendental.log 2) =
        Real.exp (((mp - mc) * c) * Real.log 2) from rfl] at hfEx2
      subst hfEx2
      have hSubHw : subT.hwVal unspecified envHw M0 = some (.num .fp32 (dHw : ExtReal ℝ)) := by
        conv_lhs => dsimp only [subT]; unfold SymTerm.hwVal
        rw [hvP, hSelHw]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofP, elem_of_ofVal (ty := .f32) rfl hofSel,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
        simp only [FP.bin, FP.sub, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
        rw [hdHw]; rfl
      have hMulHw : (if comm then SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) cTerm subT
          else SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) subT cTerm).hwVal
          unspecified envHw M0 = some (.num .fp32 (pHw : ExtReal ℝ)) := by
        have hofD : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (dHw : ExtReal ℝ)) = some (dHw : ExtReal ℝ) := by simp [FP.ofVal]
        cases comm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; conv_lhs => unfold SymTerm.hwVal
          rw [hSubHw, hcHw]; simp only [Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofD, elem_of_ofVal (ty := .f32) rfl hofCH,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
          simp only [FP.bin, FP.mul, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
          rw [hpHw]; rfl
        | true =>
          simp only [↓reduceIte]; conv_lhs => unfold SymTerm.hwVal
          rw [hcHw, hSubHw]; simp only [Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofCH, elem_of_ofVal (ty := .f32) rfl hofD,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
          simp only [FP.bin, FP.mul, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
          rw [mul_comm (flushVal .fp32 ftz c) (flushVal .fp32 ftz dHw), hpHw]; rfl
      have hEx2Hw : (SymTerm.app1 (.fun1 .ex2 { ftz := ftzEx, approx := true } .f32)
          (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm subT
           else .app2 (.fbin .mul { ftz := ftz } .f32) subT cTerm)).hwVal
          unspecified envHw M0 = some (.num .fp32 (rHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hMulHw]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn1_hwEvalWithInf_of_some
        have hofP' : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (pHw : ExtReal ℝ)) = some (pHw : ExtReal ℝ) := by simp [FP.ofVal]
        simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
          elem_of_ofVal (ty := .f32) rfl hofP', Option.bind_eq_bind, Option.bind_some, flushIn_coe]
        simp only [FP.un, Option.bind_some, Option.pure_def, approxLane, ExtReal.toReal?_coe,
          show FTy.f32.fmt = FloatFormat.fp32 from rfl, hrHw, Option.map_some]
      refine ⟨Real.exp (((mp - mc) * c) * Real.log 2), rHw, .num .fp32 (rHw : ExtReal ℝ), hEx2Hw,
        by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal], hexp0, hexp1,
        vP, (mp : ExtReal ℝ), hvP, hofP, Or.inr ⟨vC', (mc : ExtReal ℝ), hvCur, hofCur,
          by simpa [deltaMaxVal] using hErr⟩⟩

end Ex2Rules

/-! ## 7. Telescoping Exponential Potential Function & O(1) Fold Induction (`row_sum`, `acc_o`) -/

/-- Decidable check that the exponential potential `Φ(k, m_k) ≤ G` for all `0 ≤ k ≤ N_max` and
`|m_k| ≤ mBound`: checks `(1 - (N_max · ηStep + ηM · (2 · mBound))) · G ≥ 1`. -/
def checkPotGain (mBound N_max : ℕ) (ηStep ηM G : Dy) : Bool :=
  let eMax : Dy := ((Dy.ofInt N_max).mul ηStep).add (ηM.mul (Dy.ofInt (2 * mBound)))
  mBound ≤ 2 ^ 24 && ηStep.nonneg && ηM.nonneg && Dy.one.le G &&
  Dy.one.le ((Dy.one.sub eMax).mul G)

section PotentialFolds

/-- Exponential potential `Φ(k, xM) = exp(k · ηStep + ηM · (m + mBound))` for finite `m`,
and `exp(k · ηStep)` for `xM = ⊥`. Telescopes identically across monotonic `m_k ≤ m_{k+1}`! -/
noncomputable def potVal (mBound : ℕ) (ηStep ηM : ℝ) (k : ℕ) (xM : ExtReal ℝ) : ℝ :=
  match (xM : Option (Option ℝ)) with
  | some (some m) => Real.exp ((k : ℝ) * ηStep + ηM * (m + (mBound : ℝ)))
  | _ => Real.exp ((k : ℝ) * ηStep)

theorem potVal_pos (mBound : ℕ) (ηStep ηM : ℝ) (k : ℕ) (xM : ExtReal ℝ) :
    0 < potVal mBound ηStep ηM k xM := by
  unfold potVal
  cases xM with
  | none => exact Real.exp_pos _
  | some o => cases o with | top => exact Real.exp_pos _ | coe m => exact Real.exp_pos _

theorem potVal_ge_one {ftz : Bool} {mBound : ℕ} {ηStep ηM : ℝ} (hS0 : 0 ≤ ηStep) (hM0 : 0 ≤ ηM)
    (k : ℕ) {xM : ExtReal ℝ} (hok : MaxValOk ftz mBound xM) :
    1 ≤ potVal mBound ηStep ηM k xM := by
  unfold potVal
  rcases hok with rfl | ⟨m, rfl, hmAbs, _⟩
  · exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hS0)
  · have hmLo : -(mBound : ℝ) ≤ m := (abs_le.mp hmAbs).1
    have harg : 0 ≤ (k : ℝ) * ηStep + ηM * (m + (mBound : ℝ)) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg k) hS0) (mul_nonneg hM0 (by linarith))
    exact Real.one_le_exp harg

theorem exp_potential_bound {E Emax G : ℝ}
    (hE : E ≤ Emax) (hG0 : 0 ≤ G) (hInv : 1 ≤ (1 - Emax) * G) :
    Real.exp E ≤ G := by
  have h1 : 1 - Emax ≤ Real.exp (-Emax) := by linarith [Real.add_one_le_exp (-Emax)]
  rw [Real.exp_neg] at h1
  have hPos : 0 < Real.exp Emax := Real.exp_pos Emax
  have h2 := mul_le_mul_of_nonneg_right h1 hG0
  have h3 : 1 ≤ (Real.exp Emax)⁻¹ * G := hInv.trans h2
  have h4 := mul_le_mul_of_nonneg_left h3 hPos.le
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hPos.ne', one_mul] at h4
  exact (Real.exp_le_exp.mpr hE).trans h4

theorem potVal_le_G {ftz : Bool} {mBound N_max : ℕ} {ηStep ηM G : Dy}
    (hchk : checkPotGain mBound N_max ηStep ηM G = true)
    {k : ℕ} (hk : k ≤ N_max) {xM : ExtReal ℝ} (hok : MaxValOk ftz mBound xM) :
    potVal mBound ηStep.toField ηM.toField k xM ≤ G.toField := by
  simp only [checkPotGain, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨_, hS0⟩, hM0⟩, hG1⟩, hInv⟩ := hchk
  have hS0' : (0 : ℝ) ≤ ηStep.toField := Dy.nonneg_sound hS0
  have hM0' : (0 : ℝ) ≤ ηM.toField := Dy.nonneg_sound hM0
  have hG1' : (1 : ℝ) ≤ G.toField := by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hG1
  have hInv' : (1 : ℝ) ≤ (1 - ((N_max : ℝ) * ηStep.toField + ηM.toField * (2 * (mBound : ℝ)))) * G.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hInv
    simpa [Dy.toField_sub, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt,
      Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using this
  have hkLe : (k : ℝ) ≤ N_max := Nat.cast_le.mpr hk
  have hkMul : (k : ℝ) * ηStep.toField ≤ (N_max : ℝ) * ηStep.toField := mul_le_mul_of_nonneg_right hkLe hS0'
  unfold potVal
  rcases hok with rfl | ⟨m, rfl, hmAbs, _⟩
  · apply exp_potential_bound _ (by linarith) hInv'
    have : 0 ≤ ηM.toField * (2 * (mBound : ℝ)) := by positivity
    linarith
  · apply exp_potential_bound _ (by linarith) hInv'
    have hmHi : m + (mBound : ℝ) ≤ 2 * (mBound : ℝ) := by
      have := (abs_le.mp hmAbs).2; linarith
    have hmMul : ηM.toField * (m + (mBound : ℝ)) ≤ ηM.toField * (2 * (mBound : ℝ)) :=
      mul_le_mul_of_nonneg_left hmHi hM0'
    linarith

theorem potVal_step {ftz : Bool} {mBound : ℕ} {ηStep ηM : ℝ} (hM0 : 0 ≤ ηM) (k : ℕ)
    {xP xC : ExtReal ℝ} (hokP : MaxValOk ftz mBound xP) (hokC : MaxValOk ftz mBound xC) (hle : xP ≤ xC) :
    potVal mBound ηStep ηM k xP * (1 + ηStep + ηM * deltaMaxVal xP xC) ≤
      potVal mBound ηStep ηM (k + 1) xC := by
  have hPos := potVal_pos mBound ηStep ηM k xP
  have hexp : 1 + (ηStep + ηM * deltaMaxVal xP xC) ≤ Real.exp (ηStep + ηM * deltaMaxVal xP xC) := by
    linarith [Real.add_one_le_exp (ηStep + ηM * deltaMaxVal xP xC)]
  have hmul : potVal mBound ηStep ηM k xP * (1 + ηStep + ηM * deltaMaxVal xP xC) ≤
      potVal mBound ηStep ηM k xP * Real.exp (ηStep + ηM * deltaMaxVal xP xC) := by
    rw [show 1 + ηStep + ηM * deltaMaxVal xP xC = 1 + (ηStep + ηM * deltaMaxVal xP xC) by ring]
    exact mul_le_mul_of_nonneg_left hexp hPos.le
  refine hmul.trans ?_
  unfold potVal deltaMaxVal
  rcases hokP with rfl | ⟨mp, rfl, hmpAbs, _⟩
  · rcases hokC with rfl | ⟨mc, rfl, hmcAbs, _⟩
    · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      simp only [Nat.cast_succ]; ring_nf; exact le_rfl
    · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hmcLo : -(mBound : ℝ) ≤ mc := (abs_le.mp hmcAbs).1
      have hnn : 0 ≤ ηM * (mc + (mBound : ℝ)) := mul_nonneg hM0 (by linarith)
      simp only [Nat.cast_succ]; linarith
  · rcases hokC with rfl | ⟨mc, rfl, _, _⟩
    · exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
    · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      simp only [Nat.cast_succ]; ring_nf; exact le_rfl

/-- Option-lifted potential `Φ(k, vM?)`: equals `potVal k xM` when `vM?` decodes to `xM`,
and `exp(k · ηStep)` otherwise (matching `xM = ⊥`). -/
noncomputable def potValOpt (mBound : ℕ) (ηStep ηM : ℝ) (k : ℕ) (vM? : Option (Val ℝ)) : ℝ :=
  match vM?.bind (FP.ofVal .fp32) with
  | some xM => potVal mBound ηStep ηM k xM
  | none => Real.exp ((k : ℝ) * ηStep)

theorem potValOpt_ge_one {ftz : Bool} {mBound : ℕ} {ηStep ηM : ℝ} (hS0 : 0 ≤ ηStep) (hM0 : 0 ≤ ηM)
    (k : ℕ) {vM? : Option (Val ℝ)}
    (hok : ∀ vM, vM? = some vM → ∃ xM, FP.ofVal .fp32 vM = some xM ∧ MaxValOk ftz mBound xM) :
    1 ≤ potValOpt mBound ηStep ηM k vM? := by
  unfold potValOpt
  cases hv : vM? with
  | none => exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hS0)
  | some vM =>
    obtain ⟨xM, hof, hokM⟩ := hok vM hv
    simp only [Option.bind_some, hof]
    exact potVal_ge_one hS0 hM0 k hokM

theorem potValOpt_le_G {ftz : Bool} {mBound N_max : ℕ} {ηStep ηM G : Dy}
    (hchk : checkPotGain mBound N_max ηStep ηM G = true)
    {k : ℕ} (hk : k ≤ N_max) {vM? : Option (Val ℝ)}
    (hok : ∀ vM, vM? = some vM → ∃ xM, FP.ofVal .fp32 vM = some xM ∧ MaxValOk ftz mBound xM) :
    potValOpt mBound ηStep.toField ηM.toField k vM? ≤ G.toField := by
  unfold potValOpt
  cases hv : vM? with
  | none =>
    simpa [potVal] using potVal_le_G (ftz := ftz) (xM := ⊥) hchk hk (Or.inl rfl)
  | some vM =>
    obtain ⟨xM, hof, hokM⟩ := hok vM hv
    simp only [Option.bind_some, hof]
    exact potVal_le_G hchk hk hokM

theorem potValOpt_step {ftz : Bool} {mBound : ℕ} {ηStep ηM : ℝ} (hM0 : 0 ≤ ηM) (k : ℕ)
    {vP? vC? : Option (Val ℝ)}
    (hokP : ∀ vP, vP? = some vP → ∃ xP, FP.ofVal .fp32 vP = some xP ∧ MaxValOk ftz mBound xP)
    (hokC : ∀ vC, vC? = some vC → ∃ xC, FP.ofVal .fp32 vC = some xC ∧ MaxValOk ftz mBound xC)
    (hmono : ∀ vP vC xP xC, vP? = some vP → vC? = some vC →
      FP.ofVal .fp32 vP = some xP → FP.ofVal .fp32 vC = some xC → xP ≤ xC)
    (hNoDrop : vC? = none → ∀ vP, vP? = some vP → FP.ofVal .fp32 vP = some ⊥) :
    potValOpt mBound ηStep ηM k vP? * (1 + ηStep + ηM * deltaMaxOpt vP? vC?) ≤
      potValOpt mBound ηStep ηM (k + 1) vC? := by
  unfold potValOpt deltaMaxOpt
  cases hvP : vP? with
  | none =>
    cases hvC : vC? with
    | none =>
      simp only [Option.bind_none, mul_zero, add_zero]
      have h1 : 1 + ηStep ≤ Real.exp ηStep := by linarith [Real.add_one_le_exp ηStep]
      calc Real.exp ((k : ℝ) * ηStep) * (1 + ηStep)
          ≤ Real.exp ((k : ℝ) * ηStep) * Real.exp ηStep :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * ηStep) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
    | some vC =>
      obtain ⟨xC, hofC, hokC'⟩ := hokC vC hvC
      simp only [Option.bind_none, Option.bind_some, hofC, mul_zero, add_zero]
      simpa [potVal, deltaMaxVal] using potVal_step hM0 k (xP := ⊥) (Or.inl rfl) hokC' bot_le
  | some vP =>
    obtain ⟨xP, hofP, hokP'⟩ := hokP vP hvP
    cases hvC : vC? with
    | none =>
      have hxP : xP = ⊥ := by
        have h := hNoDrop hvC vP hvP; rw [hofP, Option.some.injEq] at h; exact h
      subst hxP
      simp only [Option.bind_some, Option.bind_none, hofP, mul_zero, add_zero]
      simpa [potVal, deltaMaxVal] using potVal_step (ftz := ftz) (mBound := mBound) hM0 k (xP := ⊥) (xC := ⊥) (Or.inl rfl) (Or.inl rfl) le_rfl
    | some vC =>
      obtain ⟨xC, hofC, hokC'⟩ := hokC vC hvC
      simp only [Option.bind_some, hofP, hofC]
      exact potVal_step hM0 k hokP' hokC' (hmono vP vC xP xC hvP hvC hofP hofC)

/-- O(1) potential-function induction for a `row_sum` fold (`L_k ≥ 0`, rescaled by `s_k` each block).
Abstracts the per-iteration update body via `hStep`, supporting arbitrary `fma+add` or `mul+add`
chains of any length (`kBlockN = 32/64/128`, `flash_fwd` & `flash_fwd_splitkv`). -/
theorem rule_shift_rowSumFold {S : KernelNumericsSummary} {ftz : Bool} {mBound N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh0 : EnvShiftAgree envS0 envHw0)
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    {mHw : ℤ → ℕ → Option (Val ℝ)}
    {ηStep ηM G ρ0 α0 B0 αStep BStep : Dy}
    (hPot : checkPotGain mBound N_max ηStep ηM G = true)
    (hρ0 : (0 : ℝ) ≤ ρ0.toField) (hα0 : (0 : ℝ) ≤ α0.toField) (hB0 : (0 : ℝ) ≤ B0.toField)
    (hαStep : (0 : ℝ) ≤ αStep.toField) (hBStep : (0 : ℝ) ≤ BStep.toField)
    (hmOk : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vM, mHw t k = some vM → ∃ xM, FP.ofVal .fp32 vM = some xM ∧ MaxValOk ftz mBound xM)
    (hmMono : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vP vC xP xC, mHw t k = some vP → mHw t (k + 1) = some vC →
        FP.ofVal .fp32 vP = some xP → FP.ofVal .fp32 vC = some xC → xP ≤ xC)
    (hInit : ∀ (t : ℤ) (vE : Val ℝ),
      shiftVal S.shiftSites unspecified (envAt envS0 f.depth t 0) (envAt envHw0 f.depth t 0) M0 f.init = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        f.init.hwVal unspecified (envAt envHw0 f.depth t 0) M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B0.toField ∧ |hw - ex| ≤ ρ0.toField * ex + α0.toField)
    (hStep : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ (ρ α B : ℝ),
        ρ0.toField ≤ ρ → ρ ≤ G.toField * (1 + ρ0.toField) - 1 →
        0 ≤ α → α ≤ G.toField * (α0.toField + (N_max : ℝ) * αStep.toField) →
        0 ≤ B → B ≤ B0.toField + (N_max : ℝ) * BStep.toField →
        (∀ vE : Val ℝ,
          envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
          ∃ ex hw : ℝ, ∃ vH : Val ℝ,
            envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
            FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
            0 ≤ ex ∧ ex ≤ B ∧ |hw - ex| ≤ ρ * ex + α) →
        ∀ vE' : Val ℝ,
          shiftVal S.shiftSites unspecified (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) M0 f.update = some vE' →
          (mHw t (k + 1) = none → ∀ vP, mHw t k = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
          ∃ ex' hw' : ℝ, ∃ vH' : Val ℝ,
            f.update.hwVal unspecified (envAt envHw0 f.depth t k) M0 = some vH' ∧
            FP.ofVal .fp32 vE' = some (ex' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (hw' : ExtReal ℝ) ∧
            0 ≤ ex' ∧ ex' ≤ B + BStep.toField ∧
            |hw' - ex'| ≤
              ((1 + ρ) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) - 1) * ex' +
              (α * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + αStep.toField))
    (hfDepth : f.depth = 0 := by rfl) :
    ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
          0 ≤ ex ∧ ex ≤ B0.toField + (N_max : ℝ) * BStep.toField ∧
          |hw - ex| ≤
            (G.toField * (1 + ρ0.toField) - 1) * ex +
            G.toField * (α0.toField + (N_max : ℝ) * αStep.toField) := by
  have hPot' := hPot
  simp only [checkPotGain, Bool.and_eq_true, decide_eq_true_eq] at hPot'
  have hS0' : (0 : ℝ) ≤ ηStep.toField := Dy.nonneg_sound hPot'.1.1.1.2
  have hM0' : (0 : ℝ) ≤ ηM.toField := Dy.nonneg_sound hPot'.1.1.2
  have hG1' : (1 : ℝ) ≤ G.toField := by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hPot'.1.2
  have hInd : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
          0 ≤ ex ∧ ex ≤ B0.toField + (k : ℝ) * BStep.toField ∧
          |hw - ex| ≤
            (potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (1 + ρ0.toField) - 1) * ex +
            potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (α0.toField + (k : ℝ) * αStep.toField) := by
    intro t k
    induction k with
    | zero =>
      intro hk hlt vE hvE
      have hPhi1 : 1 ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) :=
        potValOpt_ge_one hS0' hM0' 0 (hmOk t 0 hk hlt)
      simp only [Nat.cast_zero] at hvE ⊢
      have hS0 := (hshRuns.2.2.2 f hf hth t).1
      have hH0 := (hruns.2.2.1 f hf hth t).2.1
      simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hS0 hH0
      rw [hS0] at hvE
      obtain ⟨ex, hw, vH, hHw0, hofE, hofH, hex0, hexB0, hErr⟩ := hInit t vE hvE
      refine ⟨ex, hw, vH, by rw [hH0]; exact hHw0, hofE, hofH, hex0, by simpa using hexB0, ?_⟩
      have h1 : ρ0.toField ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) * (1 + ρ0.toField) - 1 := by
        have := mul_le_mul_of_nonneg_right hPhi1 (by linarith : (0 : ℝ) ≤ 1 + ρ0.toField)
        linarith
      have h2 : α0.toField ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) * α0.toField := by
        have := mul_le_mul_of_nonneg_right hPhi1 hα0; linarith
      have h3 := mul_le_mul_of_nonneg_right h1 hex0
      simp only [zero_mul, add_zero]
      linarith
    | succ k ih =>
      intro hk hlt vE hvE
      have hkLt : k < N_max := by omega
      have hltPrev : ∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_trans hj (Nat.lt_succ_self k))
      have hleK : ∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_succ_of_le hj)
      set ΦP : ℝ := potValOpt mBound ηStep.toField ηM.toField k (mHw t k)
      set ΦC : ℝ := potValOpt mBound ηStep.toField ηM.toField (k + 1) (mHw t (k + 1))
      have hΦP1 : 1 ≤ ΦP := potValOpt_ge_one hS0' hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      have hΦC1 : 1 ≤ ΦC := potValOpt_ge_one hS0' hM0' (k + 1) (hmOk t (k + 1) hk hlt)
      have hΦPG : ΦP ≤ G.toField := potValOpt_le_G hPot (Nat.le_of_lt hkLt) (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      set ρk : ℝ := ΦP * (1 + ρ0.toField) - 1
      set αk : ℝ := ΦP * (α0.toField + (k : ℝ) * αStep.toField)
      set Bk : ℝ := B0.toField + (k : ℝ) * BStep.toField
      have hρkLo : ρ0.toField ≤ ρk := by dsimp only [ρk]; nlinarith
      have hρkCap : ρk ≤ G.toField * (1 + ρ0.toField) - 1 := by dsimp only [ρk]; nlinarith
      have hαk0 : 0 ≤ αk := mul_nonneg (by linarith) (by positivity)
      have hαkCap : αk ≤ G.toField * (α0.toField + (N_max : ℝ) * αStep.toField) := by
        have hkN : (k : ℝ) ≤ N_max := Nat.cast_le.mpr (Nat.le_of_lt hkLt)
        have h1 : α0.toField + (k : ℝ) * αStep.toField ≤ α0.toField + (N_max : ℝ) * αStep.toField := by nlinarith
        exact mul_le_mul hΦPG h1 (by positivity) (by linarith)
      have hBk0 : 0 ≤ Bk := by positivity
      have hBkCap : Bk ≤ B0.toField + (N_max : ℝ) * BStep.toField := by
        have hkN : (k : ℝ) ≤ N_max := Nat.cast_le.mpr (Nat.le_of_lt hkLt)
        dsimp only [Bk]; nlinarith
      have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n :=
        hleK k le_rfl
      have hPrevHyp := ih (Nat.le_of_lt hkLt) hltPrev
      have hShUpd := (hshRuns.2.2.2 f hf hth t).2 k (Nat.cast_nonneg k) hltK
      have hHwUpd := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hltK).2
      simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hShUpd hHwUpd
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hShUpd] at hvE
      obtain ⟨hNoDrop, ex', hw', vH', hHw', hofE', hofH', hex'0, hex'B, hErr'⟩ :=
        hStep t k hkLt hleK ρk αk Bk hρkLo hρkCap hαk0 hαkCap hBk0 hBkCap hPrevHyp vE hvE
      have hStepPhi : ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤ ΦC :=
        potValOpt_step hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev) (hmOk t (k + 1) hk hlt)
          (hmMono t k hkLt hleK) hNoDrop
      refine ⟨ex', hw', vH', by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hHwUpd]; exact hHw',
        hofE', hofH', hex'0, by simp only [Nat.cast_succ, add_mul, one_mul]; dsimp only [Bk] at hex'B; linarith, ?_⟩
      have hRelStep : (1 + ρk) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) - 1 ≤ ΦC * (1 + ρ0.toField) - 1 := by
        have h1 : 1 + ρk = ΦP * (1 + ρ0.toField) := by dsimp only [ρk]; ring
        rw [h1]
        have h2 : ΦP * (1 + ρ0.toField) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) =
            (ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * (1 + ρ0.toField) := by ring
        rw [h2]
        have := mul_le_mul_of_nonneg_right hStepPhi (by linarith : (0 : ℝ) ≤ 1 + ρ0.toField)
        linarith
      have hAbsStep : αk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + αStep.toField ≤
          ΦC * (α0.toField + ((k + 1 : ℕ) : ℝ) * αStep.toField) := by
        have h1 : αk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) =
            (ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * (α0.toField + (k : ℝ) * αStep.toField) := by
          dsimp only [αk]; ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right hStepPhi (by positivity : (0 : ℝ) ≤ α0.toField + (k : ℝ) * αStep.toField)
        have h3 : αStep.toField ≤ ΦC * αStep.toField := by
          have := mul_le_mul_of_nonneg_right hΦC1 hαStep; linarith
        simp only [Nat.cast_succ]; linarith
      have hRelMul := mul_le_mul_of_nonneg_right hRelStep hex'0
      linarith
  intro t k hk hlt vE hvE
  obtain ⟨ex, hw, vH, hHw, hofE, hofH, hex0, hexB, hErr⟩ := hInd t k hk hlt vE hvE
  have hPhiG : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) ≤ G.toField :=
    potValOpt_le_G hPot hk (hmOk t k hk hlt)
  have hkN : (k : ℝ) ≤ N_max := Nat.cast_le.mpr hk
  refine ⟨ex, hw, vH, hHw, hofE, hofH, hex0,
    by have := mul_le_mul_of_nonneg_right hkN hBStep; linarith, ?_⟩
  have h1 : (potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (1 + ρ0.toField) - 1) * ex ≤
      (G.toField * (1 + ρ0.toField) - 1) * ex :=
    mul_le_mul_of_nonneg_right
      (by have := mul_le_mul_of_nonneg_right hPhiG (by linarith : (0 : ℝ) ≤ 1 + ρ0.toField); linarith) hex0
  have h2 : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (α0.toField + (k : ℝ) * αStep.toField) ≤
      G.toField * (α0.toField + (N_max : ℝ) * αStep.toField) := by
    have ha : α0.toField + (k : ℝ) * αStep.toField ≤ α0.toField + (N_max : ℝ) * αStep.toField := by
      have := mul_le_mul_of_nonneg_right hkN hαStep; linarith
    exact mul_le_mul hPhiG ha (by positivity) (by linarith)
  linarith

/-- O(1) potential-function induction for a weighted-MMA `acc_o` fold (`AvgHolds` with rescaling).
Abstracts the per-iteration `mul + mmaAcc^m` chain via `hStep`, yielding global `AvgHolds` at any
iteration `0 ≤ k ≤ N_max`. -/
theorem rule_shift_avgMmaFold {S : KernelNumericsSummary} {ftz : Bool} {mBound N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hwRuns : S.DefsRunWeight unspecified envS0 envHw0 envW0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    {mHw : ℤ → ℕ → Option (Val ℝ)}
    {ηStep ηM G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep : Dy}
    (hPot : checkPotGain mBound N_max ηStep ηM G = true)
    (hκ0 : (0 : ℝ) ≤ κ0.toField) (hlam0 : (0 : ℝ) ≤ lam0.toField) (hV0 : (0 : ℝ) ≤ V.toField)
    (hτ0 : (0 : ℝ) ≤ τ0.toField) (hLm0 : (0 : ℝ) ≤ Lm0.toField)
    (hlamStep : (0 : ℝ) ≤ lamStep.toField) (hτStep : (0 : ℝ) ≤ τStep.toField) (hLmStep : (0 : ℝ) ≤ LmStep.toField)
    (hmOk : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vM, mHw t k = some vM → ∃ xM, FP.ofVal .fp32 vM = some xM ∧ MaxValOk ftz mBound xM)
    (hmMono : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vP vC xP xC, mHw t k = some vP → mHw t (k + 1) = some vC →
        FP.ofVal .fp32 vP = some xP → FP.ofVal .fp32 vC = some xC → xP ≤ xC)
    (hInit : ∀ (t : ℤ),
      AvgHolds S.shiftSites κ0 lam0 V τ0 Lm0 unspecified
        (envAt envS0 f.depth t 0) (envAt envHw0 f.depth t 0) envW0 M0 f.init)
    (hStep : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ (κ lam τ Lm : ℝ),
        κ0.toField ≤ κ → κ ≤ G.toField * (1 + κ0.toField) - 1 →
        0 ≤ lam → lam ≤ G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) →
        0 ≤ τ → τ ≤ G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) →
        0 ≤ Lm → Lm ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField →
        (∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
          ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
            envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
            FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
            envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
            0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
            |oH - oE| ≤ κ * S_m + lam * W + τ) →
        ∀ vE' : Val ℝ,
          shiftVal S.shiftSites unspecified (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) M0 f.update = some vE' →
          (mHw t (k + 1) = none → ∀ vP, mHw t k = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
          ∃ oE' oH' W' S_m' : ℝ, ∃ vH' : Val ℝ,
            f.update.hwVal unspecified (envAt envHw0 f.depth t k) M0 = some vH' ∧
            FP.ofVal .fp32 vE' = some (oE' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (oH' : ExtReal ℝ) ∧
            weightSumVal S.shiftSites unspecified (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) envW0 M0 f.update = some W' ∧
            0 ≤ W' ∧ W' ≤ Lm + LmStep.toField ∧ 0 ≤ S_m' ∧ |oE'| ≤ S_m' ∧ S_m' ≤ V.toField * W' ∧
            |oH' - oE'| ≤
              ((1 + κ) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) - 1) * S_m' +
              (lam * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + lamStep.toField) * W' +
              (τ * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + τStep.toField))
    (hfDepth : f.depth = 0 := by rfl) :
    ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
          0 ≤ W ∧ W ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField ∧
          0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤
            (G.toField * (1 + κ0.toField) - 1) * S_m +
            G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) * W +
            G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) := by
  have hPot' := hPot
  simp only [checkPotGain, Bool.and_eq_true, decide_eq_true_eq] at hPot'
  have hS0' : (0 : ℝ) ≤ ηStep.toField := Dy.nonneg_sound hPot'.1.1.1.2
  have hM0' : (0 : ℝ) ≤ ηM.toField := Dy.nonneg_sound hPot'.1.1.2
  have hG1' : (1 : ℝ) ≤ G.toField := by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hPot'.1.2
  have hInd : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
          0 ≤ W ∧ W ≤ Lm0.toField + (k : ℝ) * LmStep.toField ∧
          0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤
            (potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (1 + κ0.toField) - 1) * S_m +
            potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (lam0.toField + (k : ℝ) * lamStep.toField) * W +
            potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (τ0.toField + (k : ℝ) * τStep.toField) := by
    intro t k
    induction k with
    | zero =>
      intro hk hlt vE hvE
      have hPhi1 : 1 ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) :=
        potValOpt_ge_one hS0' hM0' 0 (hmOk t 0 hk hlt)
      simp only [Nat.cast_zero] at hvE ⊢
      have hS0 := (hshRuns.2.2.2 f hf hth t).1
      have hH0 := (hruns.2.2.1 f hf hth t).2.1
      have hW0e := (hwRuns.2.2 f hf hth t).1
      simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hS0 hH0 hW0e
      rw [hS0] at hvE
      obtain ⟨oE, oH, W, S_m, vH, hHw0, hofE, hofH, hW0, hWnn, hWLm, hSnn, hoES, hSVW, hErr⟩ :=
        (hInit t).2.2.2.2.2 vE hvE
      refine ⟨oE, oH, W, S_m, vH, by rw [hH0]; exact hHw0,
        hofE, hofH, by rw [hW0e]; exact hW0, hWnn, by simpa using hWLm,
        hSnn, hoES, hSVW, ?_⟩
      simp only [zero_mul, add_zero]
      have h1 : κ0.toField ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) * (1 + κ0.toField) - 1 := by
        have := mul_le_mul_of_nonneg_right hPhi1 (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith
      have h2 : lam0.toField ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) * lam0.toField := by
        have := mul_le_mul_of_nonneg_right hPhi1 hlam0; linarith
      have h3 : τ0.toField ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) * τ0.toField := by
        have := mul_le_mul_of_nonneg_right hPhi1 hτ0; linarith
      have hm1 := mul_le_mul_of_nonneg_right h1 hSnn
      have hm2 := mul_le_mul_of_nonneg_right h2 hWnn
      linarith
    | succ k ih =>
      intro hk hlt vE hvE
      have hkLt : k < N_max := by omega
      have hltPrev : ∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_trans hj (Nat.lt_succ_self k))
      have hleK : ∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_succ_of_le hj)
      set ΦP : ℝ := potValOpt mBound ηStep.toField ηM.toField k (mHw t k)
      set ΦC : ℝ := potValOpt mBound ηStep.toField ηM.toField (k + 1) (mHw t (k + 1))
      have hΦP1 : 1 ≤ ΦP := potValOpt_ge_one hS0' hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      have hΦC1 : 1 ≤ ΦC := potValOpt_ge_one hS0' hM0' (k + 1) (hmOk t (k + 1) hk hlt)
      have hΦPG : ΦP ≤ G.toField := potValOpt_le_G hPot (Nat.le_of_lt hkLt) (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      set κk : ℝ := ΦP * (1 + κ0.toField) - 1
      set lamk : ℝ := ΦP * (lam0.toField + (k : ℝ) * lamStep.toField)
      set τk : ℝ := ΦP * (τ0.toField + (k : ℝ) * τStep.toField)
      set Lmk : ℝ := Lm0.toField + (k : ℝ) * LmStep.toField
      have hkN : (k : ℝ) ≤ N_max := Nat.cast_le.mpr (Nat.le_of_lt hkLt)
      have hκkLo : κ0.toField ≤ κk := by
        dsimp only [κk]; have := mul_le_mul_of_nonneg_right hΦP1 (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith
      have hκkCap : κk ≤ G.toField * (1 + κ0.toField) - 1 := by
        dsimp only [κk]; have := mul_le_mul_of_nonneg_right hΦPG (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith
      have hlamk0 : 0 ≤ lamk := mul_nonneg (by linarith) (by positivity)
      have hlamkCap : lamk ≤ G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) :=
        mul_le_mul hΦPG (by have := mul_le_mul_of_nonneg_right hkN hlamStep; linarith) (by positivity) (by linarith)
      have hτk0 : 0 ≤ τk := mul_nonneg (by linarith) (by positivity)
      have hτkCap : τk ≤ G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) :=
        mul_le_mul hΦPG (by have := mul_le_mul_of_nonneg_right hkN hτStep; linarith) (by positivity) (by linarith)
      have hLmk0 : 0 ≤ Lmk := by positivity
      have hLmkCap : Lmk ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField := by
        dsimp only [Lmk]; have := mul_le_mul_of_nonneg_right hkN hLmStep; linarith
      have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n :=
        hleK k le_rfl
      have hPrevHyp := ih (Nat.le_of_lt hkLt) hltPrev
      have hShUpd := (hshRuns.2.2.2 f hf hth t).2 k (Nat.cast_nonneg k) hltK
      have hHwUpd := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hltK).2
      have hWUpd := (hwRuns.2.2 f hf hth t).2 k (Nat.cast_nonneg k) hltK
      simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hShUpd hHwUpd hWUpd
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hShUpd] at hvE
      obtain ⟨hNoDrop, oE', oH', W', S_m', vH', hHw', hofE', hofH', hW', hW'0, hW'Lm, hS'0, hoE'S, hS'VW, hErr'⟩ :=
        hStep t k hkLt hleK κk lamk τk Lmk hκkLo hκkCap hlamk0 hlamkCap hτk0 hτkCap hLmk0 hLmkCap hPrevHyp vE hvE
      have hStepPhi : ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤ ΦC :=
        potValOpt_step hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev) (hmOk t (k + 1) hk hlt)
          (hmMono t k hkLt hleK) hNoDrop
      refine ⟨oE', oH', W', S_m', vH',
        by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hHwUpd]; exact hHw',
        hofE', hofH',
        by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hWUpd]; exact hW',
        hW'0, by simp only [Nat.cast_succ, add_mul, one_mul]; dsimp only [Lmk] at hW'Lm; linarith,
        hS'0, hoE'S, hS'VW, ?_⟩
      have hKStep : (1 + κk) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) - 1 ≤
          ΦC * (1 + κ0.toField) - 1 := by
        have h1 : 1 + κk = ΦP * (1 + κ0.toField) := by dsimp only [κk]; ring
        rw [h1, show ΦP * (1 + κ0.toField) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) =
          (ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * (1 + κ0.toField) by ring]
        have := mul_le_mul_of_nonneg_right hStepPhi (by linarith : (0 : ℝ) ≤ 1 + κ0.toField)
        linarith
      have hLamStep : lamk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + lamStep.toField ≤
          ΦC * (lam0.toField + ((k + 1 : ℕ) : ℝ) * lamStep.toField) := by
        rw [show lamk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) =
          (ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * (lam0.toField + (k : ℝ) * lamStep.toField) by
          dsimp only [lamk]; ring]
        have h2 := mul_le_mul_of_nonneg_right hStepPhi (by positivity : (0 : ℝ) ≤ lam0.toField + (k : ℝ) * lamStep.toField)
        have h3 : lamStep.toField ≤ ΦC * lamStep.toField := by
          have := mul_le_mul_of_nonneg_right hΦC1 hlamStep; linarith
        simp only [Nat.cast_succ]; linarith
      have hTauStep : τk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + τStep.toField ≤
          ΦC * (τ0.toField + ((k + 1 : ℕ) : ℝ) * τStep.toField) := by
        rw [show τk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) =
          (ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * (τ0.toField + (k : ℝ) * τStep.toField) by
          dsimp only [τk]; ring]
        have h2 := mul_le_mul_of_nonneg_right hStepPhi (by positivity : (0 : ℝ) ≤ τ0.toField + (k : ℝ) * τStep.toField)
        have h3 : τStep.toField ≤ ΦC * τStep.toField := by
          have := mul_le_mul_of_nonneg_right hΦC1 hτStep; linarith
        simp only [Nat.cast_succ]; linarith
      have hm1 := mul_le_mul_of_nonneg_right hKStep hS'0
      have hm2 := mul_le_mul_of_nonneg_right hLamStep hW'0
      linarith
  intro t k hk hlt vE hvE
  obtain ⟨oE, oH, W, S_m, vH, hHw, hofE, hofH, hW, hW0, hWLm, hS0, hoES, hSVW, hErr⟩ :=
    hInd t k hk hlt vE hvE
  have hPhiG : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) ≤ G.toField :=
    potValOpt_le_G hPot hk (hmOk t k hk hlt)
  have hkN : (k : ℝ) ≤ N_max := Nat.cast_le.mpr hk
  refine ⟨oE, oH, W, S_m, vH, hHw, hofE, hofH, hW, hW0,
    by have := mul_le_mul_of_nonneg_right hkN hLmStep; linarith, hS0, hoES, hSVW, ?_⟩
  have hm1 : (potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (1 + κ0.toField) - 1) * S_m ≤
      (G.toField * (1 + κ0.toField) - 1) * S_m :=
    mul_le_mul_of_nonneg_right
      (by have := mul_le_mul_of_nonneg_right hPhiG (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith) hS0
  have hLam : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (lam0.toField + (k : ℝ) * lamStep.toField) ≤
      G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) :=
    mul_le_mul hPhiG (by have := mul_le_mul_of_nonneg_right hkN hlamStep; linarith) (by positivity) (by linarith)
  have hm2 := mul_le_mul_of_nonneg_right hLam hW0
  have hTau : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (τ0.toField + (k : ℝ) * τStep.toField) ≤
      G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) :=
    mul_le_mul hPhiG (by have := mul_le_mul_of_nonneg_right hkN hτStep; linarith) (by positivity) (by linarith)
  linarith

/-- Wrap a fold-result bound proved for all `0 ≤ k ≤ N_max` into `ShiftDyHolds` on a call
`.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg`, using `evalIntIv_nonneg64_sound` for `0 ≤ kv ≤ N_max`. -/
theorem rule_shift_rowSumFoldCall {S : KernelNumericsSummary} {N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm} {out : DyEst}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hkLe : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hOutValid : out.valid = true) (hOutLo0 : out.lo.le Dy.zero = true)
    {ρF αF BF : ℝ}
    (hρLe : ρF ≤ out.rel.toField) (hαLe : αF ≤ out.abs.toField) (hBLe : BF ≤ out.hi.toField)
    (hFold : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
          0 ≤ ex ∧ ex ≤ BF ∧ |hw - ex| ≤ ρF * ex + αF) :
    ShiftDyHolds S.shiftSites out unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
  simp only [DyEst.valid, Bool.and_eq_true] at hOutValid
  have hRel0 : (0 : ℝ) ≤ out.rel.toField := Dy.nonneg_sound hOutValid.1.1
  have hAbs0 : (0 : ℝ) ≤ out.abs.toField := Dy.nonneg_sound hOutValid.1.2
  have hLo0 : (out.lo.toField : ℝ) ≤ 0 := by simpa using Dy.le_sound (𝕜 := ℝ) hOutLo0
  refine ⟨hRel0, hAbs0, fun vE hvE => ?_⟩
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkNoR hkNe] at hvk
  cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
  rename_i tv kv
  simp only [Fn2.evalVal] at hf
  rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kv) rfl] at hf
  obtain ⟨hkv0, hkvN, hltTrips⟩ := hkLe kv hvk
  set kNat : ℕ := kv.toNat
  have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
  have hkLeN : kNat ≤ N_max := by omega
  rw [← hkEq] at hf
  obtain ⟨ex, hw, vH, hHw0, hofE, hofH, hex0, hexB, hErr⟩ :=
    hFold tv kNat hkLeN (fun j hj => hltTrips tv hvt j (by omega)) vE hf
  have hHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg).hwVal unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt, hwVal_eq_evalVal _ _ _ _ hkNoR, hvk,
      Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kNat) rfl]
    exact hHw0
  refine ⟨ex, hw, vH, hHw, hofE, hofH, hLo0.trans hex0, hexB.trans hBLe, ?_⟩
  rw [abs_of_nonneg hex0]
  have hm := mul_le_mul_of_nonneg_right hρLe hex0
  linarith

/-- Wrap an `AvgHolds` fold-result bound into `AvgHolds` on a call `.app2 (.carried ...) tArg kArg`. -/
theorem rule_shift_avgMmaFoldCall {S : KernelNumericsSummary} {N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ}
    {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm} {κOut lamOut V τOut LmOut : Dy}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hkLe : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hNonneg : κOut.nonneg = true ∧ lamOut.nonneg = true ∧ V.nonneg = true ∧ τOut.nonneg = true ∧ LmOut.nonneg = true)
    {κF lamF τF LmF : ℝ}
    (hκLe : κF ≤ κOut.toField) (hlamLe : lamF ≤ lamOut.toField)
    (hτLe : τF ≤ τOut.toField) (hLmLe : LmF ≤ LmOut.toField)
    (hFold : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
          0 ≤ W ∧ W ≤ LmF ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤ κF * S_m + lamF * W + τF) :
    AvgHolds S.shiftSites κOut lamOut V τOut LmOut unspecified envS envHw envW0 M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
  refine ⟨Dy.nonneg_sound hNonneg.1, Dy.nonneg_sound hNonneg.2.1, Dy.nonneg_sound hNonneg.2.2.1,
    Dy.nonneg_sound hNonneg.2.2.2.1, Dy.nonneg_sound hNonneg.2.2.2.2, fun vE hvE => ?_⟩
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkNoR hkNe] at hvk
  cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
  rename_i tv kv
  simp only [Fn2.evalVal] at hf
  rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kv) rfl] at hf
  obtain ⟨hkv0, hkvN, hltTrips⟩ := hkLe kv hvk
  set kNat : ℕ := kv.toNat
  have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
  have hkLeN : kNat ≤ N_max := by omega
  rw [← hkEq] at hf
  obtain ⟨oE, oH, W, S_m, vH, hHw0, hofE, hofH, hW0, hW0nn, hWLm, hS0, hoES, hSVW, hErr⟩ :=
    hFold tv kNat hkLeN (fun j hj => hltTrips tv hvt j (by omega)) vE hf
  have hHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg).hwVal unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt, hwVal_eq_evalVal _ _ _ _ hkNoR, hvk,
      Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kNat) rfl]
    exact hHw0
  have hW : weightSumVal S.shiftSites unspecified envS envHw envW0 M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) = some W := by
    have htS : shiftVal S.shiftSites unspecified envS envHw M0 tArg = some (.int tv) := by
      rw [shiftVal_of_noRounding hsh htNoR htNe]; exact hvt
    have hkS : shiftVal S.shiftSites unspecified envS envHw M0 kArg = some (.int kv) := by
      rw [shiftVal_of_noRounding hsh hkNoR hkNe]; exact hvk
    simp only [weightSumVal, htS, hkS, Option.bind_eq_bind, Option.bind_some, ← hkEq, hW0]
  refine ⟨oE, oH, W, S_m, vH, hHw, hofE, hofH, hW, hW0nn, hWLm.trans hLmLe, hS0, hoES, hSVW, ?_⟩
  have hm1 := mul_le_mul_of_nonneg_right hκLe hS0
  have hm2 := mul_le_mul_of_nonneg_right hlamLe hW0nn
  linarith

/-- One rescaling step `mul.ftz(acc, sTerm)` for a non-negative `row_sum` accumulator with
`0 ≤ accEx ≤ B` and `|accHw - accEx| ≤ ρ * accEx + α`, driven by `RescaleHolds`. -/
theorem rule_rowSum_rescaleMul {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ηRes ηM : Dy} {ρ α B : ℝ}
    (hnm : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = false)
    (hρ0 : 0 ≤ ρ) (hα0 : 0 ≤ α) (hB0 : 0 ≤ B)
    (hRes : RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur sTerm)
    (hδsCap : (ηRes.toField : ℝ) + ηM.toField * ((2 * mBound : ℕ) : ℝ) ≤ 1)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B ∧ |hw - ex| ≤ ρ * ex + α)
    (hAccSmall : B * (1 + ρ) + α ≤ (2 : ℝ) ^ (30 : ℤ)) :
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = some vE →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B ∧
        |hw - ex| ≤
          ((1 + ρ) * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * ex +
          (α * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) +
            (2 : ℝ) ^ (-90 : ℤ)) := by
  intro vE hvE
  obtain ⟨va, vs, hva, hvs, hf⟩ := shiftVal_app2_some hnm hvE
  obtain ⟨aE, aH, vaH, haHw, hofAE, hofAH, ha0, haB, haErr⟩ := hAcc va hva
  obtain ⟨sE, sH, vsH, hsHw, hofSE, hofSH, hs0, hs1, hNoDrop, hDM0, hDMLe, hsErr⟩ := hRes.errOpt hvs
  set δs : ℝ := ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)
  have hδs0 : 0 ≤ δs := add_nonneg hRes.1 (mul_nonneg hRes.2.1 hDM0)
  have hδsCap' : δs ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hDMLe hRes.2.1
    dsimp only [δs]; linarith
  have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]; split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  set pIn : ℝ := flushVal .fp32 ftz aH * flushVal .fp32 ftz sH
  have haHAbs : |aH| ≤ (1 + ρ) * aE + α := by
    have := abs_sub_abs_le_abs_sub aH aE; rw [abs_of_nonneg ha0] at this; linarith
  have haHCap : |aH| ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have : (1 + ρ) * aE ≤ (1 + ρ) * B := mul_le_mul_of_nonneg_left haB (by linarith)
    linarith
  have hsHAbs : |sH| ≤ (1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ) := by
    have := abs_sub_abs_le_abs_sub sH sE; rw [abs_of_nonneg hs0] at this; linarith
  have hFlAH : |flushVal .fp32 ftz aH| ≤ (2 : ℝ) ^ (30 : ℤ) :=
    (abs_flushVal_le .fp32 ftz aH).trans haHCap
  have hFlSH : |flushVal .fp32 ftz sH| ≤ 3 := by
    have h1 := (abs_flushVal_le .fp32 ftz sH).trans hsHAbs
    have h2 : (1 + δs) * sE ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith
    have h3 : (2 : ℝ) ^ (-124 : ℤ) ≤ 1 := by norm_num
    linarith only [h1, h2, h3]
  have hpInMax : |pIn| ≤ FloatFormat.fp32.maxFinite := by
    rw [show pIn = flushVal .fp32 ftz aH * flushVal .fp32 ftz sH from rfl, abs_mul]
    have h1 : |flushVal .fp32 ftz aH| * |flushVal .fp32 ftz sH| ≤ (2 : ℝ) ^ (30 : ℤ) * 3 :=
      mul_le_mul hFlAH hFlSH (abs_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ (30 : ℤ) * 3 ≤ (2 : ℝ) ^ (127 : ℤ) := by norm_num
    exact (h1.trans h2).trans (two_zpow_le_fp32_maxFinite le_rfl)
  obtain ⟨rH, hrH⟩ := hwFit_some_of_abs_le .f32 ftz hpInMax
  have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrH hpInMax
  have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by
    simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
  have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-125 : ℤ) := by
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    simp only [fitEta, roundEta, hemin, hp]; split_ifs <;> norm_num
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
  have hpInDiff : |pIn - aE * sE| ≤
      ((1 + ρ) * (1 + δs) - 1) * (aE * sE) + α * (1 + δs) + (2 : ℝ) ^ (-91 : ℤ) := by
    have hFlA := hflBound aH
    have hFlS := hflBound sH
    have haFlDiff : |flushVal .fp32 ftz aH - aE| ≤ ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ) := by
      have := abs_sub_le (flushVal .fp32 ftz aH) aH aE; linarith only [this, hFlA, haErr]
    have hsFlDiff : |flushVal .fp32 ftz sH - sE| ≤ δs * sE + (2 : ℝ) ^ (-123 : ℤ) := by
      have := abs_sub_le (flushVal .fp32 ftz sH) sH sE
      have hconst : (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-123 : ℤ) := by norm_num
      linarith only [this, hFlS, hsErr, hconst]
    have heq : pIn - aE * sE = (flushVal .fp32 ftz aH - aE) * flushVal .fp32 ftz sH +
        aE * (flushVal .fp32 ftz sH - sE) := by simp [pIn]; ring
    rw [heq]
    have htri := abs_add_le ((flushVal .fp32 ftz aH - aE) * flushVal .fp32 ftz sH) (aE * (flushVal .fp32 ftz sH - sE))
    rw [abs_mul, abs_mul, abs_of_nonneg ha0] at htri
    have hFlSH' : |flushVal .fp32 ftz sH| ≤ (1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ) :=
      (abs_flushVal_le .fp32 ftz sH).trans hsHAbs
    have h1 : |flushVal .fp32 ftz aH - aE| * |flushVal .fp32 ftz sH| ≤
        (ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ)) * ((1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ)) :=
      mul_le_mul haFlDiff hFlSH' (abs_nonneg _) (by positivity)
    have h2 : aE * |flushVal .fp32 ftz sH - sE| ≤ aE * (δs * sE + (2 : ℝ) ^ (-123 : ℤ)) :=
      mul_le_mul_of_nonneg_left hsFlDiff ha0
    have hTiny1 : (ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have ha1 : ρ * aE + α ≤ (2 : ℝ) ^ (30 : ℤ) := by
        have hm := mul_le_mul_of_nonneg_left haB hρ0; linarith only [hm, ha0, hB0, hAccSmall]
      have hm2 := mul_le_mul_of_nonneg_right (by linarith only [ha1] : ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ) ≤ (2 : ℝ) ^ (30 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-124 : ℤ))
      have hc : ((2 : ℝ) ^ (30 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc
    have hTiny2 : aE * (2 : ℝ) ^ (-123 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have ha1 : aE ≤ (2 : ℝ) ^ (30 : ℤ) := by
        have hm := mul_nonneg hB0 hρ0; linarith only [haB, hm, hα0, hAccSmall]
      have hm2 := mul_le_mul_of_nonneg_right ha1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-123 : ℤ))
      have hc : (2 : ℝ) ^ (30 : ℤ) * (2 : ℝ) ^ (-123 : ℤ) = (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc.le
    have hTiny3 : (2 : ℝ) ^ (-126 : ℤ) * ((1 + δs) * sE) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have hle2 : (1 + δs) * sE ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith
      have hm2 := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-126 : ℤ))
      have hc : (2 : ℝ) ^ (-126 : ℤ) * 2 ≤ (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc
    have hTiny4 : α * ((1 + δs) * sE) ≤ α * (1 + δs) :=
      mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith) hα0
    have hExpand : (ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ)) * ((1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ)) +
        aE * (δs * sE + (2 : ℝ) ^ (-123 : ℤ)) =
        ((1 + ρ) * (1 + δs) - 1) * (aE * sE) + α * ((1 + δs) * sE) +
        (ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) +
        aE * (2 : ℝ) ^ (-123 : ℤ) + (2 : ℝ) ^ (-126 : ℤ) * ((1 + δs) * sE) := by ring
    have hSum3 : (2 : ℝ) ^ (-93 : ℤ) + (2 : ℝ) ^ (-93 : ℤ) + (2 : ℝ) ^ (-93 : ℤ) ≤ (2 : ℝ) ^ (-91 : ℤ) := by norm_num
    linarith only [htri, h1, h2, hTiny1, hTiny2, hTiny3, hTiny4, hExpand, hSum3]
  have hrErr : |rH - aE * sE| ≤
      ((1 + ρ) * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * (aE * sE) +
      (α * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ)) := by
    have htri := abs_sub_le rH pIn (aE * sE)
    have hpAbs : |pIn| ≤ aE * sE + |pIn - aE * sE| := by
      have := abs_sub_abs_le_abs_sub pIn (aE * sE); rw [abs_of_nonneg (mul_nonneg ha0 hs0)] at this; linarith
    have hmul : (2 : ℝ) ^ (-24 : ℤ) * |pIn| ≤ (2 : ℝ) ^ (-24 : ℤ) * (aE * sE) + (2 : ℝ) ^ (-24 : ℤ) * |pIn - aE * sE| := by
      have := mul_le_mul_of_nonneg_left hpAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ)); linarith
    have hmul2 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * |pIn - aE * sE| ≤
        (1 + (2 : ℝ) ^ (-24 : ℤ)) * (((1 + ρ) * (1 + δs) - 1) * (aE * sE) + α * (1 + δs) + (2 : ℝ) ^ (-91 : ℤ)) :=
      mul_le_mul_of_nonneg_left hpInDiff (by positivity)
    have hconst : (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (-91 : ℤ) + (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ (-90 : ℤ) := by norm_num
    have hAlg : (2 : ℝ) ^ (-24 : ℤ) * (aE * sE) +
        (1 + (2 : ℝ) ^ (-24 : ℤ)) * (((1 + ρ) * (1 + δs) - 1) * (aE * sE) + α * (1 + δs) + (2 : ℝ) ^ (-91 : ℤ)) =
        ((1 + ρ) * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * (aE * sE) +
        α * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (-91 : ℤ) := by ring
    linarith only [htri, hrRound, hmul, hmul2, hfitEtaLe, hconst, hAlg]
  rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vs, exactLanes_scalar _ _ rfl,
    elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofSE,
    Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
  have hHw : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm).hwVal unspecified envHw M0 =
      some (.num .fp32 (rH : ExtReal ℝ)) := by
    simp only [SymTerm.hwVal, haHw, hsHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofSH,
      Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
    simp only [FP.bin, FP.mul, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
    rw [show flushVal .fp32 ftz aH * flushVal .fp32 ftz sH = pIn from rfl, hrH]; rfl
  refine ⟨hNoDrop, aE * sE, rH, .num .fp32 (rH : ExtReal ℝ), hHw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
    mul_nonneg ha0 hs0, by have := mul_le_mul_of_nonneg_left hs1 ha0; linarith,
    by simpa only [δs, add_assoc] using hrErr⟩

/-- One non-negative `add.ftz(acc, p)` step inside a `row_sum` update chain: preserves `0 ≤ ex ≤ B + eP.hi`
and combines `acc`'s relative/absolute error `(ρ, α)` with `p`'s `ShiftDyHolds` (`0 ≤ eP.lo`), multiplying
by `1 + 2^-24` once per addition. -/
theorem rule_rowSum_addStep {sites : List Nat} {ftz : Bool}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {acc p : SymTerm} {eP : DyEst} {ρ α B : ℝ}
    (hnm : readsMath (.app2 (.fbin .add { ftz := ftz } .f32) acc p) = false)
    (hρ0 : 0 ≤ ρ) (hα0 : 0 ≤ α) (hB0 : 0 ≤ B)
    (hePLo0 : (0 : ℝ) ≤ eP.lo.toField) (hρP : eP.rel.toField ≤ ρ)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B ∧ |hw - ex| ≤ ρ * ex + α)
    (hp : ShiftDyHolds sites eP unspecified envS envHw M0 .fp32 p)
    (hMax : (1 + ρ) * (B + eP.hi.toField) + (α + eP.abs.toField) ≤ (2 : ℝ) ^ (126 : ℤ)) :
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .add { ftz := ftz } .f32) acc p) = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 (.fbin .add { ftz := ftz } .f32) acc p).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B + eP.hi.toField ∧
        |hw - ex| ≤
          ((1 + ρ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * ex +
          ((α + eP.abs.toField) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-124 : ℤ)) := by
  intro vE hvE
  obtain ⟨va, vp, hva, hvp, hf⟩ := shiftVal_app2_some hnm hvE
  obtain ⟨aE, aH, vaH, haHw, hofAE, hofAH, ha0, haB, haErr⟩ := hAcc va hva
  obtain ⟨pE, pH, vpH, hpHw, hofPE, hofPH, hpLo, hpHi, hpErr⟩ := hp.2.2 vp hvp
  have hp0 : 0 ≤ pE := hePLo0.trans hpLo
  rw [abs_of_nonneg hp0] at hpErr
  have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]; split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  set sIn : ℝ := flushVal .fp32 ftz aH + flushVal .fp32 ftz pH
  have hsInDiff : |sIn - (aE + pE)| ≤ ρ * (aE + pE) + (α + eP.abs.toField) + (2 : ℝ) ^ (-125 : ℤ) := by
    have h1 := hflBound aH; have h2 := hflBound pH
    have heq : sIn - (aE + pE) = (flushVal .fp32 ftz aH - aH) + (aH - aE) +
        (flushVal .fp32 ftz pH - pH) + (pH - pE) := by simp [sIn]; ring
    rw [heq]
    have ht1 := abs_add_le ((flushVal .fp32 ftz aH - aH) + (aH - aE) + (flushVal .fp32 ftz pH - pH)) (pH - pE)
    have ht2 := abs_add_le ((flushVal .fp32 ftz aH - aH) + (aH - aE)) (flushVal .fp32 ftz pH - pH)
    have ht3 := abs_add_le (flushVal .fp32 ftz aH - aH) (aH - aE)
    have hmP : eP.rel.toField * pE ≤ ρ * pE := mul_le_mul_of_nonneg_right hρP hp0
    have hconst : (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-126 : ℤ) = (2 : ℝ) ^ (-125 : ℤ) := by norm_num
    linarith only [ht1, ht2, ht3, h1, h2, haErr, hpErr, hmP, hconst]
  have hsInAbs : |sIn| ≤ (1 + ρ) * (aE + pE) + (α + eP.abs.toField) + (2 : ℝ) ^ (-125 : ℤ) := by
    have := abs_sub_abs_le_abs_sub sIn (aE + pE)
    rw [abs_of_nonneg (add_nonneg ha0 hp0)] at this; linarith only [this, hsInDiff]
  have hsInMax : |sIn| ≤ FloatFormat.fp32.maxFinite := by
    have h1 : (1 + ρ) * (aE + pE) ≤ (1 + ρ) * (B + eP.hi.toField) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (2 : ℝ) ^ (126 : ℤ) + (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ (127 : ℤ) := by norm_num
    exact (by linarith only [hsInAbs, h1, hMax, h2] : |sIn| ≤ (2 : ℝ) ^ (127 : ℤ)).trans (two_zpow_le_fp32_maxFinite le_rfl)
  obtain ⟨rH, hrH⟩ := hwFit_some_of_abs_le .f32 ftz hsInMax
  have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrH hsInMax
  have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by
    simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
  have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ) := by
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    simp only [fitEta, roundEta, hemin, hp]; split_ifs <;> norm_num
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
  rw [evalVal_fbin_exact envS M0 .add { ftz := ftz } rfl .f32 va vp, exactLanes_scalar _ _ rfl,
    elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofPE,
    Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  have hHw : (SymTerm.app2 (.fbin .add { ftz := ftz } .f32) acc p).hwVal unspecified envHw M0 =
      some (.num .fp32 (rH : ExtReal ℝ)) := by
    simp only [SymTerm.hwVal, haHw, hpHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofPH,
      Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
    simp only [FP.bin, FP.add, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
    rw [show flushVal .fp32 ftz aH + flushVal .fp32 ftz pH = sIn from rfl, hrH]; rfl
  refine ⟨aE + pE, rH, .num .fp32 (rH : ExtReal ℝ), hHw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
    add_nonneg ha0 hp0, by linarith, ?_⟩
  have htri := abs_sub_le rH sIn (aE + pE)
  have hmul := mul_le_mul_of_nonneg_left hsInAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
  have hconst : (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (-125 : ℤ) + ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) ≤
      (2 : ℝ) ^ (-124 : ℤ) := by norm_num
  have hAlg : (2 : ℝ) ^ (-24 : ℤ) * ((1 + ρ) * (aE + pE) + (α + eP.abs.toField) + (2 : ℝ) ^ (-125 : ℤ)) +
      (ρ * (aE + pE) + (α + eP.abs.toField) + (2 : ℝ) ^ (-125 : ℤ)) =
      ((1 + ρ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * (aE + pE) +
      (α + eP.abs.toField) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (-125 : ℤ) := by ring
  linarith only [htri, hrRound, hmul, hsInDiff, hfitEtaLe, hconst, hAlg]

/-- One fused rescale-and-add step `ffma.ftz(acc, sTerm, p)` for a non-negative `row_sum` accumulator
(`flash_fwd_kernel`'s exact update head!), paying only ONE `1 + 2^-24` rounding for both multiply and add. -/
theorem rule_rowSum_rescaleFma {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm p : SymTerm} {ηRes ηM : Dy} {eP : DyEst} {ρ α B : ℝ}
    (hnm : readsMath (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p) = false)
    (hρ0 : 0 ≤ ρ) (hα0 : 0 ≤ α) (hB0 : 0 ≤ B)
    (hePLo0 : (0 : ℝ) ≤ eP.lo.toField) (hρP : eP.rel.toField ≤ ρ)
    (hRes : RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur sTerm)
    (hδsCap : (ηRes.toField : ℝ) + ηM.toField * ((2 * mBound : ℕ) : ℝ) ≤ 1)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B ∧ |hw - ex| ≤ ρ * ex + α)
    (hp : ShiftDyHolds sites eP unspecified envS envHw M0 .fp32 p)
    (hAccSmall : B * (1 + ρ) + α ≤ (2 : ℝ) ^ (30 : ℤ))
    (hPSmall : (1 + eP.rel.toField) * eP.hi.toField + eP.abs.toField ≤ (2 : ℝ) ^ (30 : ℤ)) :
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p) = some vE →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app3 (.ffma { ftz := ftz } .f32) acc sTerm p).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B + eP.hi.toField ∧
        |hw - ex| ≤
          ((1 + ρ) * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * ex +
          ((α * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + eP.abs.toField) *
            (1 + (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-89 : ℤ)) := by
  intro vE hvE
  obtain ⟨va, vs, vp, hva, hvs, hvp, hf⟩ := shiftVal_ffma_some hnm hvE
  obtain ⟨aE, aH, vaH, haHw, hofAE, hofAH, ha0, haB, haErr⟩ := hAcc va hva
  obtain ⟨sE, sH, vsH, hsHw, hofSE, hofSH, hs0, hs1, hNoDrop, hDM0, hDMLe, hsErr⟩ := hRes.errOpt hvs
  obtain ⟨pE, pH, vpH, hpHw, hofPE, hofPH, hpLo, hpHi, hpErr⟩ := hp.2.2 vp hvp
  have hp0 : 0 ≤ pE := hePLo0.trans hpLo
  rw [abs_of_nonneg hp0] at hpErr
  set δs : ℝ := ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)
  have hδs0 : 0 ≤ δs := add_nonneg hRes.1 (mul_nonneg hRes.2.1 hDM0)
  have hδsCap' : δs ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hDMLe hRes.2.1
    dsimp only [δs]; linarith
  have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]; split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  set prodIn : ℝ := flushVal .fp32 ftz aH * flushVal .fp32 ftz sH
  set fmaIn : ℝ := prodIn + flushVal .fp32 ftz pH
  have haHAbs : |aH| ≤ (1 + ρ) * aE + α := by
    have := abs_sub_abs_le_abs_sub aH aE; rw [abs_of_nonneg ha0] at this; linarith
  have haHCap : |aH| ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have : (1 + ρ) * aE ≤ (1 + ρ) * B := mul_le_mul_of_nonneg_left haB (by linarith)
    linarith
  have hsHAbs : |sH| ≤ (1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ) := by
    have := abs_sub_abs_le_abs_sub sH sE; rw [abs_of_nonneg hs0] at this; linarith
  have hpHCap : |pH| ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub pH pE; rw [abs_of_nonneg hp0] at h1
    have h2 : (1 + eP.rel.toField) * pE ≤ (1 + eP.rel.toField) * eP.hi.toField :=
      mul_le_mul_of_nonneg_left hpHi (by linarith [hp.1])
    linarith
  have hFlAH : |flushVal .fp32 ftz aH| ≤ (2 : ℝ) ^ (30 : ℤ) := (abs_flushVal_le .fp32 ftz aH).trans haHCap
  have hFlSH : |flushVal .fp32 ftz sH| ≤ 3 := by
    have h1 := (abs_flushVal_le .fp32 ftz sH).trans hsHAbs
    have h2 : (1 + δs) * sE ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith
    have h3 : (2 : ℝ) ^ (-124 : ℤ) ≤ 1 := by norm_num
    linarith only [h1, h2, h3]
  have hFlPH : |flushVal .fp32 ftz pH| ≤ (2 : ℝ) ^ (30 : ℤ) := (abs_flushVal_le .fp32 ftz pH).trans hpHCap
  have hfmaInMax : |fmaIn| ≤ FloatFormat.fp32.maxFinite := by
    have ht := abs_add_le prodIn (flushVal .fp32 ftz pH)
    have h1 : |prodIn| ≤ (2 : ℝ) ^ (30 : ℤ) * 3 := by
      rw [show prodIn = flushVal .fp32 ftz aH * flushVal .fp32 ftz sH from rfl, abs_mul]
      exact mul_le_mul hFlAH hFlSH (abs_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ (30 : ℤ) * 3 + (2 : ℝ) ^ (30 : ℤ) ≤ (2 : ℝ) ^ (127 : ℤ) := by norm_num
    exact (by linarith only [ht, h1, hFlPH, h2] : |fmaIn| ≤ (2 : ℝ) ^ (127 : ℤ)).trans (two_zpow_le_fp32_maxFinite le_rfl)
  obtain ⟨rH, hrH⟩ := hwFit_some_of_abs_le .f32 ftz hfmaInMax
  have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrH hfmaInMax
  have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by
    simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
  have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-125 : ℤ) := by
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp' : FloatFormat.fp32.p = 24 := by decide
    simp only [fitEta, roundEta, hemin, hp']; split_ifs <;> norm_num
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
  have hprodInDiff : |prodIn - aE * sE| ≤ ((1 + ρ) * (1 + δs) - 1) * (aE * sE) + α * (1 + δs) + (2 : ℝ) ^ (-91 : ℤ) := by
    have hFlA := hflBound aH; have hFlS := hflBound sH
    have haFlDiff : |flushVal .fp32 ftz aH - aE| ≤ ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ) := by
      have := abs_sub_le (flushVal .fp32 ftz aH) aH aE; linarith only [this, hFlA, haErr]
    have hsFlDiff : |flushVal .fp32 ftz sH - sE| ≤ δs * sE + (2 : ℝ) ^ (-123 : ℤ) := by
      have := abs_sub_le (flushVal .fp32 ftz sH) sH sE
      have hc : (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-123 : ℤ) := by norm_num
      linarith only [this, hFlS, hsErr, hc]
    have heq : prodIn - aE * sE = (flushVal .fp32 ftz aH - aE) * flushVal .fp32 ftz sH +
        aE * (flushVal .fp32 ftz sH - sE) := by simp [prodIn]; ring
    rw [heq]
    have htri := abs_add_le ((flushVal .fp32 ftz aH - aE) * flushVal .fp32 ftz sH) (aE * (flushVal .fp32 ftz sH - sE))
    rw [abs_mul, abs_mul, abs_of_nonneg ha0] at htri
    have hFlSH' : |flushVal .fp32 ftz sH| ≤ (1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ) :=
      (abs_flushVal_le .fp32 ftz sH).trans hsHAbs
    have h1 : |flushVal .fp32 ftz aH - aE| * |flushVal .fp32 ftz sH| ≤
        (ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ)) * ((1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ)) :=
      mul_le_mul haFlDiff hFlSH' (abs_nonneg _) (by positivity)
    have h2 : aE * |flushVal .fp32 ftz sH - sE| ≤ aE * (δs * sE + (2 : ℝ) ^ (-123 : ℤ)) :=
      mul_le_mul_of_nonneg_left hsFlDiff ha0
    have hTiny1 : (ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have ha1 : ρ * aE + α ≤ (2 : ℝ) ^ (30 : ℤ) := by
        have hm := mul_le_mul_of_nonneg_left haB hρ0; linarith only [hm, ha0, hB0, hAccSmall]
      have hm2 := mul_le_mul_of_nonneg_right (by linarith only [ha1] : ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ) ≤ (2 : ℝ) ^ (30 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-124 : ℤ))
      have hc : ((2 : ℝ) ^ (30 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc
    have hTiny2 : aE * (2 : ℝ) ^ (-123 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have ha1 : aE ≤ (2 : ℝ) ^ (30 : ℤ) := by
        have hm := mul_nonneg hB0 hρ0; linarith only [haB, hm, hα0, hAccSmall]
      have hm2 := mul_le_mul_of_nonneg_right ha1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-123 : ℤ))
      have hc : (2 : ℝ) ^ (30 : ℤ) * (2 : ℝ) ^ (-123 : ℤ) = (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc.le
    have hTiny3 : (2 : ℝ) ^ (-126 : ℤ) * ((1 + δs) * sE) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have hle2 : (1 + δs) * sE ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith
      have hm2 := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-126 : ℤ))
      have hc : (2 : ℝ) ^ (-126 : ℤ) * 2 ≤ (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc
    have hTiny4 : α * ((1 + δs) * sE) ≤ α * (1 + δs) :=
      mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith) hα0
    have hExpand : (ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ)) * ((1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ)) +
        aE * (δs * sE + (2 : ℝ) ^ (-123 : ℤ)) =
        ((1 + ρ) * (1 + δs) - 1) * (aE * sE) + α * ((1 + δs) * sE) +
        (ρ * aE + α + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) +
        aE * (2 : ℝ) ^ (-123 : ℤ) + (2 : ℝ) ^ (-126 : ℤ) * ((1 + δs) * sE) := by ring
    have hSum3 : (2 : ℝ) ^ (-93 : ℤ) + (2 : ℝ) ^ (-93 : ℤ) + (2 : ℝ) ^ (-93 : ℤ) ≤ (2 : ℝ) ^ (-91 : ℤ) := by norm_num
    linarith only [htri, h1, h2, hTiny1, hTiny2, hTiny3, hTiny4, hExpand, hSum3]
  have hfmaInDiff : |fmaIn - (aE * sE + pE)| ≤
      ((1 + ρ) * (1 + δs) - 1) * (aE * sE + pE) + (α * (1 + δs) + eP.abs.toField) + (2 : ℝ) ^ (-90 : ℤ) := by
    have heq : fmaIn - (aE * sE + pE) = (prodIn - aE * sE) + ((flushVal .fp32 ftz pH - pH) + (pH - pE)) := by
      simp [fmaIn]; ring
    rw [heq]
    have ht1 := abs_add_le (prodIn - aE * sE) ((flushVal .fp32 ftz pH - pH) + (pH - pE))
    have ht2 := abs_add_le (flushVal .fp32 ftz pH - pH) (pH - pE)
    have hflP := hflBound pH
    have hRelP : eP.rel.toField ≤ (1 + ρ) * (1 + δs) - 1 := by nlinarith
    have hmP := mul_le_mul_of_nonneg_right hRelP hp0
    have hc : (2 : ℝ) ^ (-91 : ℤ) + (2 : ℝ) ^ (-126 : ℤ) ≤ (2 : ℝ) ^ (-90 : ℤ) := by norm_num
    linarith only [ht1, ht2, hprodInDiff, hflP, hpErr, hmP, hc]
  have hrErr : |rH - (aE * sE + pE)| ≤
      ((1 + ρ) * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * (aE * sE + pE) +
      ((α * (1 + δs) + eP.abs.toField) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-89 : ℤ)) := by
    have htri := abs_sub_le rH fmaIn (aE * sE + pE)
    have hfAbs : |fmaIn| ≤ (aE * sE + pE) + |fmaIn - (aE * sE + pE)| := by
      have := abs_sub_abs_le_abs_sub fmaIn (aE * sE + pE)
      rw [abs_of_nonneg (add_nonneg (mul_nonneg ha0 hs0) hp0)] at this; linarith
    have hm1 := mul_le_mul_of_nonneg_left hfAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
    have hm2 := mul_le_mul_of_nonneg_left hfmaInDiff (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-24 : ℤ))
    have hc : (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (-90 : ℤ) + (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ (-89 : ℤ) := by norm_num
    have hAlg : (2 : ℝ) ^ (-24 : ℤ) * (aE * sE + pE) +
        (1 + (2 : ℝ) ^ (-24 : ℤ)) * (((1 + ρ) * (1 + δs) - 1) * (aE * sE + pE) +
          (α * (1 + δs) + eP.abs.toField) + (2 : ℝ) ^ (-90 : ℤ)) =
        ((1 + ρ) * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * (aE * sE + pE) +
        (α * (1 + δs) + eP.abs.toField) * (1 + (2 : ℝ) ^ (-24 : ℤ)) +
        (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (-90 : ℤ) := by ring
    linarith only [htri, hrRound, hm1, hm2, hfitEtaLe, hc, hAlg]
  rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 va vs vp, exactLanes_scalar _ _ rfl,
    elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofSE,
    elem_of_ofVal (ty := .f32) rfl hofPE, Option.bind_some, Option.bind_some, Option.bind_some] at hf
  simp only [FP.fma, FP.mul, FP.add, Option.bind_some, Option.map_some, Option.some.injEq] at hf; subst hf
  have hHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32) acc sTerm p).hwVal unspecified envHw M0 =
      some (.num .fp32 (rH : ExtReal ℝ)) := by
    simp only [SymTerm.hwVal, haHw, hsHw, hpHw, Option.bind_eq_bind, Option.bind_some]
    apply fn3_hwEvalWithInf_of_some
    simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAH,
      elem_of_ofVal (ty := .f32) rfl hofSH, elem_of_ofVal (ty := .f32) rfl hofPH,
      Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true,
      flushIn_coe, ↓reduceIte, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
    simp only [FP.fma, FP.mul, FP.add, Option.bind_some]
    rw [show flushVal .fp32 ftz aH * flushVal .fp32 ftz sH + flushVal .fp32 ftz pH = fmaIn from rfl, hrH]; rfl
  refine ⟨hNoDrop, aE * sE + pE, rH, .num .fp32 (rH : ExtReal ℝ), hHw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
    add_nonneg (mul_nonneg ha0 hs0) hp0, by have := mul_le_mul_of_nonneg_left hs1 ha0; linarith,
    by simpa only [δs, add_assoc] using hrErr⟩

/-- One rescaling step `mul.ftz(acc, sTerm)` for a weighted-MMA `AvgHolds` accumulator driven by `RescaleHolds`. -/
theorem rule_avgMma_rescaleMul {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ηRes ηM : Dy} {κ lam V τ Lm : ℝ}
    (hnm : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = false)
    (hκ0 : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hV0 : 0 ≤ V) (hτ0 : 0 ≤ τ) (hLm0 : 0 ≤ Lm)
    (hRes : RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur sTerm)
    (hδsCap : (ηRes.toField : ℝ) + ηM.toField * ((2 * mBound : ℕ) : ℝ) ≤ 1)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 acc = some W ∧
        0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤ κ * S_m + lam * W + τ)
    (hAccSmall : ((1 + κ) * V + lam) * Lm + τ ≤ (2 : ℝ) ^ (30 : ℤ)) :
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = some vE →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = some W ∧
        0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤
          ((1 + κ) * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * S_m +
          (lam * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ))) * W +
          (τ * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) +
            (2 : ℝ) ^ (-90 : ℤ)) := by
  intro vE hvE
  obtain ⟨va, vs, hva, hvs, hf⟩ := shiftVal_app2_some hnm hvE
  obtain ⟨oE, oH, W, S_m, vaH, haHw, hofAE, hofAH, hW, hW0, hWLm, hS0, hoES, hSVW, haErr⟩ := hAcc va hva
  obtain ⟨sE, sH, vsH, hsHw, hofSE, hofSH, hs0, hs1, hNoDrop, hDM0, hDMLe, hsErr⟩ := hRes.errOpt hvs
  set δs : ℝ := ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)
  have hδs0 : 0 ≤ δs := add_nonneg hRes.1 (mul_nonneg hRes.2.1 hDM0)
  have hδsCap' : δs ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hDMLe hRes.2.1
    dsimp only [δs]; linarith
  have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]; split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  set pIn : ℝ := flushVal .fp32 ftz oH * flushVal .fp32 ftz sH
  have hoHAbs : |oH| ≤ (1 + κ) * S_m + lam * W + τ := by
    have := abs_sub_abs_le_abs_sub oH oE; linarith
  have hoHCap : |oH| ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have h1 : (1 + κ) * S_m ≤ (1 + κ) * (V * W) := mul_le_mul_of_nonneg_left hSVW (by linarith)
    have h2 : ((1 + κ) * V + lam) * W ≤ ((1 + κ) * V + lam) * Lm := mul_le_mul_of_nonneg_left hWLm (by positivity)
    linarith
  have hoECap : |oE| ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have h1 : S_m ≤ V * W := hSVW
    have h2 : V * W ≤ ((1 + κ) * V + lam) * Lm := by
      have : V ≤ (1 + κ) * V + lam := by have := mul_nonneg hκ0 hV0; linarith
      exact mul_le_mul this hWLm hW0 (by positivity)
    linarith
  have hsHAbs : |sH| ≤ (1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ) := by
    have := abs_sub_abs_le_abs_sub sH sE; rw [abs_of_nonneg hs0] at this; linarith
  have hFlOH : |flushVal .fp32 ftz oH| ≤ (2 : ℝ) ^ (30 : ℤ) := (abs_flushVal_le .fp32 ftz oH).trans hoHCap
  have hFlSH : |flushVal .fp32 ftz sH| ≤ 3 := by
    have h1 := (abs_flushVal_le .fp32 ftz sH).trans hsHAbs
    have h2 : (1 + δs) * sE ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith
    have h3 : (2 : ℝ) ^ (-124 : ℤ) ≤ 1 := by norm_num
    linarith only [h1, h2, h3]
  have hpInMax : |pIn| ≤ FloatFormat.fp32.maxFinite := by
    rw [show pIn = flushVal .fp32 ftz oH * flushVal .fp32 ftz sH from rfl, abs_mul]
    have h1 : |flushVal .fp32 ftz oH| * |flushVal .fp32 ftz sH| ≤ (2 : ℝ) ^ (30 : ℤ) * 3 :=
      mul_le_mul hFlOH hFlSH (abs_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ (30 : ℤ) * 3 ≤ (2 : ℝ) ^ (127 : ℤ) := by norm_num
    exact (h1.trans h2).trans (two_zpow_le_fp32_maxFinite le_rfl)
  obtain ⟨rH, hrH⟩ := hwFit_some_of_abs_le .f32 ftz hpInMax
  have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrH hpInMax
  have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by
    simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
  have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-125 : ℤ) := by
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    simp only [fitEta, roundEta, hemin, hp]; split_ifs <;> norm_num
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
  have hpInDiff : |pIn - oE * sE| ≤
      ((1 + κ) * (1 + δs) - 1) * (S_m * sE) + (lam * (1 + δs)) * (W * sE) +
      τ * (1 + δs) + (2 : ℝ) ^ (-91 : ℤ) := by
    have hFlO := hflBound oH
    have hFlS := hflBound sH
    have hoFlDiff : |flushVal .fp32 ftz oH - oE| ≤ κ * S_m + lam * W + τ + (2 : ℝ) ^ (-126 : ℤ) := by
      have := abs_sub_le (flushVal .fp32 ftz oH) oH oE; linarith only [this, hFlO, haErr]
    have hsFlDiff : |flushVal .fp32 ftz sH - sE| ≤ δs * sE + (2 : ℝ) ^ (-123 : ℤ) := by
      have := abs_sub_le (flushVal .fp32 ftz sH) sH sE
      have hconst : (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-123 : ℤ) := by norm_num
      linarith only [this, hFlS, hsErr, hconst]
    have heq : pIn - oE * sE = (flushVal .fp32 ftz oH - oE) * flushVal .fp32 ftz sH +
        oE * (flushVal .fp32 ftz sH - sE) := by simp [pIn]; ring
    rw [heq]
    have htri := abs_add_le ((flushVal .fp32 ftz oH - oE) * flushVal .fp32 ftz sH) (oE * (flushVal .fp32 ftz sH - sE))
    rw [abs_mul, abs_mul] at htri
    have hFlSH' : |flushVal .fp32 ftz sH| ≤ (1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ) :=
      (abs_flushVal_le .fp32 ftz sH).trans hsHAbs
    have h1 : |flushVal .fp32 ftz oH - oE| * |flushVal .fp32 ftz sH| ≤
        (κ * S_m + lam * W + τ + (2 : ℝ) ^ (-126 : ℤ)) * ((1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ)) :=
      mul_le_mul hoFlDiff hFlSH' (abs_nonneg _) (by positivity)
    have h2 : |oE| * |flushVal .fp32 ftz sH - sE| ≤ S_m * (δs * sE) + |oE| * (2 : ℝ) ^ (-123 : ℤ) := by
      have hm := mul_le_mul_of_nonneg_left hsFlDiff (abs_nonneg oE)
      have hm2 := mul_le_mul_of_nonneg_right hoES (mul_nonneg hδs0 hs0)
      linarith only [hm, hm2]
    have hErrCap : κ * S_m + lam * W + τ ≤ (2 : ℝ) ^ (30 : ℤ) := by
      have h1 : κ * S_m ≤ κ * (V * W) := mul_le_mul_of_nonneg_left hSVW hκ0
      have h2 : (κ * V + lam) * W ≤ ((1 + κ) * V + lam) * Lm := by
        have : κ * V + lam ≤ (1 + κ) * V + lam := by linarith
        exact mul_le_mul this hWLm hW0 (by positivity)
      linarith only [h1, h2, hAccSmall]
    have hTiny1 : (κ * S_m + lam * W + τ + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have hm2 := mul_le_mul_of_nonneg_right (by linarith only [hErrCap] : κ * S_m + lam * W + τ + (2 : ℝ) ^ (-126 : ℤ) ≤ (2 : ℝ) ^ (30 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-124 : ℤ))
      have hc : ((2 : ℝ) ^ (30 : ℤ) + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc
    have hTiny2 : |oE| * (2 : ℝ) ^ (-123 : ℤ) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have hm2 := mul_le_mul_of_nonneg_right hoECap (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-123 : ℤ))
      have hc : (2 : ℝ) ^ (30 : ℤ) * (2 : ℝ) ^ (-123 : ℤ) = (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc.le
    have hTiny3 : (2 : ℝ) ^ (-126 : ℤ) * ((1 + δs) * sE) ≤ (2 : ℝ) ^ (-93 : ℤ) := by
      have hle2 : (1 + δs) * sE ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith
      have hm2 := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-126 : ℤ))
      have hc : (2 : ℝ) ^ (-126 : ℤ) * 2 ≤ (2 : ℝ) ^ (-93 : ℤ) := by norm_num
      exact hm2.trans hc
    have hTiny4 : τ * ((1 + δs) * sE) ≤ τ * (1 + δs) :=
      mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ 1 + δs); linarith) hτ0
    have hExpand : (κ * S_m + lam * W + τ + (2 : ℝ) ^ (-126 : ℤ)) * ((1 + δs) * sE + (2 : ℝ) ^ (-124 : ℤ)) +
        (S_m * (δs * sE) + |oE| * (2 : ℝ) ^ (-123 : ℤ)) =
        ((1 + κ) * (1 + δs) - 1) * (S_m * sE) + (lam * (1 + δs)) * (W * sE) + τ * ((1 + δs) * sE) +
        (κ * S_m + lam * W + τ + (2 : ℝ) ^ (-126 : ℤ)) * (2 : ℝ) ^ (-124 : ℤ) +
        |oE| * (2 : ℝ) ^ (-123 : ℤ) + (2 : ℝ) ^ (-126 : ℤ) * ((1 + δs) * sE) := by ring
    have hSum3 : (2 : ℝ) ^ (-93 : ℤ) + (2 : ℝ) ^ (-93 : ℤ) + (2 : ℝ) ^ (-93 : ℤ) ≤ (2 : ℝ) ^ (-91 : ℤ) := by norm_num
    linarith only [htri, h1, h2, hTiny1, hTiny2, hTiny3, hTiny4, hExpand, hSum3]
  have hrErr : |rH - oE * sE| ≤
      ((1 + κ) * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * (S_m * sE) +
      (lam * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ))) * (W * sE) +
      (τ * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ)) := by
    have htri := abs_sub_le rH pIn (oE * sE)
    have hpAbs : |pIn| ≤ S_m * sE + |pIn - oE * sE| := by
      have := abs_sub_abs_le_abs_sub pIn (oE * sE)
      have hoEs : |oE * sE| ≤ S_m * sE := by
        rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_right hoES hs0
      linarith only [this, hoEs]
    have hmul : (2 : ℝ) ^ (-24 : ℤ) * |pIn| ≤ (2 : ℝ) ^ (-24 : ℤ) * (S_m * sE) + (2 : ℝ) ^ (-24 : ℤ) * |pIn - oE * sE| := by
      have := mul_le_mul_of_nonneg_left hpAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ)); linarith
    have hmul2 := mul_le_mul_of_nonneg_left hpInDiff (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-24 : ℤ))
    have hconst : (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (-91 : ℤ) + (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ (-90 : ℤ) := by norm_num
    have hAlg : (2 : ℝ) ^ (-24 : ℤ) * (S_m * sE) +
        (1 + (2 : ℝ) ^ (-24 : ℤ)) * (((1 + κ) * (1 + δs) - 1) * (S_m * sE) +
          (lam * (1 + δs)) * (W * sE) + τ * (1 + δs) + (2 : ℝ) ^ (-91 : ℤ)) =
        ((1 + κ) * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * (S_m * sE) +
        (lam * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ))) * (W * sE) +
        τ * (1 + δs) * (1 + (2 : ℝ) ^ (-24 : ℤ)) + (1 + (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (-91 : ℤ) := by ring
    linarith only [htri, hrRound, hmul, hmul2, hfitEtaLe, hconst, hAlg]
  rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vs, exactLanes_scalar _ _ rfl,
    elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofSE,
    Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
  have hHw : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm).hwVal unspecified envHw M0 =
      some (.num .fp32 (rH : ExtReal ℝ)) := by
    simp only [SymTerm.hwVal, haHw, hsHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofSH,
      Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
    simp only [FP.bin, FP.mul, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
    rw [show flushVal .fp32 ftz oH * flushVal .fp32 ftz sH = pIn from rfl, hrH]; rfl
  have hWmul : weightSumVal sites unspecified envS envHw envW M0
      (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = some (W * sE) := by
    simp only [weightSumVal, hW, Option.bind_eq_bind, Option.bind_some, hvs, hofSE, ExtReal.toReal?_coe,
      Option.pure_def]
  refine ⟨hNoDrop, oE * sE, rH, W * sE, S_m * sE, .num .fp32 (rH : ExtReal ℝ), hHw,
    by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal], hWmul,
    mul_nonneg hW0 hs0, by have := mul_le_mul_of_nonneg_left hs1 hW0; linarith, mul_nonneg hS0 hs0,
    by rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_right hoES hs0,
    by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSVW hs0,
    by simpa only [δs, add_assoc] using hrErr⟩

private def isLg2F32 : SymTerm → Bool
  | .app1 (.fun1 .lg2 _ .f32) _ => true
  | _ => false

private def isLn2Const : SymTerm → Bool
  | .const c => c == fp32Ln2
  | _ => false

private theorem readsMath_fbinMul_eq (m : FMods) (a b : SymTerm) :
    readsMath (.app2 (.fbin .mul m .f32) a b) =
      ((isLg2F32 a && isLn2Const b) || (isLn2Const a && isLg2F32 b)) := by
  cases a with
  | const c =>
    cases b with
    | app1 f _ =>
      cases f with
      | fun1 op _ ty => cases op <;> cases ty <;> simp [readsMath, isLg2F32, isLn2Const]
      | _ => simp [readsMath, isLg2F32, isLn2Const]
    | _ => simp [readsMath, isLg2F32, isLn2Const]
  | app1 f _ =>
    cases f with
    | fun1 op _ ty => cases op <;> cases ty <;> (cases b <;> simp [readsMath, isLg2F32, isLn2Const])
    | _ => cases b <;> simp [readsMath, isLg2F32, isLn2Const]
  | _ => cases b <;> simp [readsMath, isLg2F32, isLn2Const]

private theorem readsMath_ffma_eq (m : FMods) (a b c : SymTerm) :
    readsMath (.app3 (.ffma m .f32) a b c) =
      ((isLg2F32 a && isLn2Const b) || (isLn2Const a && isLg2F32 b)) := by
  cases a with
  | const ca =>
    cases b with
    | app1 f _ =>
      cases f with
      | fun1 op _ ty => cases op <;> cases ty <;> simp [readsMath, isLg2F32, isLn2Const]
      | _ => simp [readsMath, isLg2F32, isLn2Const]
    | _ => simp [readsMath, isLg2F32, isLn2Const]
  | app1 f _ =>
    cases f with
    | fun1 op _ ty => cases op <;> cases ty <;> (cases b <;> simp [readsMath, isLg2F32, isLn2Const])
    | _ => cases b <;> simp [readsMath, isLg2F32, isLn2Const]
  | _ => cases b <;> simp [readsMath, isLg2F32, isLn2Const]

/-- Commuted variant of `rule_avgMma_rescaleMul` for `mul.ftz(sTerm, acc)` (Hopper post-rescale `acc_o`). -/
theorem rule_avgMma_rescaleMul_comm {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ηRes ηM : Dy} {κ lam V τ Lm : ℝ}
    (hnm : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc) = false)
    (hsWNone : weightSumVal sites unspecified envS envHw envW M0 sTerm = none)
    (hκ0 : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hV0 : 0 ≤ V) (hτ0 : 0 ≤ τ) (hLm0 : 0 ≤ Lm)
    (hRes : RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur sTerm)
    (hδsCap : (ηRes.toField : ℝ) + ηM.toField * ((2 * mBound : ℕ) : ℝ) ≤ 1)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 acc = some W ∧
        0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤ κ * S_m + lam * W + τ)
    (hAccSmall : ((1 + κ) * V + lam) * Lm + τ ≤ (2 : ℝ) ^ (30 : ℤ)) :
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc) = some vE →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc) = some W ∧
        0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤
          ((1 + κ) * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1) * S_m +
          (lam * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ))) * W +
          (τ * (1 + ηRes.toField + ηM.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) +
            (2 : ℝ) ^ (-90 : ℤ)) := by
  intro vE hvE
  obtain ⟨vs, va, hvs, hva, hf⟩ := shiftVal_app2_some hnm hvE
  obtain ⟨oE, oH, W, S_m, vaH, haHw, hofAE, hofAH, hW, hW0, hWLm, hS0, hoES, hSVW, haErr⟩ := hAcc va hva
  obtain ⟨sE, sH, vsH, hsHw, hofSE, hofSH, hs0, hs1, hNoDrop, hDM0, hDMLe, hsErr⟩ := hRes.errOpt hvs
  -- Reuse `rule_avgMma_rescaleMul` by reducing the arithmetic via `mul_comm`!
  have hnmSwap : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = false := by
    rw [readsMath_fbinMul_eq] at hnm ⊢; simpa [Bool.and_comm, Bool.or_comm] using hnm
  have hvSwap : shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = some vE := by
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vs va, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofSE, elem_of_ofVal (ty := .f32) rfl hofAE,
      Option.bind_some, Option.bind_some] at hf
    simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
    simp only [shiftVal, readExpShift_of_readsMath_false hnmSwap rfl, readExpShiftChildren,
      shiftEvalVal, Option.bind_eq_bind]
    change (shiftVal sites unspecified envS envHw M0 acc).bind (fun va' =>
      (shiftVal sites unspecified envS envHw M0 sTerm).bind (Fn2.evalVal envS M0 (.fbin .mul { ftz := ftz } .f32) va')) = _
    rw [hva, hvs, Option.bind_some, Option.bind_some,
      evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vs, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofSE,
      Option.bind_some, Option.bind_some]
    simp [FP.bin, FP.mul, mul_comm]
  obtain ⟨hnd, oE', oH', W', S_m', vH', hHwSwap, hofE', hofH', hWSwap, hRest⟩ :=
    rule_avgMma_rescaleMul hnmSwap hκ0 hlam0 hV0 hτ0 hLm0 hRes hδsCap hAcc hAccSmall vE hvSwap
  have hHwComm : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc).hwVal unspecified envHw M0 = some vH' := by
    simp only [SymTerm.hwVal, haHw, hsHw, Option.bind_eq_bind, Option.bind_some] at hHwSwap ⊢
    -- Both `hwEval` and `hwBeyond` evaluate `FP.mul (flush sH) (flush oH) = FP.mul (flush oH) (flush sH)`!
    have hMulC : ∀ a b : ExtReal ℝ, FP.mul a b = FP.mul b a := by
      intro a b; rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y) <;>
        first | rfl | simp [FP.mul, mul_comm]
    have hHwMulC : ∀ a b : HwFloat ℝ, HwFloat.bin .mul a b = HwFloat.bin .mul b a := by
      intro a b; cases a <;> cases b <;> simp [HwFloat.bin, FP.bin, hMulC]
    have hEq : Fn2.hwEval unspecified envHw M0 (.fbin .mul { ftz := ftz } .f32) vsH vaH =
        Fn2.hwEval unspecified envHw M0 (.fbin .mul { ftz := ftz } .f32) vaH vsH := by
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofSH,
        Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe,
        FP.bin, FP.mul, mul_comm]
    have hEqB : Fn2.hwBeyond unspecified (.fbin .mul { ftz := ftz } .f32) vsH vaH =
        Fn2.hwBeyond unspecified (.fbin .mul { ftz := ftz } .f32) vaH vsH := by
      simp only [Fn2.hwBeyond, FTy.packed, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
      cases hwScalar .f32 { ftz := ftz } vsH with
      | none => cases hwScalar .f32 { ftz := ftz } vaH <;> rfl
      | some u =>
        cases hwScalar .f32 { ftz := ftz } vaH with
        | none => rfl
        | some v =>
          cases u <;> cases v <;> simp [FP.bin, FBin.fixed, hMulC, hHwMulC]
    simp only [Fn2.hwEvalWithInf, hEq, hEqB]; exact hHwSwap
  have hWComm : weightSumVal sites unspecified envS envHw envW M0
      (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc) = some W' := by
    simp only [weightSumVal, hW, hvs, hofSE, ExtReal.toReal?_coe, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.some.injEq] at hWSwap
    subst hWSwap
    simp only [weightSumVal, hsWNone, hW, hvs, hofSE, ExtReal.toReal?_coe, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, mul_comm]
  exact ⟨hnd, oE', oH', W', S_m', vH', hHwComm, hofE', hofH', hWComm, hRest⟩

/-- Named dot-call term predicate (prevents dependent splitter mismatches across `rule_avgMma_mmaStep`/`mmaChain`). -/
def isDotCallTerm : SymTerm → Prop
  | .app2 (.readOf ..) _ _ => True
  | .app3 (.familyReadOf ..) _ _ i => i.noRounding = true
  | _ => False

/-- Accumulator weight sum helper treating `.const 0` as `some 0` without inline match-motive generalization. -/
noncomputable def accWeightSum (sites : List Nat) (unspecified : Unspecified ℝ)
    (envS envHw : Var → Option (Val ℝ)) (envW : Var → Option ℝ) (M0 : Mem ℝ) : SymTerm → Option ℝ
  | .const 0 => some 0
  | acc => weightSumVal sites unspecified envS envHw envW M0 acc

private theorem weightSumVal_mmaAcc_combine {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {acc d : SymTerm} {Wc Wd : ℝ}
    (hAcc : accWeightSum sites unspecified envS envHw envW M0 acc = some Wc)
    (hd : (match d with
      | .app2 (.readOf g s j) t k => do
        let .int tv ← shiftVal sites unspecified envS envHw M0 t | none
        let .int kv ← shiftVal sites unspecified envS envHw M0 k | none
        envW (.readAt g s j tv kv)
      | .app3 (.familyReadOf g s f) t k i => do
        let .int tv ← shiftVal sites unspecified envS envHw M0 t | none
        let .int kv ← shiftVal sites unspecified envS envHw M0 k | none
        let is ← i.indexInts envS
        envW (.familyAt g s f tv kv is)
      | _ => match dotPairs d with | some (_, ps) => dotLeftSum sites unspecified envS envHw M0 ps | none => none) = some Wd) :
    weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc acc d) = some (Wc + Wd) := by
  unfold weightSumVal
  simp only [Bind.bind, Option.bind_eq_bind, Option.bind_none, Option.bind_some]
  split
  on_goal 1 =>
    simp only [accWeightSum, Option.some.injEq] at hAcc
    rw [← hAcc]
  on_goal 2 =>
    rename_i hne
    have hAcc' : weightSumVal sites unspecified envS envHw envW M0 acc = some Wc := by
      unfold accWeightSum at hAcc
      split at hAcc
      · exact (hne rfl).elim
      · exact hAcc
    rw [hAcc', Option.bind_some]
  all_goals
    rcases d with _ | _ | ⟨fn1, a⟩ | ⟨fn2, a, b⟩ | ⟨fn3, a, b, c⟩ | _
    · cases hdp : dotPairs _ <;> simp_all
    · cases hdp : dotPairs _ <;> simp_all
    · cases hdp : dotPairs _ <;> simp_all
    · cases fn2 with
      | readOf g s j =>
        dsimp only at hd ⊢
        simp only [Bind.bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
        obtain ⟨vt, hvt, hd⟩ := hd; rw [hvt, Option.bind_some]
        cases vt with
        | int tv =>
          dsimp only
          simp only [Option.bind_eq_some_iff] at hd
          obtain ⟨vk, hvk, hd⟩ := hd; rw [hvk, Option.bind_some]
          cases vk with
          | int kv => dsimp only at hd ⊢; rw [hd, Option.bind_some]; rfl
          | _ => cases hd
        | _ => cases hd
      | _ => cases hdp : dotPairs _ <;> simp_all
    · cases fn3 with
      | familyReadOf g s f' =>
        dsimp only at hd ⊢
        simp only [Bind.bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
        obtain ⟨vt, hvt, hd⟩ := hd; rw [hvt, Option.bind_some]
        cases vt with
        | int tv =>
          dsimp only
          simp only [Option.bind_eq_some_iff] at hd
          obtain ⟨vk, hvk, hd⟩ := hd; rw [hvk, Option.bind_some]
          cases vk with
          | int kv =>
            dsimp only
            simp only [Option.bind_eq_some_iff] at hd
            obtain ⟨is, his, hd⟩ := hd; rw [his, Option.bind_some]
            rw [hd, Option.bind_some]; rfl
          | _ => cases hd
        | _ => cases hd
      | _ => cases hdp : dotPairs _ <;> simp_all
    · cases hdp : dotPairs _ <;> simp_all

private theorem weightSumVal_to_match {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {acc : SymTerm} {W : ℝ}
    (hW : weightSumVal sites unspecified envS envHw envW M0 acc = some W) :
    accWeightSum sites unspecified envS envHw envW M0 acc = some W := by
  cases acc with
  | const z =>
    cases z with
    | ofNat m => cases m with | zero => exact hW | succ _ => exact hW
    | negSucc _ => exact hW
  | _ => exact hW

/-- Core single TensorCore `mmaAcc(acc, d)` step supporting both non-zero `acc` (with `weightSumVal`)
and zero `acc = .const 0` (whose weight sum is `0`). -/
theorem rule_avgMma_mmaStep_gen {sites : List Nat}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {ty : FTy} {n : Nat} {acc d : SymTerm} {eP eV : DyEst} {κ lam V τ Lm : ℝ}
    (hκ0 : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hV0 : 0 ≤ V) (hτ0 : 0 ≤ τ) (hLm0 : 0 ≤ Lm)
    (heP0 : (0 : ℝ) ≤ eP.lo.toField) (heVLe : eV.size.toField ≤ V)
    (hκP : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        accWeightSum sites unspecified envS envHw envW M0 acc = some W ∧
        0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤ κ * S_m + lam * W + τ)
    (hd : UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d)
    (hdW : isDotCallTerm d)
    (hMaxFin :
      let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
      let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
      let hwSzP : ℝ := eP.size.toField + errP
      let hwSzV : ℝ := eV.size.toField + errV
      let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
        ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
      let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
      let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
      let su : ℝ := step + u
      let lam1 : ℝ := lam + eV.abs.toField * (1 + eP.rel.toField)
      let τBase : ℝ := τ + (n : ℝ) * (eP.abs.toField * hwSzV)
      ((1 + (κ + su * (1 + κ))) * V + lam1 * (1 + su)) * (Lm + (n : ℝ) * eP.hi.toField) +
        (τBase * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ)) ≤ FloatFormat.fp32.maxFinite) :
    let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
    let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
    let hwSzP : ℝ := eP.size.toField + errP
    let hwSzV : ℝ := eV.size.toField + errV
    let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
      ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
    let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
    let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
    let su : ℝ := step + u
    let lam1 : ℝ := lam + eV.abs.toField * (1 + eP.rel.toField)
    let τBase : ℝ := τ + (n : ℝ) * (eP.abs.toField * hwSzV)
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc acc d) = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 .mmaAcc acc d).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc acc d) = some W ∧
        0 ≤ W ∧ W ≤ Lm + (n : ℝ) * eP.hi.toField ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤
          ((1 + κ) * (1 + su) - 1) * S_m +
          (lam1 * (1 + su)) * W +
          (τBase * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ)) := by
  intro errP errV hwSzP hwSzV pad u step su lam1 τBase vE hvE
  obtain ⟨vc, vd, hvc, hvd, hf⟩ := shiftVal_app2_some rfl hvE
  obtain ⟨cEx, cHw, Wc, Sc, vcHw, hcHw, hcOfE, hcOfH, hAccMatch, hWc0, hWcLm, hSc0, hcExSc, hScVWc, hcErr⟩ := hAcc vc hvc
  obtain ⟨psEx, psHw, hLE, hLH, hdHw, hdOfE, hItem, hWCall⟩ := hd.2.2.2.2.2 vd hvd
  rw [evalVal_mmaAcc_eq_fadd, evalVal_fbin_exact envS M0 .add {} rfl .f32 vc vd,
    exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hcOfE, elem_of_ofVal (ty := .f32) rfl hdOfE,
    Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  set κP : ℝ := eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField
  set lamP : ℝ := eV.abs.toField * (1 + eP.rel.toField)
  obtain ⟨hHwAB, hWd0, hWdLe, hSd0, hdExSd, hSdVWd, hdDiff, hdAbsSum⟩ :=
    weighted_list_bounds heP0 hd.2.1 hd.2.2.1 hd.2.2.2.1 rfl rfl rfl rfl n psEx psHw hLE hLH hItem
  set Wd : ℝ := (psEx.map (·.1)).sum
  set Sd : ℝ := (psEx.map fun p => p.1 * |p.2|).sum
  set dEx : ℝ := (psEx.map fun p => p.1 * p.2).sum
  set dHw : ℝ := (psHw.map fun p => p.1 * p.2).sum
  set fdaVal : ℝ := fusedDotAdd 25 ty cHw psHw
  have hFda0 := abs_fusedDotAdd_sub_le 25 ty cHw psHw hwSzP hwSzV pad
    (fun p hp => (hHwAB p hp).1) (fun p hp => (hHwAB p hp).2) (le_max_left _ _) (le_max_right _ _)
  rw [hLH] at hFda0
  have hFp32P : (FloatFormat.fp32.p : ℤ) = 24 := by decide
  have hFp32Emin : FloatFormat.fp32.emin = -126 := by decide
  rw [hFp32P, hFp32Emin] at hFda0
  have hFda : |fdaVal - (cHw + dHw)| ≤ su * (|cHw| + (psHw.map fun p => |p.1 * p.2|).sum) + step * pad + (2 : ℝ) ^ (-149 : ℤ) := by
    have hsub1 : (1 : ℤ) - 24 = -23 := by omega
    have hsub2 : (-126 : ℤ) - 24 + 1 = -149 := by omega
    have hsub3 : -((25 : ℕ) : ℤ) = (-25 : ℤ) := rfl
    simpa only [fdaVal, dHw, su, step, u, hsub1, hsub2, hsub3, add_mul] using hFda0
  have hS'VW' : Sc + Sd ≤ V * (Wc + Wd) := by
    have h1 : Sd ≤ V * Wd := hSdVWd.trans (mul_le_mul_of_nonneg_right heVLe hWd0)
    linarith
  have hlamP0 : 0 ≤ lamP := mul_nonneg hd.2.2.2.2.1 (by linarith [hd.2.1])
  have hlam1_0 : 0 ≤ lam1 := add_nonneg hlam0 hlamP0
  have hSu0 : 0 ≤ su := by dsimp only [su, step, u]; positivity
  obtain ⟨hFdaTri, hFdaMax⟩ := avgMma_algebra_core (κ := κ) (κP := κP) (κ1 := κ)
    (lam := lam) (lamP := lamP) (lam1 := lam1) (V1 := V) (τ := τ) (τBase := τBase)
    (Lm1 := Lm + (n : ℝ) * eP.hi.toField) (su := su) (step := step) (pad := pad)
    le_rfl hκP (by dsimp only [lam1, lamP]; linarith) (by dsimp only [lam1, lamP]; linarith)
    hκ0 hlam1_0 hV0 hSu0 hWc0 hWd0 hSc0 hSd0 (by linarith) hS'VW' hcExSc hdExSd hcErr
    (by rw [show τBase - τ = (n : ℝ) * (eP.abs.toField * hwSzV) by dsimp only [τBase]; ring]; exact hdDiff)
    (by rw [show τBase - τ = (n : ℝ) * (eP.abs.toField * hwSzV) by dsimp only [τBase]; ring]; exact hdAbsSum)
    hFda hMaxFin
  obtain ⟨rHw, hrHw⟩ := fit_some_of_abs_le .f32 false hFdaMax
  have hFitErr := fit_exact_le .f32 false hFdaMax hrHw
  have hSubEq : ((Dy.flushEta .fp32 false).toField : ℝ) = (2 : ℝ) ^ (-149 : ℤ) := by
    rw [Dy.flushEta_toField]; simp [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hSubEq] at hFitErr
  have hHwAcc : (SymTerm.app2 .mmaAcc acc d).hwVal unspecified envHw M0 = some (.num .fp32 rHw) := by
    have hrHw' : FP.fit .f32 {} ((fusedDotAdd 25 ty cHw psHw : ℝ) : ExtReal ℝ) = some (rHw : ExtReal ℝ) := hrHw
    simp only [SymTerm.hwVal, hcHw, hcOfH, ExtReal.toReal?_coe, hdHw, htc.ofHalf ty cHw psHw hd.1,
      Option.bind_eq_bind, Option.bind_some, hrHw', Option.map_some]
  have hWAcc : weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc acc d) = some (Wc + Wd) := by
    cases d with
    | app2 f a1 a2 =>
      cases f with
      | readOf g s p =>
        obtain ⟨vt, vk, hvt, hvk, hfn⟩ := shiftVal_app2_some rfl hvd
        cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hfn; done)
        rename_i tv kv
        have hwD : envW (.readAt g s p tv kv) = some Wd := by
          have h1 := hWCall tv kv hvt hvk; simpa [Wd] using h1
        exact weightSumVal_mmaAcc_combine hAccMatch (by simp [hvt, hvk, hwD])
      | _ => cases hdW
    | app3 f a1 a2 a3 =>
      cases f with
      | familyReadOf g s p =>
        have hnr : a3.noRounding = true := hdW
        simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 (.familyReadOf g s p) a1 a2 a3) rfl rfl,
          readExpShiftChildren, shiftEvalVal, readExpShift_eq_self_of_noRounding hnr, Option.bind_eq_bind] at hvd
        cases hvt : shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a1) with
        | none => simp [hvt] at hvd
        | some vt =>
          cases hvk : shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a2) with
          | none => simp [hvt, hvk] at hvd
          | some vk =>
            cases his : a3.indexInts envS with
            | none => simp [hvt, hvk, his] at hvd
            | some isv =>
              simp only [hvt, hvk, his, Option.bind_some] at hvd
              cases vt <;> cases vk <;> try (simp at hvd)
              rename_i tv kv
              have hvt' : shiftVal sites unspecified envS envHw M0 a1 = some (.int tv) := hvt
              have hvk' : shiftVal sites unspecified envS envHw M0 a2 = some (.int kv) := hvk
              have hwD : envW (.familyAt g s p tv kv isv) = some Wd := by
                have h1 := hWCall tv kv isv hvt' hvk' his; simpa [Wd] using h1
              exact weightSumVal_mmaAcc_combine hAccMatch (by simp [hvt', hvk', his, hwD])
      | _ => cases hdW
    | _ => cases hdW
  refine ⟨cEx + dEx, rHw, Wc + Wd, Sc + Sd, .num .fp32 rHw, hHwAcc,
    by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal], hWAcc,
    add_nonneg hWc0 hWd0, by linarith, add_nonneg hSc0 hSd0,
    by have := abs_add_le cEx dEx; linarith, hS'VW', ?_⟩
  have htri := abs_sub_le rHw fdaVal (cEx + dEx)
  have hEqK : κ + su * (1 + κ) = (1 + κ) * (1 + su) - 1 := by ring
  rw [hEqK] at hFdaTri
  linarith

/-- One real-parameterized TensorCore `mmaAcc(acc, d)` step inside an `acc_o` fold update chain:
preserves the symbolic `(κ, lam, V, τ, Lm)` weighted-average invariant with factor `1 + su`. -/
theorem rule_avgMma_mmaStep {sites : List Nat}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {ty : FTy} {n : Nat} {acc d : SymTerm} {eP eV : DyEst} {κ lam V τ Lm : ℝ}
    (hκ0 : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hV0 : 0 ≤ V) (hτ0 : 0 ≤ τ) (hLm0 : 0 ≤ Lm)
    (heP0 : (0 : ℝ) ≤ eP.lo.toField) (heVLe : eV.size.toField ≤ V)
    (hκP : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 acc = some W ∧
        0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤ κ * S_m + lam * W + τ)
    (hd : UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d)
    (hdW : isDotCallTerm d)
    (hMaxFin :
      let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
      let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
      let hwSzP : ℝ := eP.size.toField + errP
      let hwSzV : ℝ := eV.size.toField + errV
      let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
        ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
      let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
      let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
      let su : ℝ := step + u
      let lam1 : ℝ := lam + eV.abs.toField * (1 + eP.rel.toField)
      let τBase : ℝ := τ + (n : ℝ) * (eP.abs.toField * hwSzV)
      ((1 + (κ + su * (1 + κ))) * V + lam1 * (1 + su)) * (Lm + (n : ℝ) * eP.hi.toField) +
        (τBase * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ)) ≤ FloatFormat.fp32.maxFinite) :
    let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
    let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
    let hwSzP : ℝ := eP.size.toField + errP
    let hwSzV : ℝ := eV.size.toField + errV
    let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
      ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
    let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
    let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
    let su : ℝ := step + u
    let lam1 : ℝ := lam + eV.abs.toField * (1 + eP.rel.toField)
    let τBase : ℝ := τ + (n : ℝ) * (eP.abs.toField * hwSzV)
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc acc d) = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 .mmaAcc acc d).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc acc d) = some W ∧
        0 ≤ W ∧ W ≤ Lm + (n : ℝ) * eP.hi.toField ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤
          ((1 + κ) * (1 + su) - 1) * S_m +
          (lam1 * (1 + su)) * W +
          (τBase * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ)) :=
  rule_avgMma_mmaStep_gen htc hκ0 hlam0 hV0 hτ0 hLm0 heP0 heVLe hκP
    (fun vE hvE => by
      obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hRest⟩ := hAcc vE hvE
      exact ⟨oE, oH, W, S_m, vH, hHw, hE, hH, weightSumVal_to_match hW, hRest⟩)
    hd hdW hMaxFin

/-- Single zero-initialized TensorCore `mmaAcc(0, d)` step inside a real-parameterized chain. -/
theorem rule_avgMma_mmaZeroStep {sites : List Nat}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {ty : FTy} {n : Nat} {d : SymTerm} {eP eV : DyEst} {κ lam V τ Lm : ℝ}
    (hκ0 : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hV0 : 0 ≤ V) (hτ0 : 0 ≤ τ) (hLm0 : 0 ≤ Lm)
    (heP0 : (0 : ℝ) ≤ eP.lo.toField) (heVLe : eV.size.toField ≤ V)
    (hκP : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ)
    (hd : UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d)
    (hdW : isDotCallTerm d)
    (hMaxFin :
      let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
      let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
      let hwSzP : ℝ := eP.size.toField + errP
      let hwSzV : ℝ := eV.size.toField + errV
      let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
        ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
      let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
      let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
      let su : ℝ := step + u
      let lam1 : ℝ := lam + eV.abs.toField * (1 + eP.rel.toField)
      let τBase : ℝ := τ + (n : ℝ) * (eP.abs.toField * hwSzV)
      ((1 + (κ + su * (1 + κ))) * V + lam1 * (1 + su)) * (Lm + (n : ℝ) * eP.hi.toField) +
        (τBase * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ)) ≤ FloatFormat.fp32.maxFinite) :
    let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
    let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
    let hwSzP : ℝ := eP.size.toField + errP
    let hwSzV : ℝ := eV.size.toField + errV
    let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
      ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
    let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
    let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
    let su : ℝ := step + u
    let lam1 : ℝ := lam + eV.abs.toField * (1 + eP.rel.toField)
    let τBase : ℝ := τ + (n : ℝ) * (eP.abs.toField * hwSzV)
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc (.const 0) d) = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 .mmaAcc (.const 0) d).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc (.const 0) d) = some W ∧
        0 ≤ W ∧ W ≤ Lm + (n : ℝ) * eP.hi.toField ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤
          ((1 + κ) * (1 + su) - 1) * S_m +
          (lam1 * (1 + su)) * W +
          (τBase * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ)) :=
  rule_avgMma_mmaStep_gen htc hκ0 hlam0 hV0 hτ0 hLm0 heP0 heVLe hκP
    (fun vE hvE => by
      simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE; subst hvE
      have h0 : FP.ofVal (𝕜 := ℝ) .fp32 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
        have h := decodeDy_sound (𝕜 := ℝ) (F := .fp32) (z := 0) (d := ⟨0, -149⟩) (by decide)
        simpa [Dy.toField] using h
      exact ⟨0, 0, 0, 0, .int 0, rfl, h0, h0, rfl, le_rfl, hLm0, le_rfl, by simp, by simp, by simpa using hτ0⟩)
    hd hdW hMaxFin

end PotentialFolds

/-! ## 8. Epilogue Rules: `ZeroOrAtLeast`, `softmax_lse`, `O` Normalization & Float-Range Cut -/

/-- Supported zero-test shapes against a `zeroOrAtLeast`-tagged `L = assumed s x`:
- `eqZero`: `fsetp .eq uo .f32 false L 0`
- `neZero`: `fsetp .ne uo .f32 false L 0`
- `eqZeroOrSelf`: `pbin .or (fsetp .eq uo1 .f32 false L 0) (fsetp (if isNan then .nan else .ne) uo2 .f32 false L L)` (`softmax.h:179`) -/
inductive ZeroTestKind where
  | eqZero (uo : Bool)
  | neZero (uo : Bool)
  | eqZeroOrSelf (isNan uo1 uo2 : Bool)
  deriving DecidableEq, Repr

def ZeroTestKind.term (L : SymTerm) : ZeroTestKind → SymTerm
  | .eqZero uo => .app2 (.fsetp .eq uo .f32 false) L (.const 0)
  | .neZero uo => .app2 (.fsetp .ne uo .f32 false) L (.const 0)
  | .eqZeroOrSelf isNan uo1 uo2 =>
    .app2 (.pbin .or) (.app2 (.fsetp .eq uo1 .f32 false) L (.const 0))
      (.app2 (.fsetp (if isNan then .nan else .ne) uo2 .f32 false) L L)

def ZeroTestKind.isTrueWhenZero : ZeroTestKind → Bool
  | .eqZero _ => true
  | .neZero _ => false
  | .eqZeroOrSelf _ _ _ => true

/-- Supported inverse shapes for `rule_shift_avgNormalize` (`softmax.h:179`, FA-3 `softmax.h:144`, CuTe Hopper):
- `rcp`: `rcp.approx{.ftz}.f32(L)`
- `selp zk`: selects `1.0` when `L == 0` (according to `zk.isTrueWhenZero`), else `rcp.approx{.ftz}.f32(L)`
- `selpZero zk`: selects `0.0` when `L == 0` (according to `zk.isTrueWhenZero`), else `rcp.approx{.ftz}.f32(L)`
- `rcpSelp zk`: `rcp.approx{.ftz}.f32(selp (zk L) 1.0 L)` (or `selp (zk L) L 1.0` when `!isTrueWhenZero`). -/
inductive InvKind where
  | rcp
  | selp (zk : ZeroTestKind)
  | selpZero (zk : ZeroTestKind)
  | rcpSelp (zk : ZeroTestKind)
  deriving DecidableEq, Repr

def InvKind.term (ftz : Bool) (L : SymTerm) : InvKind → SymTerm
  | .rcp => .app1 (.fun1 .rcp { ftz := ftz, approx := true } .f32) L
  | .selp zk =>
    let rcpT := SymTerm.app1 (.fun1 .rcp { ftz := ftz, approx := true } .f32) L
    if zk.isTrueWhenZero then .app3 .selp (zk.term L) (.const 1065353216) rcpT
    else .app3 .selp (zk.term L) rcpT (.const 1065353216)
  | .selpZero zk =>
    let rcpT := SymTerm.app1 (.fun1 .rcp { ftz := ftz, approx := true } .f32) L
    if zk.isTrueWhenZero then .app3 .selp (zk.term L) (.const 0) rcpT
    else .app3 .selp (zk.term L) rcpT (.const 0)
  | .rcpSelp zk =>
    let arg := if zk.isTrueWhenZero then .app3 .selp (zk.term L) (.const 1065353216) L
               else .app3 .selp (zk.term L) L (.const 1065353216)
    .app1 (.fun1 .rcp { ftz := ftz, approx := true } .f32) arg

/-- Decidable check for `rule_shift_zeroLogFma`: verifies `logFma_hw_approx` preconditions & output `InfDyEst`. -/
def checkZeroLogFma (cL : ℚ) (eX : DyEst) (ieD out : InfDyEst) (Smax logSmax : Dy) : Bool :=
  let εS := eX.rel.add ((Dy.ofInt 2).mul eX.abs)
  let logErr := ((((Dy.ofInt 3).mul (Dy.pow2 (-1))).mul εS).add
    (((Dy.pow2 (-22)).mul logSmax).add (((Dy.pow2 (-27)).mul logSmax).add (Dy.pow2 (-124)))))
  let finOk := match ieD.fin, out.fin with
    | none, _ => true
    | some eD, some eOut =>
      let errD := (eD.rel.mul eD.size).add eD.abs
      let mLse := logSmax.add (eD.size.add errD)
      let relReq := Dy.pow2 (-24)
      let absReq := ((((Dy.one.add (Dy.pow2 (-24))).mul logErr).add (Dy.pow2 (-125))).add
        ((Dy.one.add (Dy.pow2 (-24))).mul errD))
      let loReq := eD.lo.sub (Dy.ofInt 1)
      let hiReq := eD.hi.add logSmax
      eD.valid && eOut.valid &&
      mLse.le (Dy.pow2 17) && (eD.size.add errD).le (Dy.pow2 17) &&
      relReq.le eOut.rel && absReq.le eOut.abs &&
      eOut.lo.le loReq && hiReq.le eOut.hi
    | some _, none => false
  decide ((cL.den : ℤ) ≤ 2 * cL.num) &&
  !ieD.posInf && !out.posInf && out.negInf && out.nonnegB &&
  eX.valid && (Dy.ofInt 2).le Smax && eX.hi.le Smax &&
  Dy.one.le logSmax && logSmax.le (Dy.pow2 10) &&
  εS.le (Dy.pow2 (-2)) && finOk

/-- Decidable check for `rule_shift_avgNormalize` (`ErrorBound/NegInf.lean:1497-1503` exact formula!). -/
def checkAvgNormalize (cL : ℚ) (κ lam V τ : Dy) (eL : DyEst)
    (outDy : DyEst) (outMag : MagDyEst) : Bool :=
  let d := Dy.one.sub (eL.rel.add ((Dy.ofInt 2).mul eL.abs))
  let ε : Dy := (Dy.ofInt 6).mul (Dy.pow2 (-24))
  let numMag := κ.add (eL.rel.add ((Dy.ofInt 2).mul eL.abs))
  let numAbs := lam.add ((Dy.ofInt 2).mul τ)
  let magBound := (numMag.mul (Dy.one.add ε)).add (d.mul ε)
  let absBound := (numAbs.mul (Dy.one.add ε)).add (d.mul (Dy.pow2 (-123)))
  let dyAbsReq := (V.mul outMag.mag).add outMag.abs
  let errL := (eL.rel.mul eL.size).add eL.abs
  decide ((cL.den : ℤ) ≤ 2 * cL.num) &&
  κ.nonneg && lam.nonneg && V.nonneg && τ.nonneg &&
  eL.valid && Dy.zero.lt d &&
  (eL.size.add errL).le (Dy.pow2 30) &&
  V.le (Dy.pow2 20) && (V.add dyAbsReq).le (Dy.pow2 22) &&
  outMag.mag.nonneg && outMag.abs.nonneg && V.le outMag.magHi &&
  magBound.le (outMag.mag.mul d) &&
  absBound.le (outMag.abs.mul d) &&
  outDy.valid && outDy.lo.le V.neg && V.le outDy.hi &&
  dyAbsReq.le outDy.abs

private theorem half_le_rat_of_int {q : ℚ} (h : (q.den : ℤ) ≤ 2 * q.num) : (1 / 2 : ℝ) ≤ (q : ℝ) := by
  rw [Rat.cast_def]
  have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  rw [div_le_div_iff₀ (by norm_num) hden]
  have hR : ((q.den : ℤ) : ℝ) ≤ ((2 * q.num : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at hR; linarith

section EpilogueRules

private theorem zeroTest_eval_agree {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {L : SymTerm} {zk : ZeroTestKind} {vLE vLH : Val ℝ} {xE xH c : ℝ}
    (hcPos : 0 < c)
    (hLE : shiftVal sites unspecified envS envHw M0 L = some vLE)
    (hLH : L.hwVal unspecified envHw M0 = some vLH)
    (hofE : FP.ofVal .fp32 vLE = some (xE : ExtReal ℝ))
    (hofH : FP.ofVal .fp32 vLH = some (xH : ExtReal ℝ))
    (hZ : (xE = 0 ∧ xH = 0) ∨ (c ≤ xE ∧ c ≤ xH)) :
    let b : Bool := if xE = 0 then zk.isTrueWhenZero else !zk.isTrueWhenZero
    shiftVal sites unspecified envS envHw M0 (zk.term L) = some (.int (if b then 1 else 0)) ∧
    (zk.term L).hwVal unspecified envHw M0 = some (.int (if b then 1 else 0)) := by
  have hNeOfPos : ∀ {x : ℝ}, c ≤ x → (x : ExtReal ℝ) ≠ ((0 : ℝ) : ExtReal ℝ) := by
    intro x hx h
    have : x = 0 := WithTop.coe_inj.mp (WithBot.coe_inj.mp h)
    linarith
  have hCmpEq : ∀ (x : ℝ), Cmp.eval .eq (x : ExtReal ℝ) ((0 : ℝ) : ExtReal ℝ) = decide (x = 0) := by
    intro x; simp [Cmp.eval]
  have hCmpNe : ∀ (x : ℝ), Cmp.eval .ne (x : ExtReal ℝ) ((0 : ℝ) : ExtReal ℝ) = decide (x ≠ 0) := by
    intro x; simp [Cmp.eval]
  have hCmpSelf : ∀ (isNan : Bool) (x : ℝ), Cmp.eval (if isNan then .nan else .ne) (x : ExtReal ℝ) (x : ExtReal ℝ) = false := by
    intro isNan x; cases isNan <;> simp [Cmp.eval]
  cases zk with
  | eqZero uo =>
    have hSh : shiftVal sites unspecified envS envHw M0 (.app2 (.fsetp .eq uo .f32 false) L (.const 0)) =
        some (.int (if Cmp.eval .eq (xE : ExtReal ℝ) ((0 : ℝ) : ExtReal ℝ) then 1 else 0)) := by
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app2 (.fsetp .eq uo .f32 false) L (.const 0)) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 L).bind (fun v =>
        (some (.int 0 : Val ℝ)).bind (Fn2.evalVal envS M0 (.fsetp .eq uo .f32 false) v)) = _
      rw [hLE, Option.bind_some, Option.bind_some]
      exact evalVal_fsetp_f32 envS M0 .eq uo hofE ofVal_fp32_zero
    have hHw : (SymTerm.app2 (.fsetp .eq uo .f32 false) L (.const 0)).hwVal unspecified envHw M0 =
        some (.int (if Cmp.eval .eq (xH : ExtReal ℝ) ((0 : ℝ) : ExtReal ℝ) then 1 else 0)) := by
      simp only [SymTerm.hwVal, hLH, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some; simp only [Fn2.hwEval]
      exact evalVal_fsetp_f32 envHw M0 .eq uo hofH ofVal_fp32_zero
    rw [hCmpEq] at hSh hHw
    rcases hZ with ⟨rfl, rfl⟩ | ⟨hE, hH⟩
    · simp only [ZeroTestKind.term, ZeroTestKind.isTrueWhenZero, ↓reduceIte, decide_true] at hSh hHw ⊢
      exact ⟨hSh, hHw⟩
    · have hEne : xE ≠ 0 := by linarith
      have hHne : xH ≠ 0 := by linarith
      simp only [ZeroTestKind.term, ZeroTestKind.isTrueWhenZero, hEne, hHne, decide_false,
        Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hSh hHw ⊢
      exact ⟨hSh, hHw⟩
  | neZero uo =>
    have hSh : shiftVal sites unspecified envS envHw M0 (.app2 (.fsetp .ne uo .f32 false) L (.const 0)) =
        some (.int (if Cmp.eval .ne (xE : ExtReal ℝ) ((0 : ℝ) : ExtReal ℝ) then 1 else 0)) := by
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app2 (.fsetp .ne uo .f32 false) L (.const 0)) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 L).bind (fun v =>
        (some (.int 0 : Val ℝ)).bind (Fn2.evalVal envS M0 (.fsetp .ne uo .f32 false) v)) = _
      rw [hLE, Option.bind_some, Option.bind_some]
      exact evalVal_fsetp_f32 envS M0 .ne uo hofE ofVal_fp32_zero
    have hHw : (SymTerm.app2 (.fsetp .ne uo .f32 false) L (.const 0)).hwVal unspecified envHw M0 =
        some (.int (if Cmp.eval .ne (xH : ExtReal ℝ) ((0 : ℝ) : ExtReal ℝ) then 1 else 0)) := by
      simp only [SymTerm.hwVal, hLH, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some; simp only [Fn2.hwEval]
      exact evalVal_fsetp_f32 envHw M0 .ne uo hofH ofVal_fp32_zero
    rw [hCmpNe] at hSh hHw
    rcases hZ with ⟨rfl, rfl⟩ | ⟨hE, hH⟩
    · simp only [ZeroTestKind.term, ZeroTestKind.isTrueWhenZero, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte] at hSh hHw ⊢
      exact ⟨hSh, hHw⟩
    · have hEne : xE ≠ 0 := by linarith
      have hHne : xH ≠ 0 := by linarith
      simp [ZeroTestKind.term, ZeroTestKind.isTrueWhenZero, hEne, hHne] at hSh hHw ⊢
      exact ⟨hSh, hHw⟩
  | eqZeroOrSelf isNan uo1 uo2 =>
    have hSh1 : shiftVal sites unspecified envS envHw M0 (.app2 (.fsetp .eq uo1 .f32 false) L (.const 0)) =
        some (.int (if xE = 0 then 1 else 0)) := by
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app2 (.fsetp .eq uo1 .f32 false) L (.const 0)) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 L).bind (fun v =>
        (some (.int 0 : Val ℝ)).bind (Fn2.evalVal envS M0 (.fsetp .eq uo1 .f32 false) v)) = _
      rw [hLE, Option.bind_some, Option.bind_some, evalVal_fsetp_f32 envS M0 .eq uo1 hofE ofVal_fp32_zero, hCmpEq]
      simp
    have hSh2 : shiftVal sites unspecified envS envHw M0 (.app2 (.fsetp (if isNan then .nan else .ne) uo2 .f32 false) L L) = some (.int 0) := by
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app2 (.fsetp (if isNan then .nan else .ne) uo2 .f32 false) L L) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 L).bind (fun v =>
        (shiftVal sites unspecified envS envHw M0 L).bind (Fn2.evalVal envS M0 (.fsetp (if isNan then .nan else .ne) uo2 .f32 false) v)) = _
      rw [hLE, Option.bind_some, Option.bind_some, evalVal_fsetp_f32 envS M0 (if isNan then .nan else .ne) uo2 hofE hofE, hCmpSelf]; rfl
    have hHw1 : (SymTerm.app2 (.fsetp .eq uo1 .f32 false) L (.const 0)).hwVal unspecified envHw M0 =
        some (.int (if xH = 0 then 1 else 0)) := by
      simp only [SymTerm.hwVal, hLH, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some; simp only [Fn2.hwEval]
      rw [evalVal_fsetp_f32 envHw M0 .eq uo1 hofH ofVal_fp32_zero, hCmpEq]; simp
    have hHw2 : (SymTerm.app2 (.fsetp (if isNan then .nan else .ne) uo2 .f32 false) L L).hwVal unspecified envHw M0 = some (.int 0) := by
      simp only [SymTerm.hwVal, hLH, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some; simp only [Fn2.hwEval]
      rw [evalVal_fsetp_f32 envHw M0 (if isNan then .nan else .ne) uo2 hofH hofH, hCmpSelf]; rfl
    have hOr1 : ∀ (env : Var → Option (Val ℝ)),
        Fn2.evalVal env M0 (.pbin .or) (.int 1) (.int 0) = some (.int 1) := fun _ => rfl
    have hOr0 : ∀ (env : Var → Option (Val ℝ)),
        Fn2.evalVal env M0 (.pbin .or) (.int 0) (.int 0) = some (.int 0) := fun _ => rfl
    have hSh : shiftVal sites unspecified envS envHw M0 (ZeroTestKind.term L (.eqZeroOrSelf isNan uo1 uo2)) =
        some (.int (if xE = 0 then 1 else 0)) := by
      simp only [ZeroTestKind.term, shiftVal,
        readExpShift_of_readsMath_false (t := .app2 (.pbin .or) _ _) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 _).bind (fun u =>
        (shiftVal sites unspecified envS envHw M0 _).bind (Fn2.evalVal envS M0 (.pbin .or) u)) = _
      rw [hSh1, hSh2, Option.bind_some, Option.bind_some]
      by_cases hx : xE = 0
      · simp only [hx, ↓reduceIte]; exact hOr1 envS
      · simp only [hx, ↓reduceIte]; exact hOr0 envS
    have hHw : (ZeroTestKind.term L (.eqZeroOrSelf isNan uo1 uo2)).hwVal unspecified envHw M0 =
        some (.int (if xH = 0 then 1 else 0)) := by
      conv_lhs => unfold ZeroTestKind.term SymTerm.hwVal
      rw [hHw1, hHw2]
      simp only [Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some; simp only [Fn2.hwEval]
      by_cases hx : xH = 0
      · simp only [hx, ↓reduceIte]; exact hOr1 envHw
      · simp only [hx, ↓reduceIte]; exact hOr0 envHw
    rcases hZ with ⟨rfl, rfl⟩ | ⟨hE, hH⟩
    · simp only [ZeroTestKind.isTrueWhenZero, ↓reduceIte] at hSh hHw ⊢
      exact ⟨hSh, hHw⟩
    · have hEne : xE ≠ 0 := by linarith
      have hHne : xH ≠ 0 := by linarith
      simp only [ZeroTestKind.isTrueWhenZero, hEne, hHne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSh hHw ⊢
      exact ⟨hSh, hHw⟩

/-- Rule: `selp (zk.term (assumed s x)) a b` when `(s, c, x) ∈ S.zeroOrAtLeastSites` (`0 < c`):
both exact and hardware readings agree on the branch, so `ShiftInfHolds` takes their hull! -/
theorem rule_shift_selpZeroOrAtLeast {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hZ : S.ZeroOrAtLeastShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {s : Nat} {c : ℚ} {x a b : SymTerm} {zk : ZeroTestKind}
    (hmem : (s, c, x) ∈ S.zeroOrAtLeastSites) (hcPos : (0 : ℚ) < c)
    {eL : DyEst} {ia ib out : InfDyEst} {F : FloatFormat}
    (hchk : checkInfSelpHull ia ib out = true)
    (hL : ShiftDyHolds S.shiftSites eL unspecified envS envHw M0 .fp32 (.app1 (.assumed s) x))
    (ha : ShiftInfHolds S.shiftSites ia unspecified envS envHw M0 F a)
    (hb : ShiftInfHolds S.shiftSites ib unspecified envS envHw M0 F b) :
    ShiftInfHolds S.shiftSites out unspecified envS envHw M0 F
      (.app3 .selp (zk.term (.app1 (.assumed s) x)) a b) := by
  simp only [checkInfSelpHull, Bool.and_eq_true] at hchk
  have ha' := rule_shift_infWeaken hchk.1 ha
  have hb' := rule_shift_infWeaken hchk.2 hb
  refine ⟨ha'.1, fun vE hvE => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvE
  have hLSome : ∃ vLE, shiftVal S.shiftSites unspecified envS envHw M0 (.app1 (.assumed s) x) = some vLE := by
    cases zk with
    | eqZero uo | neZero uo =>
      obtain ⟨vLE, _, h, _, _⟩ := shiftVal_app2_some rfl hcv; exact ⟨vLE, h⟩
    | eqZeroOrSelf _ _ _ =>
      obtain ⟨v1, _, h1, _, _⟩ := shiftVal_app2_some rfl hcv
      obtain ⟨vLE, _, h, _, _⟩ := shiftVal_app2_some rfl h1; exact ⟨vLE, h⟩
  obtain ⟨vLE, hvLE⟩ := hLSome
  obtain ⟨xE, xH, vLH, hvLH, hofE, hofH, _, _, _⟩ := hL.2.2 vLE hvLE
  have hZpt := hZ s c x hmem envS envHw hagS hagH hsh hth vLE vLH xE xH hvLE hvLH hofE hofH
  have hcPosR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcPos
  obtain ⟨hTestSh, hTestHw⟩ := zeroTest_eval_agree (zk := zk) hcPosR hvLE hvLH hofE hofH hZpt
  rw [hTestSh, Option.some.injEq] at hcv; subst hcv
  cases hb0 : (if xE = 0 then zk.isTrueWhenZero else !zk.isTrueWhenZero) with
  | true =>
    simp only [hb0, ↓reduceIte] at hbr hTestHw
    obtain ⟨vH, hHwA, rest⟩ := ha'.2 vE hbr
    have hHw : (SymTerm.app3 .selp (zk.term (.app1 (.assumed s) x)) a b).hwVal unspecified envHw M0 = some vH := by
      simp only [SymTerm.hwVal, hTestHw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]; exact hHwA
    exact ⟨vH, hHw, rest⟩
  | false =>
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hbr hTestHw
    obtain ⟨vH, hHwB, rest⟩ := hb'.2 vE hbr
    have hHw : (SymTerm.app3 .selp (zk.term (.app1 (.assumed s) x)) a b).hwVal unspecified envHw M0 = some vH := by
      simp only [SymTerm.hwVal, hTestHw, Option.bind_eq_bind, Option.bind_some, Val.int.injEq,
        zero_ne_one, ↓reduceIte]; exact hHwB
    exact ⟨vH, hHw, rest⟩

/-- Rule: `fma.ftz(lg2.approx.ftz(assumed s x), fp32Ln2, d)` (or commuted `fp32Ln2` first) where
`(s, cL, x) ∈ S.zeroOrAtLeastSites` (`cL ≥ 1/2`), `d` satisfies `ShiftInfHolds` (`posInf = false`).
Reuses `InfReplay.logFma_hw_approx` directly! -/
theorem rule_shift_zeroLogFma {S : KernelNumericsSummary} {ftz : Bool}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hZ : S.ZeroOrAtLeastShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {s : Nat} {cL : ℚ} {x d : SymTerm} {eX : DyEst} {ieD out : InfDyEst} {Smax logSmax : Dy}
    (hmem : (s, cL, x) ∈ S.zeroOrAtLeastSites)
    (hLogSmax : Real.log ((5 / 4 : ℝ) * Smax.toField) ≤ logSmax.toField)
    (hchk : checkZeroLogFma cL eX ieD out Smax logSmax = true)
    (hX : ShiftDyHolds S.shiftSites eX unspecified envS envHw M0 .fp32 (.app1 (.assumed s) x))
    (hD : ShiftInfHolds S.shiftSites ieD unspecified envS envHw M0 .fp32 d) :
    ShiftInfHolds S.shiftSites out unspecified envS envHw M0 .fp32
      (.app3 (.ffma { ftz := ftz } .f32)
        (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
        (.const fp32Ln2) d) := by
  simp only [checkZeroLogFma, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcHalf, hNoPosD⟩, hNoPosO⟩, hOutNeg⟩, hOutNn⟩, hEXValid⟩, hSmax2⟩, hXHi⟩, hLog1⟩, hLog10⟩, hεLe⟩, hFinChk⟩ := hchk
  have hOutNn' : ∀ e, out.fin = some e → (0 : ℝ) ≤ e.rel.toField ∧ (0 : ℝ) ≤ e.abs.toField := by
    intro e he
    simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hOutNn
    exact ⟨Dy.nonneg_sound hOutNn.1, Dy.nonneg_sound hOutNn.2⟩
  refine ⟨hOutNn', fun vE hvE => ?_⟩
  have hRE : readExpShift S.shiftSites
      (.app3 (.ffma { ftz := ftz } .f32)
        (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
        (.const fp32Ln2) d) =
      .app2 (.fbin .add { ftz := ftz } .f32)
        (.app1 (.fun1 .log { ftz := ftz, approx := true } .f32) (readExpShift S.shiftSites (.app1 (.assumed s) x)))
        (readExpShift S.shiftSites d) := by
    conv_lhs => unfold readExpShift
    simp only [↓reduceIte]
  simp only [shiftVal, hRE, shiftEvalVal, Option.bind_eq_bind] at hvE
  cases hvL : shiftEvalVal S.shiftSites unspecified envS envHw M0 (readExpShift S.shiftSites (.app1 (.assumed s) x)) with
  | none => simp [hvL] at hvE
  | some vL =>
    simp only [hvL, Option.bind_some] at hvE
    cases hvLog : Fn1.evalVal M0 (.fun1 .log { ftz := ftz, approx := true } .f32) vL with
    | none => simp [hvLog] at hvE
    | some vLog =>
      simp only [hvLog, Option.bind_some] at hvE
      cases hvD : shiftEvalVal S.shiftSites unspecified envS envHw M0 (readExpShift S.shiftSites d) with
      | none => simp [hvD] at hvE
      | some vD =>
        simp only [hvD, Option.bind_some] at hvE
        obtain ⟨xE, xH, vLH, hvLH, hofLE, hofLH, hxLo, hxHi, hxErr⟩ := hX.2.2 vL hvL
        obtain ⟨vDH, hvDH, hDcase⟩ := hD.2 vD hvD
        have hZpt := hZ s cL x hmem envS envHw hagS hagH hsh hth vL vLH xE xH hvL hvLH hofLE hofLH
        have hLn2Dec : FP.ofVal (𝕜 := ℝ) .fp32 (.int fp32Ln2) =
            some (((11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) : ℝ) : ExtReal ℝ) := fp32Ln2_decode
        have hcHalfR : (1 / 2 : ℝ) ≤ (cL : ℝ) := half_le_rat_of_int hcHalf
        rcases hZpt with ⟨rfl, rfl⟩ | ⟨hxELo, hxHLo⟩
        · -- `xE = 0 ∧ xH = 0`: `log 0 = -∞` and `lg2 0 = -∞`, so both sides evaluate to `-∞`!
          rw [evalVal_fun1_exact M0 .log { ftz := ftz, approx := true } .f32 vL,
            exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some] at hvLog
          simp only [FP.un, lt_irrefl, ↓reduceIte, Option.map_some, Option.some.injEq] at hvLog; subst hvLog
          have hLgHw : (SymTerm.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x)).hwVal
              unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
            conv_lhs => unfold SymTerm.hwVal
            rw [hvLH]
            simp only [Option.bind_eq_bind, Option.bind_some]
            apply fn1_hwEvalWithInf_of_some
            simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
              elem_of_ofVal (ty := .f32) rfl hofLH, Option.bind_eq_bind, Option.bind_some]
            have hfl0 : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz, approx := true } ((0 : ℝ) : ExtReal ℝ) =
                ((0 : ℝ) : ExtReal ℝ) := by
              unfold FP.flushIn; simp only [ExtReal.toReal?_coe, abs_zero]; split_ifs <;> rfl
            rw [hfl0]; simp [FP.un, approxLane, FP.fit, Option.bind_eq_bind, FTy.fmt]
          have hCpos : (0 : ℝ) < (11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
          have hFlC : FP.flushIn .f32 { ftz := ftz } (((11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) : ℝ) : ExtReal ℝ) =
              (((11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) : ℝ) : ExtReal ℝ) := by
            unfold FP.flushIn; simp only [ExtReal.toReal?_coe, Bool.and_eq_true, decide_eq_true_eq]
            rw [if_neg (by rintro ⟨_, h⟩; rw [abs_of_pos hCpos, show FTy.f32.fmt.emin = -126 by decide] at h; norm_num at h)]
          rcases hDcase with ⟨_, hofDE, hofDH⟩ | ⟨hPosD, _, _⟩ | ⟨_, _, dE, dH, hofDE, hofDH, _, _, _⟩
          · rw [evalVal_fbin_exact envS M0 .add { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ⊥) vD,
              exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]),
              elem_of_ofVal (ty := .f32) rfl hofDE, Option.bind_some, Option.bind_some] at hvE
            simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hvE; subst hvE
            have hHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32)
                (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
                (.const fp32Ln2) d).hwVal unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
              conv_lhs => unfold SymTerm.hwVal
              rw [hLgHw, hvDH]
              simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
              apply fn3_hwEvalWithInf_of_some
              have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
              simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl,
                elem_of_ofVal (ty := .f32) rfl hofBot,
                elem_of_ofVal (ty := .f32) rfl hLn2Dec,
                elem_of_ofVal (ty := .f32) rfl hofDH, Option.map_some, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Bool.false_eq_true, ↓reduceIte]
              rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hFlC]
              simp [FP.fma, FP.mul, FP.add, hCpos, hCpos.ne', not_lt_of_gt hCpos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
            exact ⟨.num .fp32 ⊥, hHw, Or.inl ⟨hOutNeg, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
          · rw [hNoPosD] at hPosD; cases hPosD
          · rw [evalVal_fbin_exact envS M0 .add { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ⊥) vD,
              exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ⊥) rfl (by simp [FTy.fmt, FP.ofVal]),
              elem_of_ofVal (ty := .f32) rfl hofDE, Option.bind_some, Option.bind_some] at hvE
            simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hvE; subst hvE
            have hHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32)
                (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
                (.const fp32Ln2) d).hwVal unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
              conv_lhs => unfold SymTerm.hwVal
              rw [hLgHw, hvDH]
              simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
              apply fn3_hwEvalWithInf_of_some
              have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
              simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl,
                elem_of_ofVal (ty := .f32) rfl hofBot,
                elem_of_ofVal (ty := .f32) rfl hLn2Dec,
                elem_of_ofVal (ty := .f32) rfl hofDH, Option.map_some, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Bool.false_eq_true, ↓reduceIte, flushIn_coe]
              have hflCVal : flushVal FTy.f32.fmt ftz ((11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) =
                  (11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
                unfold flushVal
                rw [if_neg (by rintro ⟨_, h⟩; rw [abs_of_pos hCpos, show FTy.f32.fmt.emin = -126 by decide] at h; norm_num at h)]
              rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hflCVal]
              simp [FP.fma, FP.mul, FP.add, hCpos, hCpos.ne', not_lt_of_gt hCpos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
            exact ⟨.num .fp32 ⊥, hHw, Or.inl ⟨hOutNeg, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
        · -- `xE ≥ cL ≥ 1/2` and `xH ≥ cL ≥ 1/2`:
          have hxEHalf : (1 / 2 : ℝ) ≤ xE := hcHalfR.trans hxELo
          have hxEPos : 0 < xE := by linarith
          have hxHHalf : (1 / 2 : ℝ) ≤ xH := hcHalfR.trans hxHLo
          have hxHPos : 0 < xH := by linarith
          rw [evalVal_fun1_exact M0 .log { ftz := ftz, approx := true } .f32 vL,
            exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some] at hvLog
          simp only [FP.un, hxEPos, ↓reduceIte, Option.map_some, Option.some.injEq] at hvLog
          rw [show Spec.Transcendental.log xE = Real.log xE from rfl] at hvLog
          subst hvLog
          rcases hDcase with ⟨_, hofDE, hofDH⟩ | ⟨hPosD, _, _⟩ | ⟨eD, heDFin, dE, dH, hofDE, hofDH, hdLo, hdHi, hdErr⟩
          · -- `d = ⊥`: `log xE + ⊥ = ⊥` and `fma(lg2, ln2, ⊥) = ⊥`!
            rw [evalVal_fbin_exact envS M0 .add { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ((Real.log xE : ℝ) : ExtReal ℝ)) vD,
              exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ((Real.log xE : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]),
              elem_of_ofVal (ty := .f32) rfl hofDE, Option.bind_some, Option.bind_some] at hvE
            simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hvE; subst hvE
            -- Show `lg2.approx.ftz(xH)` produces finite `lgHw` via `logFma_hw_approx` with `m_hw = 0`!
            have hEXRel0 : (0 : ℝ) ≤ eX.rel.toField := hX.1
            have hEXAbs0 : (0 : ℝ) ≤ eX.abs.toField := hX.2.1
            set εS : ℝ := eX.rel.toField + 2 * eX.abs.toField
            have hε0 : 0 ≤ εS := by positivity
            have hεLt : εS ≤ 1 / 4 := by
              have := Dy.le_sound (𝕜 := ℝ) hεLe
              simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2] at this
              norm_num at this ⊢; dsimp only [εS]; linarith
            have hSdiff : |xH - xE| ≤ εS * xE := by
              rw [abs_of_pos hxEPos] at hxErr
              have : eX.abs.toField ≤ (2 * eX.abs.toField) * xE := by nlinarith
              dsimp only [εS]; linarith
            have hLogBounds : |Real.log xE| ≤ logSmax.toField := by
              have hSmax2' : (2 : ℝ) ≤ Smax.toField := by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hSmax2
              have hLog1' : (1 : ℝ) ≤ logSmax.toField := by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hLog1
              have hHi : Real.log xE ≤ logSmax.toField := by
                have h1 : xE ≤ (5 / 4 : ℝ) * Smax.toField := by
                  have := hxHi.trans (Dy.le_sound hXHi); linarith
                exact (Real.log_le_log hxEPos h1).trans hLogSmax
              have hLo : -logSmax.toField ≤ Real.log xE := by
                have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log xE := Real.log_le_log (by norm_num) hxEHalf
                have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
                have := ln2_lt; linarith
              exact abs_le.mpr ⟨hLo, hHi⟩
            have hLog10' : logSmax.toField ≤ (2 : ℝ) ^ (10 : ℕ) := by
              simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hLog10
            obtain ⟨lgHw, _, hlgHw, _, _⟩ := logFma_hw_approx hisa ftz (S' := xE) (S_hw := xH)
              (m_hw := 0) (lse_ex := Real.log xE) (ε_S := εS) (S_max := Smax.toField)
              (M_lse := logSmax.toField) (logSmax := logSmax.toField)
              hxEHalf (hxHi.trans (Dy.le_sound hXHi))
              (by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hSmax2)
              (by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hLog1)
              hLogSmax hLog10' hε0 hεLt hSdiff (by ring) hLogBounds (by linarith [show (2 : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ (17 : ℕ) by norm_num]) (by simp)
            have hLgHw : (SymTerm.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x)).hwVal
                unspecified envHw M0 = some (.num .fp32 (lgHw : ExtReal ℝ)) := by
              conv_lhs => unfold SymTerm.hwVal
              rw [hvLH]
              simp only [Option.bind_eq_bind, Option.bind_some]
              apply fn1_hwEvalWithInf_of_some
              simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
                elem_of_ofVal (ty := .f32) rfl hofLH, Option.bind_eq_bind, Option.bind_some, flushIn_coe]
              have hflXPos : 0 < flushVal .fp32 ftz xH := by
                unfold flushVal
                have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |xH| := by
                  rw [abs_of_pos hxHPos]; norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias]; linarith
                split_ifs with h
                · linarith
                · exact hxHPos
              simp only [show FTy.f32.fmt = FloatFormat.fp32 from rfl, FP.un, hflXPos, ↓reduceIte,
                Option.bind_some, Option.pure_def, approxLane, ExtReal.toReal?_coe, hlgHw, Option.map_some]
            have hHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32)
                (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
                (.const fp32Ln2) d).hwVal unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
              conv_lhs => unfold SymTerm.hwVal
              rw [hLgHw, hvDH]
              simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
              apply fn3_hwEvalWithInf_of_some
              have hofLg : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (lgHw : ExtReal ℝ)) = some (lgHw : ExtReal ℝ) := by simp [FP.ofVal]
              simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl,
                elem_of_ofVal (ty := .f32) rfl hofLg,
                elem_of_ofVal (ty := .f32) rfl hLn2Dec,
                elem_of_ofVal (ty := .f32) rfl hofDH, Option.map_some, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Bool.false_eq_true, ↓reduceIte, flushIn_coe]
              rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl]
              simp [FP.fma, FP.mul, FP.add, hwFit, FP.fit, roundBy, FTy.fmt]
            exact ⟨.num .fp32 ⊥, hHw, Or.inl ⟨hOutNeg, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
          · rw [hNoPosD] at hPosD; cases hPosD
          · -- Finite `d`: apply `logFma_hw_approx` directly!
            cases hOFin : out.fin with
            | none => rw [heDFin, hOFin] at hFinChk; simp at hFinChk
            | some eOut =>
              rw [heDFin, hOFin] at hFinChk
              simp only [Bool.and_eq_true, DyEst.valid] at hFinChk
              obtain ⟨⟨⟨⟨⟨⟨⟨hEDValid, hEOValid⟩, hMLse17⟩, hDH17⟩, hRelLe⟩, hAbsLe⟩, hLoLe⟩, hHiLe⟩ := hFinChk
              set εS : ℝ := eX.rel.toField + 2 * eX.abs.toField
              have hEXRel0 : (0 : ℝ) ≤ eX.rel.toField := hX.1
              have hEXAbs0 : (0 : ℝ) ≤ eX.abs.toField := hX.2.1
              have hε0 : 0 ≤ εS := by positivity
              have hεLt : εS ≤ 1 / 4 := by
                have := Dy.le_sound (𝕜 := ℝ) hεLe
                simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2] at this
                norm_num at this ⊢; dsimp only [εS]; linarith
              have hSdiff : |xH - xE| ≤ εS * xE := by
                rw [abs_of_pos hxEPos] at hxErr
                have : eX.abs.toField ≤ (2 * eX.abs.toField) * xE := by nlinarith
                dsimp only [εS]; linarith
              have hLogBounds : |Real.log xE| ≤ logSmax.toField := by
                have hHi : Real.log xE ≤ logSmax.toField := by
                  have h1 : xE ≤ (5 / 4 : ℝ) * Smax.toField := by
                    have hS2 : (2 : ℝ) ≤ Smax.toField := by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hSmax2
                    have := hxHi.trans (Dy.le_sound hXHi); linarith
                  exact (Real.log_le_log hxEPos h1).trans hLogSmax
                have hLo : -logSmax.toField ≤ Real.log xE := by
                  have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log xE := Real.log_le_log (by norm_num) hxEHalf
                  have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
                  have hLog1' : (1 : ℝ) ≤ logSmax.toField := by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hLog1
                  have := ln2_lt; linarith
                exact abs_le.mpr ⟨hLo, hHi⟩
              have hdSz : |dE| ≤ eD.size.toField := DyEst.abs_le_size hdLo hdHi
              have hEDRel0 : (0 : ℝ) ≤ eD.rel.toField := Dy.nonneg_sound hEDValid.1.1
              have hEDAbs0 : (0 : ℝ) ≤ eD.abs.toField := Dy.nonneg_sound hEDValid.1.2
              have hdErrBnd : |dH - dE| ≤ eD.rel.toField * eD.size.toField + eD.abs.toField := by
                have := mul_le_mul_of_nonneg_left hdSz hEDRel0; linarith
              have hdHAbs : |dH| ≤ (2 : ℝ) ^ (17 : ℕ) := by
                have h1 := abs_sub_abs_le_abs_sub dH dE
                have h2 := Dy.le_sound (𝕜 := ℝ) hDH17
                simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_pow2] at h2
                norm_num at h2 ⊢; linarith
              have hLseAbs : |Real.log xE + dH| ≤ logSmax.toField + (eD.size.toField + (eD.rel.toField * eD.size.toField + eD.abs.toField)) := by
                have htri := abs_add_le (Real.log xE) dH
                have h1 := abs_sub_abs_le_abs_sub dH dE
                linarith
              have hMLse17' : logSmax.toField + (eD.size.toField + (eD.rel.toField * eD.size.toField + eD.abs.toField)) ≤ (2 : ℝ) ^ (17 : ℕ) := by
                have := Dy.le_sound (𝕜 := ℝ) hMLse17
                simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_pow2] at this
                norm_num at this ⊢; linarith
              have hLog10' : logSmax.toField ≤ (2 : ℝ) ^ (10 : ℕ) := by
                simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hLog10
              obtain ⟨lgHw, rHw, hlgHw, hrHw, hLseErr⟩ := logFma_hw_approx hisa ftz (S' := xE) (S_hw := xH)
                (m_hw := dH) (lse_ex := Real.log xE + dH) (ε_S := εS) (S_max := Smax.toField)
                (M_lse := logSmax.toField + (eD.size.toField + (eD.rel.toField * eD.size.toField + eD.abs.toField)))
                (logSmax := logSmax.toField)
                hxEHalf (hxHi.trans (Dy.le_sound hXHi))
                (by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hSmax2)
                (by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hLog1)
                hLogSmax hLog10' hε0 hεLt hSdiff rfl hLseAbs hMLse17' hdHAbs
              rw [evalVal_fbin_exact envS M0 .add { ftz := ftz } rfl .f32 (.num FTy.f32.fmt ((Real.log xE : ℝ) : ExtReal ℝ)) vD,
                exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) (x := ((Real.log xE : ℝ) : ExtReal ℝ)) rfl (by simp [FTy.fmt, FP.ofVal]),
                elem_of_ofVal (ty := .f32) rfl hofDE, Option.bind_some, Option.bind_some] at hvE
              simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hvE; subst hvE
              have hLgHw : (SymTerm.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x)).hwVal
                  unspecified envHw M0 = some (.num .fp32 (lgHw : ExtReal ℝ)) := by
                conv_lhs => unfold SymTerm.hwVal
                rw [hvLH]
                simp only [Option.bind_eq_bind, Option.bind_some]
                apply fn1_hwEvalWithInf_of_some
                simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
                  elem_of_ofVal (ty := .f32) rfl hofLH, Option.bind_eq_bind, Option.bind_some, flushIn_coe]
                have hflXPos : 0 < flushVal .fp32 ftz xH := by
                  unfold flushVal
                  have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |xH| := by
                    rw [abs_of_pos hxHPos]; norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias]; linarith
                  split_ifs with h
                  · linarith
                  · exact hxHPos
                simp only [show FTy.f32.fmt = FloatFormat.fp32 from rfl, FP.un, hflXPos, ↓reduceIte,
                  Option.bind_some, Option.pure_def, approxLane, ExtReal.toReal?_coe, hlgHw, Option.map_some]
              have hFmaHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32)
                  (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
                  (.const fp32Ln2) d).hwVal unspecified envHw M0 = some (.num .fp32 (rHw : ExtReal ℝ)) := by
                conv_lhs => unfold SymTerm.hwVal
                rw [hLgHw, hvDH]
                simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
                apply fn3_hwEvalWithInf_of_some
                have hofLg : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (lgHw : ExtReal ℝ)) = some (lgHw : ExtReal ℝ) := by simp [FP.ofVal]
                simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl,
                  elem_of_ofVal (ty := .f32) rfl hofLg,
                  elem_of_ofVal (ty := .f32) rfl hLn2Dec,
                  elem_of_ofVal (ty := .f32) rfl hofDH, Option.map_some, Option.bind_eq_bind, Option.bind_some,
                  Option.pure_def, Bool.false_eq_true, ↓reduceIte, flushIn_coe]
                simp only [FP.fma, FP.mul, FP.add, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
                rw [hrHw]; rfl
              have hLoBnd : eOut.lo.toField ≤ Real.log xE + dE := by
                have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log xE := Real.log_le_log (by norm_num) hxEHalf
                have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
                have h3 := ln2_lt
                have h4 := Dy.le_sound (𝕜 := ℝ) hLoLe
                simp only [Dy.toField_sub, Dy.toField_ofInt, Int.cast_one] at h4
                linarith only [h1, h2, h3, h4, hdLo]
              have hHiBnd : Real.log xE + dE ≤ eOut.hi.toField := by
                have h1 : Real.log xE ≤ logSmax.toField := (abs_le.mp hLogBounds).2
                have h2 := Dy.le_sound (𝕜 := ℝ) hHiLe
                simp only [Dy.toField_add] at h2
                linarith only [h1, h2, hdHi]
              have hFinalErr : |rHw - (Real.log xE + dE)| ≤ eOut.rel.toField * |Real.log xE + dE| + eOut.abs.toField := by
                have htri := abs_sub_le rHw (Real.log xE + dH) (Real.log xE + dE)
                have hdSub : |(Real.log xE + dH) - (Real.log xE + dE)| = |dH - dE| := by ring_nf
                rw [hdSub] at htri
                have hAbsTri : |Real.log xE + dH| ≤ |Real.log xE + dE| + |dH - dE| := by
                  have := abs_sub_abs_le_abs_sub (Real.log xE + dH) (Real.log xE + dE)
                  rw [hdSub] at this; linarith only [this]
                have hRelLe' : (2 : ℝ) ^ (-24 : ℤ) ≤ eOut.rel.toField := by
                  simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hRelLe
                have hAbsLe' := Dy.le_sound (𝕜 := ℝ) hAbsLe
                simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2] at hAbsLe'
                have h43 : (4 / 3 : ℝ) * εS ≤ ((3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) * εS := by
                  have hle : (4 / 3 : ℝ) ≤ (3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by norm_num
                  exact mul_le_mul_of_nonneg_right hle hε0
                have hmul1 : (2 : ℝ) ^ (-24 : ℤ) * |Real.log xE + dH| ≤
                    (2 : ℝ) ^ (-24 : ℤ) * |Real.log xE + dE| + (2 : ℝ) ^ (-24 : ℤ) * |dH - dE| := by
                  have := mul_le_mul_of_nonneg_left hAbsTri (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ)); linarith only [this]
                have hmul2 : (2 : ℝ) ^ (-24 : ℤ) * |Real.log xE + dE| ≤ eOut.rel.toField * |Real.log xE + dE| :=
                  mul_le_mul_of_nonneg_right hRelLe' (abs_nonneg _)
                have hmul3 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * |dH - dE| ≤
                    (1 + (2 : ℝ) ^ (-24 : ℤ)) * (eD.rel.toField * eD.size.toField + eD.abs.toField) :=
                  mul_le_mul_of_nonneg_left hdErrBnd (by positivity)
                have hmul4 : (1 + (2 : ℝ) ^ (-24 : ℤ)) *
                    ((4 / 3 : ℝ) * εS + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                      (2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ)) ≤
                    (1 + (2 : ℝ) ^ (-24 : ℤ)) *
                    (((3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) * εS +
                      ((2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                        ((2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ)))) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  calc (4 / 3 : ℝ) * εS + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                        (2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ)
                      = (4 / 3 : ℝ) * εS + ((2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                          ((2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ))) := by ring
                    _ ≤ ((3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) * εS + ((2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                          ((2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ))) := add_le_add h43 le_rfl
                have hAbsLe'' : (1 + (2 : ℝ) ^ (-24 : ℤ)) *
                    (((3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) * εS +
                      ((2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                        ((2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ)))) +
                    (2 : ℝ) ^ (-125 : ℤ) + (1 + (2 : ℝ) ^ (-24 : ℤ)) * (eD.rel.toField * eD.size.toField + eD.abs.toField) ≤
                    eOut.abs.toField := by
                  simpa only [εS, Int.cast_ofNat] using hAbsLe'
                calc |rHw - (Real.log xE + dE)|
                    ≤ |rHw - (Real.log xE + dH)| + |dH - dE| := htri
                  _ ≤ ((2 : ℝ) ^ (-24 : ℤ) * |Real.log xE + dH| +
                        (1 + (2 : ℝ) ^ (-24 : ℤ)) *
                          ((4 / 3 : ℝ) * εS + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                            (2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ)) +
                        (2 : ℝ) ^ (-125 : ℤ)) + |dH - dE| := add_le_add hLseErr le_rfl
                  _ ≤ (((2 : ℝ) ^ (-24 : ℤ) * |Real.log xE + dE| + (2 : ℝ) ^ (-24 : ℤ) * |dH - dE|) +
                        (1 + (2 : ℝ) ^ (-24 : ℤ)) *
                          (((3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) * εS +
                            ((2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                              ((2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ)))) +
                        (2 : ℝ) ^ (-125 : ℤ)) + |dH - dE| :=
                      add_le_add (add_le_add (add_le_add hmul1 hmul4) le_rfl) le_rfl
                  _ = (2 : ℝ) ^ (-24 : ℤ) * |Real.log xE + dE| +
                        ((1 + (2 : ℝ) ^ (-24 : ℤ)) *
                          (((3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) * εS +
                            ((2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                              ((2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ)))) +
                        (2 : ℝ) ^ (-125 : ℤ) + (1 + (2 : ℝ) ^ (-24 : ℤ)) * |dH - dE|) := by ring
                  _ ≤ eOut.rel.toField * |Real.log xE + dE| +
                        ((1 + (2 : ℝ) ^ (-24 : ℤ)) *
                          (((3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) * εS +
                            ((2 : ℝ) ^ (-22 : ℤ) * logSmax.toField +
                              ((2 : ℝ) ^ (-27 : ℤ) * logSmax.toField + (2 : ℝ) ^ (-124 : ℤ)))) +
                        (2 : ℝ) ^ (-125 : ℤ) + (1 + (2 : ℝ) ^ (-24 : ℤ)) * (eD.rel.toField * eD.size.toField + eD.abs.toField)) :=
                      add_le_add hmul2 (add_le_add le_rfl hmul3)
                  _ ≤ eOut.rel.toField * |Real.log xE + dE| + eOut.abs.toField := add_le_add le_rfl hAbsLe''
              exact ⟨.num .fp32 (rHw : ExtReal ℝ), hFmaHw,
                Or.inr (Or.inr ⟨eOut, rfl, Real.log xE + dE, rHw, by simp [FTy.fmt, FP.ofVal],
                  by simp [FP.ofVal], hLoBnd, hHiBnd, hFinalErr⟩)⟩

/-- Helper lemma: `Real.log ((5 / 4) * Smax) ≤ k` whenever `(5 / 4) * Smax ≤ 2 ^ k` (since `ln 2 < 1`).
Provides a 1-line pure `by decide` discharge of `hLogSmax` for `rule_shift_zeroLogFma` / `rule_shift_zeroLogMul`! -/
theorem log_five_fourths_le_of_le_pow2 {Smax : Dy} {k : ℕ}
    (hS0 : Smax.nonneg = true)
    (hle : (((Dy.ofInt 5).mul (Dy.pow2 (-2))).mul Smax).le (Dy.pow2 k) = true) :
    Real.log ((5 / 4 : ℝ) * Smax.toField) ≤ ((Dy.ofInt k).toField : ℝ) := by
  have hS0' : (0 : ℝ) ≤ Smax.toField := Dy.nonneg_sound hS0
  rcases eq_or_lt_of_le hS0' with h0 | hpos
  · rw [← h0, mul_zero, Real.log_zero]; simp [Dy.toField_ofInt]
  · have hle' : (5 / 4 : ℝ) * Smax.toField ≤ (2 : ℝ) ^ k := by
      have := Dy.le_sound (𝕜 := ℝ) hle
      simp only [Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, zpow_natCast] at this
      norm_num at this ⊢; linarith
    have hlog := Real.log_le_log (by positivity) hle'
    rw [Real.log_pow] at hlog
    have hlt1 : Real.log 2 ≤ 1 := by have := ln2_lt; linarith
    have hm : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hlt1 (Nat.cast_nonneg k)
    simp only [Dy.toField_ofInt, Int.cast_natCast, mul_one] at hm ⊢
    linarith

/-- Tight hardware `mul.ftz(lg2.approx.ftz(S_hw), fp32Ln2)` error bound against `Real.log S'`,
using the exact second-order bound `|log S_hw - log S'| ≤ cLog` verified by `ε_S ≤ cLog * (1 - ε_S)`
(no loose `4/3` or `3/2` inflation!). -/
theorem logMul_hw_approx_tight {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    (ftz : Bool) {S' S_hw ε_S cLog S_max logSmax : ℝ}
    (hS'Lo : 1 / 2 ≤ S') (hS'Hi : S' ≤ S_max) (hSmax2 : 2 ≤ S_max)
    (hLogSmax1 : 1 ≤ logSmax) (hLogSmax : Real.log ((5 / 4 : ℝ) * S_max) ≤ logSmax)
    (hLogSmaxHi : logSmax ≤ 2 ^ 10)
    (hε0 : 0 ≤ ε_S) (hεLt : ε_S ≤ 1 / 4) (hcLog0 : 0 ≤ cLog) (hcLog : ε_S ≤ cLog * (1 - ε_S))
    (hSdiff : |S_hw - S'| ≤ ε_S * S') :
    ∃ lgHw rHw : ℝ,
      FP.fit .f32 { ftz := ftz, approx := true }
        ((unspecified.approx1 .lg2 { ftz := ftz, approx := true } .f32 (flushVal .fp32 ftz S_hw) : ℝ) : ExtReal ℝ) =
        some (lgHw : ExtReal ℝ) ∧
      hwFit .f32 { ftz := ftz }
        ((flushVal .fp32 ftz lgHw * flushVal .fp32 ftz ((11629080 : ℝ) * 2 ^ (-24 : ℤ)) : ℝ) : ExtReal ℝ) =
        some (rHw : ExtReal ℝ) ∧
      |rHw - Real.log S'| ≤
        (2 : ℝ) ^ (-24 : ℤ) * |Real.log S'| +
        (1 + (2 : ℝ) ^ (-24 : ℤ)) *
          (cLog + (2 : ℝ) ^ (-22 : ℤ) * logSmax + (2 : ℝ) ^ (-27 : ℤ) * logSmax + (2 : ℝ) ^ (-124 : ℤ)) +
        (2 : ℝ) ^ (-125 : ℤ) := by
  set cLn2 : ℝ := (11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)
  have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
  have hlog2Gt : 69 / 100 < Real.log 2 := by have := ln2_gt; linarith
  have hS'Pos : 0 < S' := by linarith
  have hShwLo : (3 / 8 : ℝ) ≤ S_hw := by have := (abs_le.mp hSdiff).1; nlinarith
  have hShwPos : 0 < S_hw := by linarith
  have hShwHi : S_hw ≤ (5 / 4 : ℝ) * S_max := by have := (abs_le.mp hSdiff).2; nlinarith
  have hflS : flushVal .fp32 ftz S_hw = S_hw := by
    unfold flushVal
    have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |S_hw| := by
      rw [abs_of_pos hShwPos]
      have : (2 : ℝ) ^ FloatFormat.fp32.emin < 3 / 8 := by norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias]
      linarith
    split_ifs with h <;> first | linarith | rfl
  have hflC : flushVal .fp32 ftz cLn2 = cLn2 := by
    unfold flushVal
    have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |cLn2| := by
      norm_num [cLn2, FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias]
    split_ifs with h <;> first | linarith | rfl
  have hmaxF : (2 : ℝ) ^ (24 : ℤ) ≤ FloatFormat.fp32.maxFinite := by
    norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.bias]
  have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]; split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-125 : ℤ) := by
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    simp only [fitEta, roundEta, hemin, hp]; split_ifs <;> norm_num
  have hflEtaLe : ((Dy.flushEta .fp32 ftz).toField : ℝ) ≤ (2 : ℝ) ^ (-125 : ℤ) := by
    rw [Dy.flushEta_toField]
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    rw [hemin, hp]; split_ifs <;> norm_num
  -- Step 1: exact `|log S_hw - log S'| ≤ cLog`!
  have hLogDiff : |Real.log S_hw - Real.log S'| ≤ cLog := by
    have h1 : Real.log S_hw - Real.log S' ≤ ε_S := by
      rw [← Real.log_div hShwPos.ne' hS'Pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hShwPos hS'Pos)
      have hdiv : S_hw / S' - 1 ≤ ε_S := by
        rw [sub_le_iff_le_add, div_le_iff₀ hS'Pos]; have := (abs_le.mp hSdiff).2; linarith
      linarith
    have hεLeC : ε_S ≤ cLog := by nlinarith
    have h2 : Real.log S' - Real.log S_hw ≤ cLog := by
      rw [← Real.log_div hS'Pos.ne' hShwPos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hS'Pos hShwPos)
      have hShwGe : (1 - ε_S) * S' ≤ S_hw := by have := (abs_le.mp hSdiff).1; linarith
      have hdiv : S' / S_hw - 1 ≤ cLog := by
        rw [div_sub_one hShwPos.ne', div_le_iff₀ hShwPos]
        have hSsub : S' - S_hw ≤ ε_S * S' := by have := (abs_le.mp hSdiff).1; linarith
        have hm1 : cLog * ((1 - ε_S) * S') ≤ cLog * S_hw := mul_le_mul_of_nonneg_left hShwGe hcLog0
        have hm2 : ε_S * S' ≤ cLog * (1 - ε_S) * S' := mul_le_mul_of_nonneg_right hcLog hS'Pos.le
        linarith
      linarith
    rw [abs_le]; constructor <;> linarith
  have hLogShwAbs : |Real.log S_hw| ≤ logSmax := by
    rw [abs_le]; constructor
    · have h1 : Real.log (3 / 8) ≤ Real.log S_hw := Real.log_le_log (by norm_num) hShwLo
      have h2 : -(1 : ℝ) ≤ Real.log (3 / 8) := by
        have hle : Real.exp (-1) ≤ (3 / 8 : ℝ) := by
          rw [Real.exp_neg]
          have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num at hgt ⊢; linarith
        rw [← Real.log_exp (-1)]; exact Real.log_le_log (Real.exp_pos _) hle
      linarith
    · exact (Real.log_le_log hShwPos hShwHi).trans hLogSmax
  set lgEx : ℝ := Real.log S_hw / Real.log 2
  set yLg : ℝ := unspecified.approx1 .lg2 { ftz := ftz, approx := true } .f32 S_hw
  have hLgIsa : approxStated .lg2 .f32 S_hw lgEx yLg :=
    hisa.1 .lg2 { ftz := ftz, approx := true } .f32 S_hw lgEx (by simp [FP.un, hShwPos, lgEx, Spec.log])
  have hLgErr : |yLg - lgEx| ≤ (2 : ℝ) ^ (-22 : ℤ) * (logSmax / Real.log 2) := by
    by_cases hmid : 1 / 2 < S_hw ∧ S_hw < 2
    · have h1 := hLgIsa.1 hmid
      have h2 : (1 : ℝ) ≤ logSmax / Real.log 2 := by rw [le_div_iff₀ hlog2Pos]; have := ln2_lt; linarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
    · have h1 := hLgIsa.2 hShwPos hmid
      have h2 : |lgEx| ≤ logSmax / Real.log 2 := by
        simp only [lgEx, abs_div, abs_of_pos hlog2Pos]; exact div_le_div_of_nonneg_right hLogShwAbs hlog2Pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hLgMulErr : |yLg * Real.log 2 - Real.log S_hw| ≤ (2 : ℝ) ^ (-22 : ℤ) * logSmax := by
    have heq : yLg * Real.log 2 - Real.log S_hw = (yLg - lgEx) * Real.log 2 := by simp only [lgEx]; field_simp
    rw [heq, abs_mul, abs_of_pos hlog2Pos]
    have hmul := mul_le_mul_of_nonneg_right hLgErr hlog2Pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hlog2Pos.ne'] at hmul
  have hyLgAbs : |yLg| ≤ 2 * logSmax := by
    have h1 := abs_sub_abs_le_abs_sub yLg lgEx
    have h2 : |lgEx| ≤ logSmax / Real.log 2 := by
      simp only [lgEx, abs_div, abs_of_pos hlog2Pos]; exact div_le_div_of_nonneg_right hLogShwAbs hlog2Pos.le
    have h3 : logSmax / Real.log 2 ≤ (3 / 2 : ℝ) * logSmax := by rw [div_le_iff₀ hlog2Pos]; nlinarith
    norm_num at hLgErr ⊢; linarith
  have hyLgMax : |yLg| ≤ FloatFormat.fp32.maxFinite := by linarith
  have hfitEq : FP.fit .f32 { ftz := ftz, approx := true } (yLg : ExtReal ℝ) =
      FP.fit .f32 { ftz := ftz } (yLg : ExtReal ℝ) :=
    congrFun (fit_eq_ftz_nearest (𝕜 := ℝ) .f32 (m := { ftz := ftz, approx := true }) (Or.inl rfl)) _
  obtain ⟨lgHw, hlgHw0⟩ := fit_some_of_abs_le .f32 ftz hyLgMax
  have hlgHw : FP.fit .f32 { ftz := ftz, approx := true } (yLg : ExtReal ℝ) = some (lgHw : ExtReal ℝ) := by
    rw [hfitEq]; exact hlgHw0
  have hlgFitErr := fit_exact_le .f32 ftz hyLgMax hlgHw0
  set mulIn : ℝ := flushVal .fp32 ftz lgHw * cLn2
  have hPreErr : |mulIn - Real.log S'| ≤
      cLog + (2 : ℝ) ^ (-22 : ℤ) * logSmax + (2 : ℝ) ^ (-27 : ℤ) * logSmax + (2 : ℝ) ^ (-124 : ℤ) := by
    have heq : mulIn - Real.log S' =
        (flushVal .fp32 ftz lgHw - lgHw) * cLn2 +
        (lgHw - yLg) * cLn2 +
        yLg * (cLn2 - Real.log 2) +
        (yLg * Real.log 2 - Real.log S_hw) +
        (Real.log S_hw - Real.log S') := by simp only [mulIn]; ring
    rw [heq]
    have ht1 := abs_add_le ((flushVal .fp32 ftz lgHw - lgHw) * cLn2 + (lgHw - yLg) * cLn2 +
        yLg * (cLn2 - Real.log 2) + (yLg * Real.log 2 - Real.log S_hw)) (Real.log S_hw - Real.log S')
    have ht2 := abs_add_le ((flushVal .fp32 ftz lgHw - lgHw) * cLn2 + (lgHw - yLg) * cLn2 +
        yLg * (cLn2 - Real.log 2)) (yLg * Real.log 2 - Real.log S_hw)
    have ht3 := abs_add_le ((flushVal .fp32 ftz lgHw - lgHw) * cLn2 + (lgHw - yLg) * cLn2)
        (yLg * (cLn2 - Real.log 2))
    have ht4 := abs_add_le ((flushVal .fp32 ftz lgHw - lgHw) * cLn2) ((lgHw - yLg) * cLn2)
    have hcPos : 0 < cLn2 := by norm_num [cLn2]
    have hcLt1 : cLn2 ≤ 1 := by norm_num [cLn2]
    have ha1 : |(flushVal .fp32 ftz lgHw - lgHw) * cLn2| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
      rw [abs_mul, abs_of_pos hcPos]; have := mul_le_mul (hflBound lgHw) hcLt1 hcPos.le (by positivity); linarith
    have ha2 : |(lgHw - yLg) * cLn2| ≤ (2 : ℝ) ^ (-125 : ℤ) := by
      rw [abs_mul, abs_of_pos hcPos]
      have hle : |lgHw - yLg| ≤ (2 : ℝ) ^ (-125 : ℤ) := le_trans hlgFitErr hflEtaLe
      have := mul_le_mul hle hcLt1 hcPos.le (by positivity); linarith
    have ha3 : |yLg * (cLn2 - Real.log 2)| ≤ (2 : ℝ) ^ (-27 : ℤ) * logSmax := by
      rw [abs_mul]; have h1 := mul_le_mul hyLgAbs fp32Ln2_sub_log2 (abs_nonneg _) (by positivity)
      norm_num at h1 ⊢; linarith
    have hconst124 : (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ (-124 : ℤ) := by norm_num
    linarith only [ht1, ht2, ht3, ht4, ha1, ha2, ha3, hLgMulErr, hLogDiff, hconst124]
  have hLogS'Abs : |Real.log S'| ≤ logSmax := by
    rw [abs_le]; constructor
    · have h1 : Real.log (1 / 2) ≤ Real.log S' := Real.log_le_log (by norm_num) hS'Lo
      rw [one_div, Real.log_inv] at h1; have := ln2_lt; linarith
    · exact (Real.log_le_log hS'Pos (by linarith : S' ≤ (5 / 4 : ℝ) * S_max)).trans hLogSmax
  have hmulInMax : |mulIn| ≤ FloatFormat.fp32.maxFinite := by
    have h1 := abs_sub_abs_le_abs_sub mulIn (Real.log S')
    have h2 : |mulIn| ≤ |flushVal .fp32 ftz lgHw| * cLn2 := by
      simp only [mulIn, abs_mul, abs_of_pos (by norm_num [cLn2] : (0 : ℝ) < cLn2)]; exact le_rfl
    have h3 : |lgHw| ≤ 2 * logSmax + (2 : ℝ) ^ (-125 : ℤ) := by
      have := abs_sub_abs_le_abs_sub lgHw yLg; linarith [le_trans hlgFitErr hflEtaLe]
    have h4 : |flushVal .fp32 ftz lgHw| ≤ 2 * logSmax + (2 : ℝ) ^ (-125 : ℤ) :=
      (abs_flushVal_le .fp32 ftz lgHw).trans h3
    have h5 : (2 * logSmax + (2 : ℝ) ^ (-125 : ℤ)) * cLn2 ≤ (2 : ℝ) ^ (24 : ℤ) := by
      have hm : (2 * logSmax + (2 : ℝ) ^ (-125 : ℤ)) * cLn2 ≤ (2 * (2 : ℝ) ^ 10 + (2 : ℝ) ^ (-125 : ℤ)) * cLn2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by norm_num [cLn2])
      have hc : (2 * (2 : ℝ) ^ 10 + (2 : ℝ) ^ (-125 : ℤ)) * cLn2 ≤ (2 : ℝ) ^ (24 : ℤ) := by norm_num [cLn2]
      linarith
    have h6 : |flushVal .fp32 ftz lgHw| * cLn2 ≤ (2 * logSmax + (2 : ℝ) ^ (-125 : ℤ)) * cLn2 :=
      mul_le_mul_of_nonneg_right h4 (by norm_num [cLn2])
    linarith
  obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 ftz hmulInMax
  have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrHw hmulInMax
  have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by
    simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
  refine ⟨lgHw, rHw, by simpa only [hflS] using hlgHw, by simpa only [hflC] using hrHw, ?_⟩
  have htri := abs_sub_le rHw mulIn (Real.log S')
  have hmAbs : |mulIn| ≤ |Real.log S'| + |mulIn - Real.log S'| := by
    have := abs_sub_abs_le_abs_sub mulIn (Real.log S'); linarith
  have hm1 := mul_le_mul_of_nonneg_left hmAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
  have hm2 := mul_le_mul_of_nonneg_left hPreErr (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-24 : ℤ))
  linarith only [htri, hrRound, hm1, hm2, hfitEtaLe]

/-- Tight decidable check for `rule_shift_zeroLogMul`: verifies `logMul_hw_approx_tight` preconditions
with `εS ≤ cLog * (1 - εS)` and output `InfDyEst`. -/
def checkZeroLogMul (cL : ℚ) (eX : DyEst) (out : InfDyEst) (Smax logSmax cLog : Dy) : Bool :=
  let εS := eX.rel.add ((Dy.ofInt 2).mul eX.abs)
  let logErr := cLog.add (((Dy.pow2 (-22)).mul logSmax).add (((Dy.pow2 (-27)).mul logSmax).add (Dy.pow2 (-124))))
  let absReq := ((Dy.one.add (Dy.pow2 (-24))).mul logErr).add (Dy.pow2 (-125))
  decide ((cL.den : ℤ) ≤ 2 * cL.num) &&
  !out.posInf && out.negInf && out.nonnegB &&
  eX.valid && (Dy.ofInt 2).le Smax && eX.hi.le Smax &&
  Dy.one.le logSmax && logSmax.le (Dy.pow2 10) &&
  εS.le (Dy.pow2 (-2)) && cLog.nonneg && εS.le (cLog.mul (Dy.one.sub εS)) &&
  match out.fin with
  | none => false
  | some eOut =>
    eOut.valid && (Dy.pow2 (-24)).le eOut.rel && absReq.le eOut.abs &&
    eOut.lo.le (Dy.ofInt (-1)) && logSmax.le eOut.hi

/-- Rule: `mul.ftz(lg2.approx.ftz(assumed s x), fp32Ln2)` (`comm = false`) or commuted (`comm = true`),
where `(s, cL, x) ∈ S.zeroOrAtLeastSites` (`cL ≥ 1/2`). Uses tight `ε_S / (1 - ε_S)` log error! -/
theorem rule_shift_zeroLogMul {S : KernelNumericsSummary} {ftz comm : Bool}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hZ : S.ZeroOrAtLeastShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {s : Nat} {cL : ℚ} {x : SymTerm} {eX : DyEst} {out : InfDyEst} {Smax logSmax cLog : Dy}
    (hmem : (s, cL, x) ∈ S.zeroOrAtLeastSites)
    (hLogSmax : Real.log ((5 / 4 : ℝ) * Smax.toField) ≤ logSmax.toField)
    (hchk : checkZeroLogMul cL eX out Smax logSmax cLog = true)
    (hX : ShiftDyHolds S.shiftSites eX unspecified envS envHw M0 .fp32 (.app1 (.assumed s) x)) :
    ShiftInfHolds S.shiftSites out unspecified envS envHw M0 .fp32
      (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) (.const fp32Ln2)
          (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
       else .app2 (.fbin .mul { ftz := ftz } .f32)
          (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
          (.const fp32Ln2)) := by
  simp only [checkZeroLogMul, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcHalf, hNoPosO⟩, hOutNeg⟩, hOutNn⟩, hEXValid⟩, hSmax2⟩, hXHi⟩, hLog1⟩, hLog10⟩, hεLe⟩, hcLog0⟩, hcLogChk⟩, hFinChk⟩ := hchk
  have hOutNn' : ∀ e, out.fin = some e → (0 : ℝ) ≤ e.rel.toField ∧ (0 : ℝ) ≤ e.abs.toField := by
    intro e he
    simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hOutNn
    exact ⟨Dy.nonneg_sound hOutNn.1, Dy.nonneg_sound hOutNn.2⟩
  refine ⟨hOutNn', fun vE hvE => ?_⟩
  have hRE : readExpShift S.shiftSites
      (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) (.const fp32Ln2)
          (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
       else .app2 (.fbin .mul { ftz := ftz } .f32)
          (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
          (.const fp32Ln2)) =
      .app1 (.fun1 .log { ftz := ftz, approx := true } .f32)
        (readExpShift S.shiftSites (.app1 (.assumed s) x)) := by
    cases comm <;> (simp only [Bool.false_eq_true, ↓reduceIte]; conv_lhs => unfold readExpShift; simp only [↓reduceIte])
  simp only [shiftVal, hRE, shiftEvalVal, Option.bind_eq_bind] at hvE
  cases hvL : shiftEvalVal S.shiftSites unspecified envS envHw M0 (readExpShift S.shiftSites (.app1 (.assumed s) x)) with
  | none => simp [hvL] at hvE
  | some vL =>
    simp only [hvL, Option.bind_some] at hvE
    obtain ⟨xE, xH, vLH, hvLH, hofLE, hofLH, hxLo, hxHi, hxErr⟩ := hX.2.2 vL hvL
    have hZpt := hZ s cL x hmem envS envHw hagS hagH hsh hth vL vLH xE xH hvL hvLH hofLE hofLH
    have hLn2Dec : FP.ofVal (𝕜 := ℝ) .fp32 (.int fp32Ln2) =
        some (((11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) : ℝ) : ExtReal ℝ) := fp32Ln2_decode
    have hcHalfR : (1 / 2 : ℝ) ≤ (cL : ℝ) := half_le_rat_of_int hcHalf
    have hCpos : (0 : ℝ) < (11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    have hFlC : FP.flushIn .f32 { ftz := ftz } (((11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) : ℝ) : ExtReal ℝ) =
        (((11629080 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) : ℝ) : ExtReal ℝ) := by
      unfold FP.flushIn; simp only [ExtReal.toReal?_coe, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by rintro ⟨_, h⟩; rw [abs_of_pos hCpos, show FTy.f32.fmt.emin = -126 by decide] at h; norm_num at h)]
    rcases hZpt with ⟨rfl, rfl⟩ | ⟨hxELo, hxHLo⟩
    · -- `xE = 0 ∧ xH = 0`: both evaluate to `-∞`!
      rw [evalVal_fun1_exact M0 .log { ftz := ftz, approx := true } .f32 vL,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some] at hvE
      simp only [FP.un, lt_irrefl, ↓reduceIte, Option.map_some, Option.some.injEq] at hvE; subst hvE
      have hLgHw : (SymTerm.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x)).hwVal
          unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal
        rw [hvLH]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn1_hwEvalWithInf_of_some
        simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
          elem_of_ofVal (ty := .f32) rfl hofLH, Option.bind_eq_bind, Option.bind_some]
        have hfl0 : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz, approx := true } ((0 : ℝ) : ExtReal ℝ) =
            ((0 : ℝ) : ExtReal ℝ) := by unfold FP.flushIn; simp only [ExtReal.toReal?_coe, abs_zero]; split_ifs <;> rfl
        rw [hfl0]; simp [FP.un, approxLane, FP.fit, Option.bind_eq_bind, FTy.fmt]
      have hHw : (if comm then SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) (.const fp32Ln2)
            (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
          else SymTerm.app2 (.fbin .mul { ftz := ftz } .f32)
            (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
            (.const fp32Ln2)).hwVal unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
        have hofBot : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 ⊥) = some ⊥ := by simp [FP.ofVal]
        cases comm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; conv_lhs => unfold SymTerm.hwVal
          rw [hLgHw]; simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofBot, elem_of_ofVal (ty := .f32) rfl hLn2Dec,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
          rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hFlC]
          simp [FP.bin, FP.mul, hCpos, hCpos.ne', not_lt_of_gt hCpos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
        | true =>
          simp only [↓reduceIte]; conv_lhs => unfold SymTerm.hwVal
          rw [hLgHw]; simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hLn2Dec, elem_of_ofVal (ty := .f32) rfl hofBot,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
          rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hFlC]
          simp [FP.bin, FP.mul, hCpos, hCpos.ne', not_lt_of_gt hCpos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
      exact ⟨.num .fp32 ⊥, hHw, Or.inl ⟨hOutNeg, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
    · -- `xE ≥ 1/2` and `xH ≥ 1/2`: apply `logMul_hw_approx_tight`!
      cases hOFin : out.fin with
      | none => rw [hOFin] at hFinChk; simp at hFinChk
      | some eOut =>
        rw [hOFin] at hFinChk
        simp only [Bool.and_eq_true] at hFinChk
        obtain ⟨⟨⟨⟨_, hRelLe⟩, hAbsLe⟩, hLoLe⟩, hHiLe⟩ := hFinChk
        have hxEHalf : (1 / 2 : ℝ) ≤ xE := hcHalfR.trans hxELo
        have hxEPos : 0 < xE := by linarith
        have hxHHalf : (1 / 2 : ℝ) ≤ xH := hcHalfR.trans hxHLo
        have hxHPos : 0 < xH := by linarith
        rw [evalVal_fun1_exact M0 .log { ftz := ftz, approx := true } .f32 vL,
          exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some] at hvE
        simp only [FP.un, hxEPos, ↓reduceIte, Option.map_some, Option.some.injEq] at hvE
        rw [show Spec.Transcendental.log xE = Real.log xE from rfl] at hvE; subst hvE
        set εS : ℝ := eX.rel.toField + 2 * eX.abs.toField
        have hε0 : 0 ≤ εS := add_nonneg hX.1 (by linarith [hX.2.1])
        have hεLt : εS ≤ 1 / 4 := by
          have := Dy.le_sound (𝕜 := ℝ) hεLe
          simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2] at this
          norm_num at this ⊢; dsimp only [εS]; linarith
        have hcLog0' : (0 : ℝ) ≤ cLog.toField := Dy.nonneg_sound hcLog0
        have hcLog' : εS ≤ cLog.toField * (1 - εS) := by
          have := Dy.le_sound (𝕜 := ℝ) hcLogChk
          simp only [Dy.toField_add, Dy.toField_sub, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Int.cast_ofNat] at this
          dsimp only [εS]; linarith
        have hSdiff : |xH - xE| ≤ εS * xE := by
          rw [abs_of_pos hxEPos] at hxErr
          have : eX.abs.toField ≤ (2 * eX.abs.toField) * xE := by nlinarith [hX.2.1]
          dsimp only [εS]; linarith
        have hLog10' : logSmax.toField ≤ (2 : ℝ) ^ (10 : ℕ) := by
          simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hLog10
        obtain ⟨lgHw, rHw, hlgHw, hrHw, hLogErr⟩ := logMul_hw_approx_tight hisa ftz
          hxEHalf (hxHi.trans (Dy.le_sound hXHi))
          (by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hSmax2)
          (by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hLog1)
          hLogSmax hLog10' hε0 hεLt hcLog0' hcLog' hSdiff
        have hLgHw : (SymTerm.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x)).hwVal
            unspecified envHw M0 = some (.num .fp32 (lgHw : ExtReal ℝ)) := by
          conv_lhs => unfold SymTerm.hwVal
          rw [hvLH]; simp only [Option.bind_eq_bind, Option.bind_some]
          apply fn1_hwEvalWithInf_of_some
          simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
            elem_of_ofVal (ty := .f32) rfl hofLH, Option.bind_eq_bind, Option.bind_some, flushIn_coe]
          have hflXPos : 0 < flushVal .fp32 ftz xH := by
            unfold flushVal
            have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |xH| := by
              rw [abs_of_pos hxHPos]; norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias]; linarith
            split_ifs with h <;> first | linarith | exact hxHPos
          simp only [show FTy.f32.fmt = FloatFormat.fp32 from rfl, FP.un, hflXPos, ↓reduceIte,
            Option.bind_some, Option.pure_def, approxLane, ExtReal.toReal?_coe, hlgHw, Option.map_some]
        have hHw : (if comm then SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) (.const fp32Ln2)
              (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
            else SymTerm.app2 (.fbin .mul { ftz := ftz } .f32)
              (.app1 (.fun1 .lg2 { ftz := ftz, approx := true } .f32) (.app1 (.assumed s) x))
              (.const fp32Ln2)).hwVal unspecified envHw M0 = some (.num .fp32 (rHw : ExtReal ℝ)) := by
          have hofLg : FP.ofVal (𝕜 := ℝ) .fp32 (.num .fp32 (lgHw : ExtReal ℝ)) = some (lgHw : ExtReal ℝ) := by simp [FP.ofVal]
          cases comm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; conv_lhs => unfold SymTerm.hwVal
            rw [hLgHw]; simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
            apply fn2_hwEvalWithInf_of_some
            simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
              elem_of_ofVal (ty := .f32) rfl hofLg, elem_of_ofVal (ty := .f32) rfl hLn2Dec,
              Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
            simp only [FP.bin, FP.mul, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
            rw [hrHw]; rfl
          | true =>
            simp only [↓reduceIte]; conv_lhs => unfold SymTerm.hwVal
            rw [hLgHw]; simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
            apply fn2_hwEvalWithInf_of_some
            simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
              elem_of_ofVal (ty := .f32) rfl hLn2Dec, elem_of_ofVal (ty := .f32) rfl hofLg,
              Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe]
            simp only [FP.bin, FP.mul, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
            rw [mul_comm (flushVal .fp32 ftz ((11629080 : ℝ) * 2 ^ (-24 : ℤ))) (flushVal .fp32 ftz lgHw), hrHw]; rfl
        have hLoBnd : eOut.lo.toField ≤ Real.log xE := by
          have h1 : Real.log (1 / 2) ≤ Real.log xE := Real.log_le_log (by norm_num) hxEHalf
          rw [one_div, Real.log_inv] at h1
          have h2 : (eOut.lo.toField : ℝ) ≤ -1 := by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hLoLe
          have := ln2_lt; linarith
        have hHiBnd : Real.log xE ≤ eOut.hi.toField := by
          have hSmax2' : (2 : ℝ) ≤ Smax.toField := by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hSmax2
          have h1 : Real.log xE ≤ logSmax.toField := (Real.log_le_log hxEPos (by have := hxHi.trans (Dy.le_sound hXHi); linarith)).trans hLogSmax
          exact h1.trans (Dy.le_sound hHiLe)
        have hErrBnd : |rHw - Real.log xE| ≤ eOut.rel.toField * |Real.log xE| + eOut.abs.toField := by
          have hRel' : (2 : ℝ) ^ (-24 : ℤ) ≤ eOut.rel.toField := by simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hRelLe
          have hAbs' := Dy.le_sound (𝕜 := ℝ) hAbsLe
          simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2] at hAbs'
          have hm := mul_le_mul_of_nonneg_right hRel' (abs_nonneg (Real.log xE))
          linarith only [hLogErr, hm, hAbs']
        exact ⟨.num .fp32 (rHw : ExtReal ℝ), hHw,
          Or.inr (Or.inr ⟨eOut, rfl, Real.log xE, rHw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
            hLoBnd, hHiBnd, hErrBnd⟩)⟩

/-- Decidable check for `rule_shift_infFma_posMul`: `ffma.ftz(m, scale, c)` where `m` is exact
(`ShiftInfHolds`, `posInf = false`, `rel = 0, abs = 0`), `scale` has strictly positive normal
exact and hardware lower bounds (`2^-126 ≤ eS.lo` and `2^-126 ≤ (1 - eS.rel) * eS.lo - eS.abs`),
and `c` is `ShiftInfHolds` (`posInf = false`). -/
def checkInfFmaPosMul (ftz : Bool) (ieM : InfDyEst) (eS : DyEst) (ieC out : InfDyEst) : Bool :=
  let sHwLo := ((Dy.one.sub eS.rel).mul eS.lo).sub eS.abs
  !ieM.posInf && !ieC.posInf && !out.posInf && out.nonnegB &&
  (!(ieM.negInf || ieC.negInf) || out.negInf) &&
  eS.valid && eS.rel.le Dy.one && (Dy.pow2 (-126)).le eS.lo && (Dy.pow2 (-126)).le sHwLo &&
  match ieM.fin, ieC.fin, out.fin with
  | some eM, some eC, some eOut =>
    let errC := (eC.rel.mul eC.size).add eC.abs
    let errS := (eS.rel.mul eS.hi).add eS.abs
    let sHiHw := eS.hi.add errS
    let inAbs := (errC.add (eM.size.mul errS)).add ((sHiHw.add Dy.one).mul (Dy.pow2 (-126)))
    let relReq := Dy.pow2 (-24)
    let absReq := ((Dy.one.add relReq).mul inAbs).add (Dy.pow2 (-125))
    let loReq := (eM.lo.mul eS.hi).min (eM.lo.mul eS.lo) |>.add eC.lo
    let hiReq := (eM.hi.mul eS.hi).max (eM.hi.mul eS.lo) |>.add eC.hi
    let maxVal := ((eM.size.mul eS.hi).add eC.size).add inAbs
    eM.valid && eM.rel.m == 0 && eM.abs.m == 0 && eC.valid && eOut.valid &&
    maxVal.le (Dy.pow2 24) &&
    relReq.le eOut.rel && absReq.le eOut.abs &&
    eOut.lo.le loReq && hiReq.le eOut.hi
  | none, _, _ | _, none, _ => true
  | some _, some _, none => false

/-- Rule: `ffma.ftz(m, scale, c)` under shift-reading where `m` is exact `ShiftInfHolds` (`posInf = false`),
`scale` is `ShiftDyHolds` with positive normal exact and hardware lower bounds (`≥ 2^-126`),
and `c` is `ShiftInfHolds` (`posInf = false`).
Handles both FA-2 (`scale_softmax`) and FA-3 (`mul.f32(softmax_scale_log2, ln2)`). -/
theorem rule_shift_infFma_posMul {sites : List Nat} {ftz : Bool}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mTerm sTerm cTerm : SymTerm} {ieM ieC out : InfDyEst} {eS : DyEst}
    (hnm : readsMath (.app3 (.ffma { ftz := ftz } .f32) mTerm sTerm cTerm) = false)
    (hchk : checkInfFmaPosMul ftz ieM eS ieC out = true)
    (hM : ShiftInfHolds sites ieM unspecified envS envHw M0 .fp32 mTerm)
    (hS : ShiftDyHolds sites eS unspecified envS envHw M0 .fp32 sTerm)
    (hC : ShiftInfHolds sites ieC unspecified envS envHw M0 .fp32 cTerm) :
    ShiftInfHolds sites out unspecified envS envHw M0 .fp32
      (.app3 (.ffma { ftz := ftz } .f32) mTerm sTerm cTerm) := by
  simp only [checkInfFmaPosMul, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoPosM, hNoPosC⟩, hNoPosO⟩, hOutNn⟩, hNegImp⟩, hSValid⟩, hSRel1⟩, hSLo⟩, hSHwLo⟩, hFinChk⟩ := hchk
  have hOutNn' : ∀ e, out.fin = some e → (0 : ℝ) ≤ e.rel.toField ∧ (0 : ℝ) ≤ e.abs.toField := by
    intro e he
    simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hOutNn
    exact ⟨Dy.nonneg_sound hOutNn.1, Dy.nonneg_sound hOutNn.2⟩
  refine ⟨hOutNn', fun vE hvE => ?_⟩
  obtain ⟨vm, vs, vc, hvm, hvs, hvc, hf⟩ := shiftVal_ffma_some hnm hvE
  obtain ⟨vmH, hmHw, hMcase⟩ := hM.2 vm hvm
  obtain ⟨s, sH, vsH, hsHw, hofSE, hofSH, hsLo, hsHi, hsErr⟩ := hS.2.2 vs hvs
  obtain ⟨vcH, hcHw, hCcase⟩ := hC.2 vc hvc
  have hsGeMin : (2 : ℝ) ^ (-126 : ℤ) ≤ s :=
    le_trans (by simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hSLo) hsLo
  have hsPos : 0 < s := lt_of_lt_of_le (zpow_pos (by norm_num) _) hsGeMin
  have hSRel0 : (0 : ℝ) ≤ eS.rel.toField := hS.1
  have hSAbs0 : (0 : ℝ) ≤ eS.abs.toField := hS.2.1
  have hOneSubRel0 : (0 : ℝ) ≤ 1 - eS.rel.toField := by
    have h1 := Dy.le_sound (𝕜 := ℝ) hSRel1
    simp only [Dy.toField_one] at h1
    linarith
  have hsHGeMin : (2 : ℝ) ^ (-126 : ℤ) ≤ sH := by
    rw [abs_of_pos hsPos] at hsErr
    have h1 := (abs_le.mp hsErr).1
    have h2 := mul_le_mul_of_nonneg_left hsLo hOneSubRel0
    have h3 := Dy.le_sound (𝕜 := ℝ) hSHwLo
    simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2] at h3
    linarith
  have hsHPos : 0 < sH := lt_of_lt_of_le (zpow_pos (by norm_num) _) hsHGeMin
  have hFlS_val : flushVal .fp32 ftz sH = sH := by
    unfold flushVal
    rw [if_neg (by rintro ⟨_, h⟩; rw [abs_of_pos hsHPos, show FloatFormat.fp32.emin = -126 by decide] at h; linarith)]
  have hFlS_ext : FP.flushIn .f32 { ftz := ftz } (sH : ExtReal ℝ) = (sH : ExtReal ℝ) := by
    rw [flushIn_coe, show FTy.f32.fmt = FloatFormat.fp32 from rfl, hFlS_val]
  rcases hMcase with ⟨hNegM, hofME, hofMH⟩ | ⟨hPosM, _, _⟩ | ⟨eM, heMFin, xM, xMH, hofME, hofMH, hxMLo, hxMHi, hxMErr⟩
  · -- `m = ⊥`: `⊥ * s + c = ⊥` (since `s > 0, sH > 0` and `c ≠ ⊤`)!
    have hNegO : out.negInf = true := hNegImp.resolve_left (by simp [hNegM])
    rcases hCcase with ⟨_, hofCE, hofCH⟩ | ⟨hPosC, _, _⟩ | ⟨_, _, xC, xCH, hofCE, hofCH, _, _, _⟩
    · rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 vm vs vc, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofME, elem_of_ofVal (ty := .f32) rfl hofSE,
        elem_of_ofVal (ty := .f32) rfl hofCE, Option.bind_some, Option.bind_some, Option.bind_some] at hf
      simp [FP.fma, FP.mul, FP.add, hsPos, hsPos.ne', not_lt_of_gt hsPos, FP.inf] at hf; subst hf
      have hHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32) mTerm sTerm cTerm).hwVal unspecified envHw M0 =
          some (.num .fp32 (⊥ : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal; rw [hmHw, hsHw, hcHw]
        simp only [Option.bind_eq_bind, Option.bind_some]; apply fn3_hwEvalWithInf_of_some
        simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofMH,
          elem_of_ofVal (ty := .f32) rfl hofSH, elem_of_ofVal (ty := .f32) rfl hofCH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, ↓reduceIte]
        rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hFlS_ext]
        simp [FP.fma, FP.mul, FP.add, hsHPos, hsHPos.ne', not_lt_of_gt hsHPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
      exact ⟨.num .fp32 ⊥, hHw, Or.inl ⟨hNegO, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
    · rw [hNoPosC] at hPosC; cases hPosC
    · rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 vm vs vc, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofME, elem_of_ofVal (ty := .f32) rfl hofSE,
        elem_of_ofVal (ty := .f32) rfl hofCE, Option.bind_some, Option.bind_some, Option.bind_some] at hf
      simp [FP.fma, FP.mul, FP.add, hsPos, hsPos.ne', not_lt_of_gt hsPos, FP.inf] at hf; subst hf
      have hHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32) mTerm sTerm cTerm).hwVal unspecified envHw M0 =
          some (.num .fp32 (⊥ : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal; rw [hmHw, hsHw, hcHw]
        simp only [Option.bind_eq_bind, Option.bind_some]; apply fn3_hwEvalWithInf_of_some
        simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofMH,
          elem_of_ofVal (ty := .f32) rfl hofSH, elem_of_ofVal (ty := .f32) rfl hofCH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, ↓reduceIte, flushIn_coe]
        rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, show FTy.f32.fmt = FloatFormat.fp32 from rfl, hFlS_val]
        simp [FP.fma, FP.mul, FP.add, hsHPos, hsHPos.ne', not_lt_of_gt hsHPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
      exact ⟨.num .fp32 ⊥, hHw, Or.inl ⟨hNegO, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
  · rw [hNoPosM] at hPosM; cases hPosM
  · rcases hCcase with ⟨hNegC, hofCE, hofCH⟩ | ⟨hPosC, _, _⟩ | ⟨eC, heCFin, xC, xCH, hofCE, hofCH, hxCLo, hxCHi, hxCErr⟩
    · -- `m` finite, `c = ⊥`: `m * s + ⊥ = ⊥` in BOTH readings!
      have hNegO : out.negInf = true := hNegImp.resolve_left (by simp [hNegC])
      rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 vm vs vc, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofME, elem_of_ofVal (ty := .f32) rfl hofSE,
        elem_of_ofVal (ty := .f32) rfl hofCE, Option.bind_some, Option.bind_some, Option.bind_some] at hf
      simp [FP.fma, FP.mul, FP.add] at hf; subst hf
      have hHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32) mTerm sTerm cTerm).hwVal unspecified envHw M0 =
          some (.num .fp32 (⊥ : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal; rw [hmHw, hsHw, hcHw]
        simp only [Option.bind_eq_bind, Option.bind_some]; apply fn3_hwEvalWithInf_of_some
        simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofMH,
          elem_of_ofVal (ty := .f32) rfl hofSH, elem_of_ofVal (ty := .f32) rfl hofCH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, ↓reduceIte, flushIn_coe]
        rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl]
        simp [FP.fma, FP.mul, FP.add, hwFit, FP.fit, roundBy, FTy.fmt]
      exact ⟨.num .fp32 ⊥, hHw, Or.inl ⟨hNegO, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
    · rw [hNoPosC] at hPosC; cases hPosC
    · -- Both `m` and `c` finite!
      cases hOFin : out.fin with
      | none => rw [heMFin, heCFin, hOFin] at hFinChk; simp at hFinChk
      | some eOut =>
        rw [heMFin, heCFin, hOFin] at hFinChk
        simp only [Bool.and_eq_true, beq_iff_eq] at hFinChk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hMRel0⟩, hMAbs0⟩, hCValid⟩, _⟩, hMax24⟩, hRelLe⟩, hAbsLe⟩, hLoLe⟩, hHiLe⟩ := hFinChk
        have hmRelZ : (eM.rel.toField : ℝ) = 0 := by simp [Dy.toField, hMRel0]
        have hmAbsZ : (eM.abs.toField : ℝ) = 0 := by simp [Dy.toField, hMAbs0]
        rw [hmRelZ, hmAbsZ, zero_mul, add_zero] at hxMErr
        have hxMEq : xMH = xM := by have := abs_nonpos_iff.mp hxMErr; linarith
        rw [hxMEq] at hofMH
        have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
          unfold flushVal; have hemin : FloatFormat.fp32.emin = -126 := by decide
          rw [hemin]; split_ifs with h
          · rw [zero_sub, abs_neg]; exact h.2.le
          · rw [sub_self, abs_zero]; positivity
        have hCRel0 : (0 : ℝ) ≤ eC.rel.toField := (hC.1 eC heCFin).1
        have hCAbs0 : (0 : ℝ) ≤ eC.abs.toField := (hC.1 eC heCFin).2
        set errC : ℝ := eC.rel.toField * eC.size.toField + eC.abs.toField
        set errS : ℝ := eS.rel.toField * eS.hi.toField + eS.abs.toField
        set sHiHw : ℝ := eS.hi.toField + errS
        set inAbs : ℝ := errC + eM.size.toField * errS + (sHiHw + 1) * (2 : ℝ) ^ (-126 : ℤ)
        have hxCErr2 : |xCH - xC| ≤ errC := by
          have := mul_le_mul_of_nonneg_left (DyEst.abs_le_size hxCLo hxCHi) hCRel0
          dsimp only [errC]; linarith
        have hsErr2 : |sH - s| ≤ errS := by
          rw [abs_of_pos hsPos] at hsErr
          have := mul_le_mul_of_nonneg_left hsHi hSRel0
          dsimp only [errS]; linarith
        have hsHHi : sH ≤ sHiHw := by
          have := (abs_le.mp hsErr2).2
          dsimp only [sHiHw]; linarith
        have hErrS0 : (0 : ℝ) ≤ errS := by
          dsimp only [errS]; have : (0 : ℝ) ≤ eS.hi.toField := le_trans hsPos.le hsHi; positivity
        set fmaIn : ℝ := flushVal .fp32 ftz xM * sH + flushVal .fp32 ftz xCH
        have hfmaInDiff : |fmaIn - (xM * s + xC)| ≤ inAbs := by
          have heq : fmaIn - (xM * s + xC) = (flushVal .fp32 ftz xM - xM) * sH + xM * (sH - s) +
              ((flushVal .fp32 ftz xCH - xCH) + (xCH - xC)) := by simp [fmaIn]; ring
          rw [heq]
          have ht1 := abs_add_le ((flushVal .fp32 ftz xM - xM) * sH + xM * (sH - s)) ((flushVal .fp32 ftz xCH - xCH) + (xCH - xC))
          have ht1a := abs_add_le ((flushVal .fp32 ftz xM - xM) * sH) (xM * (sH - s))
          have ht2 := abs_add_le (flushVal .fp32 ftz xCH - xCH) (xCH - xC)
          rw [abs_mul, abs_of_pos hsHPos] at ht1a
          rw [abs_mul] at ht1a
          have hm1 : |flushVal .fp32 ftz xM - xM| * sH ≤ (2 : ℝ) ^ (-126 : ℤ) * sHiHw :=
            mul_le_mul (hflBound xM) hsHHi hsHPos.le (by positivity)
          have hmS : |xM| * |sH - s| ≤ eM.size.toField * errS :=
            mul_le_mul (DyEst.abs_le_size hxMLo hxMHi) hsErr2 (abs_nonneg _)
              (by unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _))
          have hflC := hflBound xCH
          dsimp only [inAbs]; linarith only [ht1, ht1a, ht2, hm1, hmS, hflC, hxCErr2]
        have hfmaInMax : |fmaIn| ≤ FloatFormat.fp32.maxFinite := by
          have h1 := abs_sub_abs_le_abs_sub fmaIn (xM * s + xC)
          have h2 := abs_add_le (xM * s) xC
          rw [abs_mul, abs_of_pos hsPos] at h2
          have h3 : |xM| * s ≤ eM.size.toField * eS.hi.toField :=
            mul_le_mul (DyEst.abs_le_size hxMLo hxMHi) hsHi hsPos.le (by unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _))
          have h4 : |xC| ≤ eC.size.toField := DyEst.abs_le_size hxCLo hxCHi
          have h5 := Dy.le_sound (𝕜 := ℝ) hMax24
          simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2] at h5
          have hmaxF := two_zpow_le_fp32_maxFinite (kPow := 24) (by decide)
          have hStep : |fmaIn| ≤ eM.size.toField * eS.hi.toField + eC.size.toField + inAbs := by
            have hA : |xM * s + xC| ≤ eM.size.toField * eS.hi.toField + eC.size.toField :=
              h2.trans (add_le_add h3 h4)
            linarith only [h1, hfmaInDiff, hA]
          have h5' : eM.size.toField * eS.hi.toField + eC.size.toField + inAbs ≤ (2 : ℝ) ^ (24 : ℤ) := by
            dsimp only [inAbs, sHiHw, errS, errC]; exact h5
          exact (hStep.trans h5').trans hmaxF
        obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 ftz hfmaInMax
        have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrHw hfmaInMax
        have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by
          simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
        have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-125 : ℤ) := by
          have hemin : FloatFormat.fp32.emin = -126 := by decide
          have hp : FloatFormat.fp32.p = 24 := by decide
          simp only [fitEta, roundEta, hemin, hp]; split_ifs <;> norm_num
        rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
        rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 vm vs vc, exactLanes_scalar _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofME, elem_of_ofVal (ty := .f32) rfl hofSE,
          elem_of_ofVal (ty := .f32) rfl hofCE, Option.bind_some, Option.bind_some, Option.bind_some] at hf
        simp only [FP.fma, FP.mul, FP.add, Option.bind_some, Option.map_some, Option.some.injEq] at hf; subst hf
        have hHw : (SymTerm.app3 (.ffma { ftz := ftz } .f32) mTerm sTerm cTerm).hwVal unspecified envHw M0 =
            some (.num .fp32 (rHw : ExtReal ℝ)) := by
          conv_lhs => unfold SymTerm.hwVal; rw [hmHw, hsHw, hcHw]
          simp only [Option.bind_eq_bind, Option.bind_some]; apply fn3_hwEvalWithInf_of_some
          simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofMH,
            elem_of_ofVal (ty := .f32) rfl hofSH, elem_of_ofVal (ty := .f32) rfl hofCH,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, ↓reduceIte, flushIn_coe]
          simp only [FP.fma, FP.mul, FP.add, Option.bind_some, show FTy.f32.fmt = FloatFormat.fp32 from rfl, hFlS_val]
          rw [show flushVal .fp32 ftz xM * sH + flushVal .fp32 ftz xCH = fmaIn from rfl, hrHw]; rfl
        have hLoBnd : eOut.lo.toField ≤ xM * s + xC := by
          have h1 := Dy.le_sound (𝕜 := ℝ) hLoLe
          simp only [Dy.toField_add, Dy.toField_min, Dy.toField_mul] at h1
          have hms : min (eM.lo.toField * eS.hi.toField) (eM.lo.toField * eS.lo.toField) ≤ xM * s := by
            have ha := mul_le_mul_of_nonneg_right hxMLo hsPos.le
            rcases le_total (0 : ℝ) eM.lo.toField with h0 | h0
            · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hsLo h0).trans ha)
            · exact (min_le_left _ _).trans ((mul_le_mul_of_nonpos_left hsHi h0).trans ha)
          linarith
        have hHiBnd : xM * s + xC ≤ eOut.hi.toField := by
          have h1 := Dy.le_sound (𝕜 := ℝ) hHiLe
          simp only [Dy.toField_add, Dy.toField_max, Dy.toField_mul] at h1
          have hms : xM * s ≤ max (eM.hi.toField * eS.hi.toField) (eM.hi.toField * eS.lo.toField) := by
            have ha := mul_le_mul_of_nonneg_right hxMHi hsPos.le
            rcases le_total (0 : ℝ) eM.hi.toField with h0 | h0
            · exact ha.trans ((mul_le_mul_of_nonneg_left hsHi h0).trans (le_max_left _ _))
            · exact ha.trans ((mul_le_mul_of_nonpos_left hsLo h0).trans (le_max_right _ _))
          linarith
        have hFinalErr : |rHw - (xM * s + xC)| ≤ eOut.rel.toField * |xM * s + xC| + eOut.abs.toField := by
          have htri := abs_sub_le rHw fmaIn (xM * s + xC)
          have hfAbs : |fmaIn| ≤ |xM * s + xC| + |fmaIn - (xM * s + xC)| := by
            have := abs_sub_abs_le_abs_sub fmaIn (xM * s + xC); linarith
          have hm1 := mul_le_mul_of_nonneg_left hfAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
          have hm2 := mul_le_mul_of_nonneg_left hfmaInDiff (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-24 : ℤ))
          have hRel' : (2 : ℝ) ^ (-24 : ℤ) ≤ eOut.rel.toField := by simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hRelLe
          have hmR := mul_le_mul_of_nonneg_right hRel' (abs_nonneg (xM * s + xC))
          have hAbs' := Dy.le_sound (𝕜 := ℝ) hAbsLe
          simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2] at hAbs'
          dsimp only [inAbs, sHiHw, errS, errC] at hm2
          linarith only [htri, hrRound, hm1, hm2, hfitEtaLe, hmR, hAbs']
        exact ⟨.num .fp32 (rHw : ExtReal ℝ), hHw,
          Or.inr (Or.inr ⟨eOut, rfl, xM * s + xC, rHw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
            hLoBnd, hHiBnd, hFinalErr⟩)⟩

/-- Decidable check for `rule_shift_zeroLg2`: tight bound on `lg2.approx[ftzLg](assumed s x)`
using `1 / ln(2) ≤ 14427 / 10000`. -/
def checkZeroLg2 (cL : ℚ) (eX : DyEst) (out : InfDyEst) (Smax logSmax cLog : Dy) : Bool :=
  let εS := eX.rel.add ((Dy.ofInt 2).mul eX.abs)
  let invLn2Hi : Dy := (Dy.ofInt 14427).mul (Dy.pow2 (-13)) -- wait: use exact rational via integer check below
  -- Actually keep `invLn2Hi = 14774 * 2^-13` (1.803? no: 14427/10000 ≤ 11819 * 2^-13 = 1.442749!)
  let invLn2 : Dy := (Dy.ofInt 11819).mul (Dy.pow2 (-13))
  let absReq := (invLn2.mul (cLog.add ((Dy.pow2 (-22)).mul logSmax))).add (Dy.pow2 (-125))
  let hiReq := invLn2.mul logSmax
  decide ((cL.den : ℤ) ≤ 2 * cL.num) &&
  !out.posInf && out.negInf && out.nonnegB &&
  eX.valid && (Dy.ofInt 2).le Smax && eX.hi.le Smax &&
  Dy.one.le logSmax && logSmax.le (Dy.pow2 10) &&
  εS.le (Dy.pow2 (-2)) && cLog.nonneg && εS.le (cLog.mul (Dy.one.sub εS)) &&
  match out.fin with
  | none => false
  | some eOut =>
    eOut.valid && absReq.le eOut.abs && eOut.lo.le (Dy.ofInt (-1)) && hiReq.le eOut.hi

/-- Rule: standalone `lg2.approx[ftzLg].f32(assumed s x)` where `(s, cL, x) ∈ S.zeroOrAtLeastSites` (`cL ≥ 1/2`).
Exact value is `log(x) / log(2)` (`-∞` when `x = 0`). Uses `1 / ln(2) ≤ 11819 * 2^-13 = 1.442749`. -/
theorem rule_shift_zeroLg2 {S : KernelNumericsSummary} {ftzLg : Bool}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hZ : S.ZeroOrAtLeastShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {s : Nat} {cL : ℚ} {x : SymTerm} {eX : DyEst} {out : InfDyEst} {Smax logSmax cLog : Dy}
    (hmem : (s, cL, x) ∈ S.zeroOrAtLeastSites)
    (hLogSmax : Real.log ((5 / 4 : ℝ) * Smax.toField) ≤ logSmax.toField)
    (hchk : checkZeroLg2 cL eX out Smax logSmax cLog = true)
    (hX : ShiftDyHolds S.shiftSites eX unspecified envS envHw M0 .fp32 (.app1 (.assumed s) x)) :
    ShiftInfHolds S.shiftSites out unspecified envS envHw M0 .fp32
      (.app1 (.fun1 .lg2 { ftz := ftzLg, approx := true } .f32) (.app1 (.assumed s) x)) := by
  simp only [checkZeroLg2, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcHalf, hNoPosO⟩, hOutNeg⟩, hOutNn⟩, hEXValid⟩, hSmax2⟩, hXHi⟩, hLog1⟩, hLog10⟩, hεLe⟩, hcLog0⟩, hcLogChk⟩, hFinChk⟩ := hchk
  have hOutNn' : ∀ e, out.fin = some e → (0 : ℝ) ≤ e.rel.toField ∧ (0 : ℝ) ≤ e.abs.toField := by
    intro e he
    simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hOutNn
    exact ⟨Dy.nonneg_sound hOutNn.1, Dy.nonneg_sound hOutNn.2⟩
  refine ⟨hOutNn', fun vE hvE => ?_⟩
  obtain ⟨vL, hvL, hfLg⟩ := shiftVal_app1_some rfl rfl hvE
  obtain ⟨xE, xH, vLH, hvLH, hofLE, hofLH, hxLo, hxHi, hxErr⟩ := hX.2.2 vL hvL
  have hZpt := hZ s cL x hmem envS envHw hagS hagH hsh hth vL vLH xE xH hvL hvLH hofLE hofLH
  have hcHalfR : (1 / 2 : ℝ) ≤ (cL : ℝ) := half_le_rat_of_int hcHalf
  rcases hZpt with ⟨rfl, rfl⟩ | ⟨hxELo, hxHLo⟩
  · rw [evalVal_fun1_exact M0 .lg2 { ftz := ftzLg, approx := true } .f32 vL,
      exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some] at hfLg
    simp only [FP.un, lt_irrefl, ↓reduceIte, Option.map_some, Option.some.injEq] at hfLg; subst hfLg
    have hLgHw : (SymTerm.app1 (.fun1 .lg2 { ftz := ftzLg, approx := true } .f32) (.app1 (.assumed s) x)).hwVal
        unspecified envHw M0 = some (.num .fp32 (⊥ : ExtReal ℝ)) := by
      conv_lhs => unfold SymTerm.hwVal; rw [hvLH]; simp only [Option.bind_eq_bind, Option.bind_some]
      apply fn1_hwEvalWithInf_of_some
      simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
        elem_of_ofVal (ty := .f32) rfl hofLH, Option.bind_eq_bind, Option.bind_some]
      have hfl0 : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftzLg, approx := true } ((0 : ℝ) : ExtReal ℝ) =
          ((0 : ℝ) : ExtReal ℝ) := by unfold FP.flushIn; simp only [ExtReal.toReal?_coe, abs_zero]; split_ifs <;> rfl
      rw [hfl0]; simp [FP.un, approxLane, FP.fit, Option.bind_eq_bind, FTy.fmt]
    exact ⟨.num .fp32 ⊥, hLgHw, Or.inl ⟨hOutNeg, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
  · cases hOFin : out.fin with
    | none => rw [hOFin] at hFinChk; simp at hFinChk
    | some eOut =>
      rw [hOFin] at hFinChk
      simp only [Bool.and_eq_true] at hFinChk
      obtain ⟨⟨⟨hOValid, hAbsLe⟩, hLoLe⟩, hHiLe⟩ := hFinChk
      have hxEHalf : (1 / 2 : ℝ) ≤ xE := hcHalfR.trans hxELo
      have hxEPos : 0 < xE := by linarith
      have hxHHalf : (1 / 2 : ℝ) ≤ xH := hcHalfR.trans hxHLo
      have hxHPos : 0 < xH := by linarith
      have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
      have hInvLn2Le : (1 : ℝ) / Real.log 2 ≤ (11819 : ℝ) * (2 : ℝ) ^ (-13 : ℤ) := by
        rw [div_le_iff₀ hlog2Pos]
        have hgt := ln2_gt
        have hmul := mul_le_mul_of_nonneg_left hgt.le (by norm_num : (0 : ℝ) ≤ (11819 : ℝ) * (2 : ℝ) ^ (-13 : ℤ))
        have hnum : (1 : ℝ) ≤ (11819 : ℝ) * (2 : ℝ) ^ (-13 : ℤ) * (6931471803 / 10000000000 : ℝ) := by norm_num
        exact hnum.trans hmul
      rw [evalVal_fun1_exact M0 .lg2 { ftz := ftzLg, approx := true } .f32 vL,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some] at hfLg
      simp only [FP.un, hxEPos, ↓reduceIte, Option.map_some, Option.some.injEq] at hfLg
      rw [show Spec.Transcendental.log xE / Spec.Transcendental.log 2 = Real.log xE / Real.log 2 from rfl] at hfLg
      subst hfLg
      set εS : ℝ := eX.rel.toField + 2 * eX.abs.toField
      have hε0 : 0 ≤ εS := add_nonneg hX.1 (by linarith [hX.2.1])
      have hεLt : εS ≤ 1 / 4 := by
        have := Dy.le_sound (𝕜 := ℝ) hεLe
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2] at this
        norm_num at this ⊢; dsimp only [εS]; linarith
      have hcLog0' : (0 : ℝ) ≤ cLog.toField := Dy.nonneg_sound hcLog0
      have hcLog' : εS ≤ cLog.toField * (1 - εS) := by
        have := Dy.le_sound (𝕜 := ℝ) hcLogChk
        simp only [Dy.toField_add, Dy.toField_sub, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Int.cast_ofNat] at this
        dsimp only [εS]; linarith
      have hSdiff : |xH - xE| ≤ εS * xE := by
        rw [abs_of_pos hxEPos] at hxErr
        have : eX.abs.toField ≤ (2 * eX.abs.toField) * xE := by nlinarith [hX.2.1]
        dsimp only [εS]; linarith
      have hLog1' : (1 : ℝ) ≤ logSmax.toField := by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hLog1
      have hLog10' : logSmax.toField ≤ (2 : ℝ) ^ (10 : ℕ) := by
        simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hLog10
      have hSmax2' : (2 : ℝ) ≤ Smax.toField := by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hSmax2
      have hShwLo : (3 / 8 : ℝ) ≤ xH := by have := (abs_le.mp hSdiff).1; nlinarith
      have hShwHi : xH ≤ (5 / 4 : ℝ) * Smax.toField := by
        have := (abs_le.mp hSdiff).2; have := hxHi.trans (Dy.le_sound hXHi); nlinarith
      have hLogDiff : |Real.log xH - Real.log xE| ≤ cLog.toField := by
        have h1 : Real.log xH - Real.log xE ≤ εS := by
          rw [← Real.log_div hxHPos.ne' hxEPos.ne']
          have hle := Real.log_le_sub_one_of_pos (div_pos hxHPos hxEPos)
          have hdiv : xH / xE - 1 ≤ εS := by
            rw [sub_le_iff_le_add, div_le_iff₀ hxEPos]; have := (abs_le.mp hSdiff).2; linarith
          linarith
        have hεLeC : εS ≤ cLog.toField := by nlinarith
        have h2 : Real.log xE - Real.log xH ≤ cLog.toField := by
          rw [← Real.log_div hxEPos.ne' hxHPos.ne']
          have hle := Real.log_le_sub_one_of_pos (div_pos hxEPos hxHPos)
          have hShwGe : (1 - εS) * xE ≤ xH := by have := (abs_le.mp hSdiff).1; linarith
          have hdiv : xE / xH - 1 ≤ cLog.toField := by
            rw [div_sub_one hxHPos.ne', div_le_iff₀ hxHPos]
            have hSsub : xE - xH ≤ εS * xE := by have := (abs_le.mp hSdiff).1; linarith
            have hm1 : cLog.toField * ((1 - εS) * xE) ≤ cLog.toField * xH := mul_le_mul_of_nonneg_left hShwGe hcLog0'
            have hm2 : εS * xE ≤ cLog.toField * (1 - εS) * xE := mul_le_mul_of_nonneg_right hcLog' hxEPos.le
            linarith
          linarith
        rw [abs_le]; constructor <;> linarith
      have hLogShwAbs : |Real.log xH| ≤ logSmax.toField := by
        rw [abs_le]; constructor
        · have h1 : Real.log (3 / 8) ≤ Real.log xH := Real.log_le_log (by norm_num) hShwLo
          have h2 : -(1 : ℝ) ≤ Real.log (3 / 8) := by
            have hle : Real.exp (-1) ≤ (3 / 8 : ℝ) := by
              rw [Real.exp_neg]
              have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
              rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num at hgt ⊢; linarith
            rw [← Real.log_exp (-1)]; exact Real.log_le_log (Real.exp_pos _) hle
          linarith
        · exact (Real.log_le_log hxHPos hShwHi).trans hLogSmax
      set lgExH : ℝ := Real.log xH / Real.log 2
      set yLg : ℝ := unspecified.approx1 .lg2 { ftz := ftzLg, approx := true } .f32 xH
      have hLgIsa : approxStated .lg2 .f32 xH lgExH yLg :=
        hisa.1 .lg2 { ftz := ftzLg, approx := true } .f32 xH lgExH (by simp [FP.un, hxHPos, lgExH, Spec.log])
      have hLgErr : |yLg - lgExH| ≤ (2 : ℝ) ^ (-22 : ℤ) * (logSmax.toField / Real.log 2) := by
        by_cases hmid : 1 / 2 < xH ∧ xH < 2
        · have h1 := hLgIsa.1 hmid
          have h2 : (1 : ℝ) ≤ logSmax.toField / Real.log 2 := by rw [le_div_iff₀ hlog2Pos]; have := ln2_lt; linarith
          exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
        · have h1 := hLgIsa.2 hxHPos hmid
          have h2 : |lgExH| ≤ logSmax.toField / Real.log 2 := by
            simp only [lgExH, abs_div, abs_of_pos hlog2Pos]; exact div_le_div_of_nonneg_right hLogShwAbs hlog2Pos.le
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hyLgAbs : |yLg| ≤ 2 * logSmax.toField := by
        have h1 := abs_sub_abs_le_abs_sub yLg lgExH
        have h2 : |lgExH| ≤ logSmax.toField / Real.log 2 := by
          simp only [lgExH, abs_div, abs_of_pos hlog2Pos]; exact div_le_div_of_nonneg_right hLogShwAbs hlog2Pos.le
        have h3 : logSmax.toField / Real.log 2 ≤ (3 / 2 : ℝ) * logSmax.toField := by
          rw [div_le_iff₀ hlog2Pos]; have := ln2_gt; nlinarith
        norm_num at hLgErr ⊢; linarith
      have hyLgMax : |yLg| ≤ FloatFormat.fp32.maxFinite := by
        have hmaxF : (2 : ℝ) ^ (24 : ℤ) ≤ FloatFormat.fp32.maxFinite := by
          norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.bias]
        linarith
      have hfitEq : FP.fit .f32 { ftz := ftzLg, approx := true } (yLg : ExtReal ℝ) =
          FP.fit .f32 { ftz := ftzLg } (yLg : ExtReal ℝ) :=
        congrFun (fit_eq_ftz_nearest (𝕜 := ℝ) .f32 (m := { ftz := ftzLg, approx := true }) (Or.inl rfl)) _
      obtain ⟨lgHw, hlgHw0⟩ := fit_some_of_abs_le .f32 ftzLg hyLgMax
      have hlgHw : FP.fit .f32 { ftz := ftzLg, approx := true } (yLg : ExtReal ℝ) = some (lgHw : ExtReal ℝ) := by
        rw [hfitEq]; exact hlgHw0
      have hlgFitErr : |lgHw - yLg| ≤ (2 : ℝ) ^ (-125 : ℤ) := by
        have h1 := fit_exact_le .f32 ftzLg hyLgMax hlgHw0
        have h2 : ((Dy.flushEta .fp32 ftzLg).toField : ℝ) ≤ (2 : ℝ) ^ (-125 : ℤ) := by
          rw [Dy.flushEta_toField]
          have hemin : FloatFormat.fp32.emin = -126 := by decide
          have hp : FloatFormat.fp32.p = 24 := by decide
          rw [hemin, hp]; split_ifs <;> norm_num
        exact h1.trans h2
      have hflX : flushVal .fp32 ftzLg xH = xH := by
        unfold flushVal
        have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |xH| := by
          rw [abs_of_pos hxHPos]; norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias]; linarith
        split_ifs with h <;> first | linarith | rfl
      have hLgHwVal : (SymTerm.app1 (.fun1 .lg2 { ftz := ftzLg, approx := true } .f32) (.app1 (.assumed s) x)).hwVal
          unspecified envHw M0 = some (.num .fp32 (lgHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal; rw [hvLH]; simp only [Option.bind_eq_bind, Option.bind_some]
        apply fn1_hwEvalWithInf_of_some
        simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
          elem_of_ofVal (ty := .f32) rfl hofLH, Option.bind_eq_bind, Option.bind_some, flushIn_coe,
          show FTy.f32.fmt = FloatFormat.fp32 from rfl, hflX, FP.un, hxHPos, ↓reduceIte,
          Option.pure_def, approxLane, ExtReal.toReal?_coe]
        rw [show unspecified.approx1 .lg2 { ftz := ftzLg, approx := true } .f32 xH = yLg from rfl, hlgHw]; rfl
      have hLoBnd : eOut.lo.toField ≤ Real.log xE / Real.log 2 := by
        have h1 : Real.log (1 / 2) ≤ Real.log xE := Real.log_le_log (by norm_num) hxEHalf
        rw [one_div, Real.log_inv] at h1
        have h2 : (-1 : ℝ) ≤ Real.log xE / Real.log 2 := by
          rw [le_div_iff₀ hlog2Pos]; linarith
        have h3 : (eOut.lo.toField : ℝ) ≤ -1 := by simpa [Dy.toField_ofInt] using Dy.le_sound (𝕜 := ℝ) hLoLe
        linarith
      have hHiBnd : Real.log xE / Real.log 2 ≤ eOut.hi.toField := by
        have h1 : Real.log xE ≤ logSmax.toField :=
          (Real.log_le_log hxEPos (by have := hxHi.trans (Dy.le_sound hXHi); linarith)).trans hLogSmax
        have h2 : Real.log xE / Real.log 2 ≤ logSmax.toField * (1 / Real.log 2) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right h1 hlog2Pos.le
        have h3 : logSmax.toField * (1 / Real.log 2) ≤ ((11819 : ℝ) * (2 : ℝ) ^ (-13 : ℤ)) * logSmax.toField := by
          have := mul_le_mul_of_nonneg_left hInvLn2Le (by linarith : (0 : ℝ) ≤ logSmax.toField); linarith
        have h4 : ((11819 : ℝ) * (2 : ℝ) ^ (-13 : ℤ)) * logSmax.toField ≤ eOut.hi.toField := by
          have := Dy.le_sound (𝕜 := ℝ) hHiLe
          simpa [Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_ofNat] using this
        exact (h2.trans h3).trans h4
      have hErrBnd : |lgHw - Real.log xE / Real.log 2| ≤ eOut.rel.toField * |Real.log xE / Real.log 2| + eOut.abs.toField := by
        have hDiff1 : |lgExH - Real.log xE / Real.log 2| ≤ cLog.toField * (1 / Real.log 2) := by
          dsimp only [lgExH]; rw [← sub_div, abs_div, abs_of_pos hlog2Pos, mul_one_div]
          exact div_le_div_of_nonneg_right hLogDiff hlog2Pos.le
        have htri1 := abs_sub_le lgHw yLg (Real.log xE / Real.log 2)
        have htri2 := abs_sub_le yLg lgExH (Real.log xE / Real.log 2)
        have hSum : (cLog.toField + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField) * (1 / Real.log 2) ≤
            ((11819 : ℝ) * (2 : ℝ) ^ (-13 : ℤ)) * (cLog.toField + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField) := by
          have := mul_le_mul_of_nonneg_left hInvLn2Le (by positivity : (0 : ℝ) ≤ cLog.toField + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField)
          linarith
        have hAbs' : ((11819 : ℝ) * (2 : ℝ) ^ (-13 : ℤ)) * (cLog.toField + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField) +
            (2 : ℝ) ^ (-125 : ℤ) ≤ eOut.abs.toField := by
          have := Dy.le_sound (𝕜 := ℝ) hAbsLe
          simpa only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_ofNat] using this
        have hRelNn : (0 : ℝ) ≤ eOut.rel.toField := Dy.nonneg_sound (by simp [DyEst.valid] at hOValid; exact hOValid.1.1)
        have hRelTerm : 0 ≤ eOut.rel.toField * |Real.log xE / Real.log 2| := mul_nonneg hRelNn (abs_nonneg _)
        have hSplit : (2 : ℝ) ^ (-22 : ℤ) * (logSmax.toField / Real.log 2) + cLog.toField * (1 / Real.log 2) =
            (cLog.toField + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField) * (1 / Real.log 2) := by ring
        calc |lgHw - Real.log xE / Real.log 2|
            ≤ |lgHw - yLg| + |yLg - Real.log xE / Real.log 2| := htri1
          _ ≤ (2 : ℝ) ^ (-125 : ℤ) + (|yLg - lgExH| + |lgExH - Real.log xE / Real.log 2|) :=
              add_le_add hlgFitErr htri2
          _ ≤ (2 : ℝ) ^ (-125 : ℤ) + ((2 : ℝ) ^ (-22 : ℤ) * (logSmax.toField / Real.log 2) + cLog.toField * (1 / Real.log 2)) :=
              add_le_add le_rfl (add_le_add hLgErr hDiff1)
          _ = (cLog.toField + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField) * (1 / Real.log 2) + (2 : ℝ) ^ (-125 : ℤ) := by
              rw [hSplit]; ring
          _ ≤ ((11819 : ℝ) * (2 : ℝ) ^ (-13 : ℤ)) * (cLog.toField + (2 : ℝ) ^ (-22 : ℤ) * logSmax.toField) +
                (2 : ℝ) ^ (-125 : ℤ) := add_le_add hSum le_rfl
          _ ≤ eOut.abs.toField := hAbs'
          _ ≤ eOut.rel.toField * |Real.log xE / Real.log 2| + eOut.abs.toField := le_add_of_nonneg_left hRelTerm
      exact ⟨.num .fp32 (lgHw : ExtReal ℝ), hLgHwVal,
        Or.inr (Or.inr ⟨eOut, rfl, Real.log xE / Real.log 2, lgHw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
          hLoBnd, hHiBnd, hErrBnd⟩)⟩

/-- Commuted variant of `rule_shift_infFma_posMul` for `ffma[ftz](scale, m, c)` (Hopper `mLSE`). -/
theorem rule_shift_infFma_posMul_comm {sites : List Nat} {ftz : Bool}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {sTerm mTerm cTerm : SymTerm} {ieM ieC out : InfDyEst} {eS : DyEst}
    (hnm : readsMath (.app3 (.ffma { ftz := ftz } .f32) sTerm mTerm cTerm) = false)
    (hchk : checkInfFmaPosMul ftz ieM eS ieC out = true)
    (hS : ShiftDyHolds sites eS unspecified envS envHw M0 .fp32 sTerm)
    (hM : ShiftInfHolds sites ieM unspecified envS envHw M0 .fp32 mTerm)
    (hC : ShiftInfHolds sites ieC unspecified envS envHw M0 .fp32 cTerm) :
    ShiftInfHolds sites out unspecified envS envHw M0 .fp32
      (.app3 (.ffma { ftz := ftz } .f32) sTerm mTerm cTerm) := by
  have hnmSwap : readsMath (.app3 (.ffma { ftz := ftz } .f32) mTerm sTerm cTerm) = false := by
    rw [readsMath_ffma_eq] at hnm ⊢; simpa [Bool.and_comm, Bool.or_comm] using hnm
  have hSw := rule_shift_infFma_posMul hnmSwap hchk hM hS hC
  refine ⟨hSw.1, fun vE hvE => ?_⟩
  obtain ⟨vs, vm, vc, hvs, hvm, hvc, hf⟩ := shiftVal_ffma_some hnm hvE
  have hMulComm : ∀ a b : ExtReal ℝ, FP.mul a b = FP.mul b a := by
    intro a b; rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y) <;>
      first | rfl | simp [FP.mul, mul_comm]
  have hHwMulComm : ∀ a b : HwFloat ℝ, HwFloat.bin .mul a b = HwFloat.bin .mul b a := by
    intro a b; cases a <;> cases b <;> simp [HwFloat.bin, FP.bin, hMulComm]
  have hFmaComm : ∀ a b c : ExtReal ℝ, FP.fma a b c = FP.fma b a c := fun a b c => by
    simp [FP.fma, hMulComm]
  have hfSwap : Fn3.evalVal (.ffma { ftz := ftz } .f32) vm vs vc = some vE := by
    rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 vs vm vc, exactLanes_scalar _ _ rfl] at hf
    rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 vm vs vc, exactLanes_scalar _ _ rfl]
    cases h1 : FP.elem .f32 false vs <;> cases h2 : FP.elem .f32 false vm <;> cases h3 : FP.elem .f32 false vc <;>
      simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_none, Option.bind_some] at hf ⊢
    all_goals first | cases hf | rwa [hFmaComm]
  have hvSwap : shiftVal sites unspecified envS envHw M0 (.app3 (.ffma { ftz := ftz } .f32) mTerm sTerm cTerm) = some vE := by
    simp only [shiftVal, readExpShift_of_readsMath_false hnmSwap rfl, readExpShiftChildren,
      shiftEvalVal, Option.bind_eq_bind]
    change (shiftVal sites unspecified envS envHw M0 mTerm).bind (fun vm' =>
      (shiftVal sites unspecified envS envHw M0 sTerm).bind (fun vs' =>
        (shiftVal sites unspecified envS envHw M0 cTerm).bind
          (Fn3.evalVal (.ffma { ftz := ftz } .f32) vm' vs'))) = _
    rw [hvm, hvs, hvc, Option.bind_some, Option.bind_some, Option.bind_some, hfSwap]
  obtain ⟨vH, hHwSwap, hCase⟩ := hSw.2 vE hvSwap
  have hHwComm : (SymTerm.app3 (.ffma { ftz := ftz } .f32) sTerm mTerm cTerm).hwVal unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hHwSwap
    obtain ⟨vmH, hvmH, vsH, hvsH, vcH, hvcH, hfH⟩ := hHwSwap
    simp only [SymTerm.hwVal, hvsH, hvmH, hvcH, Option.bind_eq_bind, Option.bind_some]
    have hEqH : Fn3.hwEval (.ffma { ftz := ftz } .f32) vsH vmH vcH =
        Fn3.hwEval (.ffma { ftz := ftz } .f32) vmH vsH vcH := by
      simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl]
      cases h1 : FP.elem .f32 false vsH <;> cases h2 : FP.elem .f32 false vmH <;> cases h3 : FP.elem .f32 false vcH <;>
        simp [h1, h2, h3, Option.bind_eq_bind, Option.bind_none, Option.bind_some, hFmaComm]
    have hEqB : Fn3.hwBeyond (.ffma { ftz := ftz } .f32) vsH vmH vcH =
        Fn3.hwBeyond (.ffma { ftz := ftz } .f32) vmH vsH vcH := by
      simp only [Fn3.hwBeyond, FTy.packed, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
      cases hwScalar .f32 { ftz := ftz } vsH with
      | none => cases hwScalar .f32 { ftz := ftz } vmH <;> cases hwScalar .f32 { ftz := ftz } vcH <;> rfl
      | some u =>
        cases hwScalar .f32 { ftz := ftz } vmH with
        | none => cases hwScalar .f32 { ftz := ftz } vcH <;> rfl
        | some v =>
          cases hwScalar .f32 { ftz := ftz } vcH with
          | none => rfl
          | some w =>
            cases u <;> cases v <;> cases w <;> simp [hHwMulComm, hFmaComm, hMulComm]
    simp only [Fn3.hwEvalWithInf, hEqH, hEqB]; exact hfH
  exact ⟨vH, hHwComm, hCase⟩

/-- Decidable check for `rule_shift_infMulPos`: `mul[ftz](a, s)` where `a` is `ShiftInfHolds`
(`posInf = false`) and `s ≥ 2^-126` is exact positive `ShiftDyHolds` (`rel = 0, abs = 0`).
Preserves tight `rel` and multiplies `abs` by `eS.hi`! -/
def checkInfMulPos (ftz : Bool) (ieA : InfDyEst) (eS : DyEst) (out : InfDyEst) : Bool :=
  !ieA.posInf && !out.posInf && out.nonnegB &&
  (!ieA.negInf || out.negInf) &&
  eS.valid && (Dy.pow2 (-126)).le eS.lo && eS.rel.m == 0 && eS.abs.m == 0 &&
  match ieA.fin, out.fin with
  | some eA, some eOut =>
    let u := Dy.pow2 (-24)
    let relReq := ((Dy.one.add u).mul eA.rel).add u
    let inAbs := (eA.abs.add (Dy.pow2 (-126))).mul eS.hi
    let absReq := ((Dy.one.add u).mul inAbs).add (Dy.pow2 (-125))
    let loReq := (eA.lo.mul eS.hi).min (eA.lo.mul eS.lo)
    let hiReq := (eA.hi.mul eS.hi).max (eA.hi.mul eS.lo)
    let maxVal := (((Dy.one.add eA.rel).mul eA.size).add (eA.abs.add (Dy.pow2 (-126)))).mul eS.hi
    eA.valid && eOut.valid &&
    maxVal.le (Dy.pow2 24) &&
    relReq.le eOut.rel && absReq.le eOut.abs &&
    eOut.lo.le loReq && hiReq.le eOut.hi
  | none, _ => true
  | some _, none => false

/-- Rule: `mul[ftz](a, s)` under shift-reading where `a` is `ShiftInfHolds` (`posInf = false`) and
`s ≥ 2^-126` is exact positive `ShiftDyHolds` (e.g. Hopper `mLSE = mul(ffma(scale, m, lg2(L)), fp32Ln2)`). -/
theorem rule_shift_infMulPos {sites : List Nat} {ftz : Bool}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {aTerm sTerm : SymTerm} {ieA out : InfDyEst} {eS : DyEst}
    (hnm : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) aTerm sTerm) = false)
    (hchk : checkInfMulPos ftz ieA eS out = true)
    (hA : ShiftInfHolds sites ieA unspecified envS envHw M0 .fp32 aTerm)
    (hS : ShiftDyHolds sites eS unspecified envS envHw M0 .fp32 sTerm) :
    ShiftInfHolds sites out unspecified envS envHw M0 .fp32
      (.app2 (.fbin .mul { ftz := ftz } .f32) aTerm sTerm) := by
  simp only [checkInfMulPos, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hNoPosA, hNoPosO⟩, hOutNn⟩, hNegImp⟩, hSValid⟩, hSLo⟩, hSRel0⟩, hSAbs0⟩, hFinChk⟩ := hchk
  have hOutNn' : ∀ e, out.fin = some e → (0 : ℝ) ≤ e.rel.toField ∧ (0 : ℝ) ≤ e.abs.toField := by
    intro e he
    simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hOutNn
    exact ⟨Dy.nonneg_sound hOutNn.1, Dy.nonneg_sound hOutNn.2⟩
  refine ⟨hOutNn', fun vE hvE => ?_⟩
  obtain ⟨va, vs, hva, hvs, hf⟩ := shiftVal_app2_some hnm hvE
  obtain ⟨vaH, haHw, hAcase⟩ := hA.2 va hva
  obtain ⟨s, sH, vsH, hsHw, hofSE, hofSH, hsLo, hsHi, hsErr⟩ := hS.2.2 vs hvs
  have hsRelZ : (eS.rel.toField : ℝ) = 0 := by simp [Dy.toField, hSRel0]
  have hsAbsZ : (eS.abs.toField : ℝ) = 0 := by simp [Dy.toField, hSAbs0]
  rw [hsRelZ, hsAbsZ, zero_mul, add_zero] at hsErr
  have hsEq : sH = s := by have := abs_nonpos_iff.mp hsErr; linarith
  rw [hsEq] at hofSH
  have hsGeMin : (2 : ℝ) ^ (-126 : ℤ) ≤ s :=
    le_trans (by simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hSLo) hsLo
  have hsPos : 0 < s := lt_of_lt_of_le (zpow_pos (by norm_num) _) hsGeMin
  have hFlS_val : flushVal .fp32 ftz s = s := by
    unfold flushVal
    rw [if_neg (by rintro ⟨_, h⟩; rw [abs_of_pos hsPos, show FloatFormat.fp32.emin = -126 by decide] at h; linarith)]
  have hFlS_ext : FP.flushIn .f32 { ftz := ftz } (s : ExtReal ℝ) = (s : ExtReal ℝ) := by
    rw [flushIn_coe, show FTy.f32.fmt = FloatFormat.fp32 from rfl, hFlS_val]
  rcases hAcase with ⟨hNegA, hofAE, hofAH⟩ | ⟨hPosA, _, _⟩ | ⟨eA, heAFin, xA, xAH, hofAE, hofAH, hxALo, hxAHi, hxAErr⟩
  · have hNegO : out.negInf = true := hNegImp.resolve_left (by simp [hNegA])
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vs, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofSE,
      Option.bind_some, Option.bind_some] at hf
    simp [FP.bin, FP.mul, hsPos, hsPos.ne', not_lt_of_gt hsPos, FP.inf] at hf; subst hf
    have hHw : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) aTerm sTerm).hwVal unspecified envHw M0 =
        some (.num .fp32 (⊥ : ExtReal ℝ)) := by
      conv_lhs => unfold SymTerm.hwVal; rw [haHw, hsHw]
      simp only [Option.bind_eq_bind, Option.bind_some]; apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofSH,
        Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true]
      rw [show FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ from rfl, hFlS_ext]
      simp [FP.bin, FP.mul, hsPos, hsPos.ne', not_lt_of_gt hsPos, FP.inf, hwFit, FP.fit, roundBy, FTy.fmt]
    exact ⟨.num .fp32 ⊥, hHw, Or.inl ⟨hNegO, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal]⟩⟩
  · rw [hNoPosA] at hPosA; cases hPosA
  · cases hOFin : out.fin with
    | none => rw [heAFin, hOFin] at hFinChk; simp at hFinChk
    | some eOut =>
      rw [heAFin, hOFin] at hFinChk
      simp only [Bool.and_eq_true] at hFinChk
      obtain ⟨⟨⟨⟨⟨⟨hEAValid, _⟩, hMaxVal⟩, hRelLe⟩, hAbsLe⟩, hLoLe⟩, hHiLe⟩ := hFinChk
      have hEARel0 : (0 : ℝ) ≤ eA.rel.toField := Dy.nonneg_sound (by simp [DyEst.valid] at hEAValid; exact hEAValid.1.1)
      have hEAAbs0 : (0 : ℝ) ≤ eA.abs.toField := Dy.nonneg_sound (by simp [DyEst.valid] at hEAValid; exact hEAValid.1.2)
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vs, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofSE,
        Option.bind_some, Option.bind_some] at hf
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
      have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
        unfold flushVal; rw [show FloatFormat.fp32.emin = -126 by decide]
        split_ifs with h
        · rw [zero_sub, abs_neg]; exact h.2.le
        · rw [sub_self, abs_zero]; positivity
      set mulIn : ℝ := flushVal .fp32 ftz xAH * s
      have hmulInDiff : |mulIn - xA * s| ≤ eA.rel.toField * |xA * s| + (eA.abs.toField + (2 : ℝ) ^ (-126 : ℤ)) * eS.hi.toField := by
        have heq : mulIn - xA * s = ((flushVal .fp32 ftz xAH - xAH) + (xAH - xA)) * s := by simp [mulIn]; ring
        rw [heq, abs_mul, abs_of_pos hsPos]
        have htri := abs_add_le (flushVal .fp32 ftz xAH - xAH) (xAH - xA)
        have h0 := mul_le_mul_of_nonneg_right htri hsPos.le
        have h1 : |flushVal .fp32 ftz xAH - xAH| + |xAH - xA| ≤ eA.rel.toField * |xA| + (eA.abs.toField + (2 : ℝ) ^ (-126 : ℤ)) := by
          have := hflBound xAH; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hsPos.le
        rw [add_mul] at h2
        have h3 : (eA.abs.toField + (2 : ℝ) ^ (-126 : ℤ)) * s ≤ (eA.abs.toField + (2 : ℝ) ^ (-126 : ℤ)) * eS.hi.toField :=
          mul_le_mul_of_nonneg_left hsHi (by positivity)
        have h4 : eA.rel.toField * |xA| * s = eA.rel.toField * |xA * s| := by
          rw [abs_mul, abs_of_pos hsPos]; ring
        linarith
      have hmulInMax : |mulIn| ≤ FloatFormat.fp32.maxFinite := by
        have h1 := abs_sub_abs_le_abs_sub mulIn (xA * s)
        have hsz := DyEst.abs_le_size hxALo hxAHi
        have hsz0 : (0 : ℝ) ≤ eA.size.toField := (abs_nonneg xA).trans hsz
        have h2 : |xA * s| ≤ eA.size.toField * eS.hi.toField := by
          rw [abs_mul, abs_of_pos hsPos]; exact mul_le_mul hsz hsHi hsPos.le hsz0
        have h3 : (1 + eA.rel.toField) * |xA * s| ≤ (1 + eA.rel.toField) * (eA.size.toField * eS.hi.toField) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        have h4 : ((1 + eA.rel.toField) * eA.size.toField + (eA.abs.toField + (2 : ℝ) ^ (-126 : ℤ))) * eS.hi.toField ≤ (2 : ℝ) ^ (24 : ℤ) := by
          have := Dy.le_sound (𝕜 := ℝ) hMaxVal
          simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2] using this
        have hmaxF : (2 : ℝ) ^ (24 : ℤ) ≤ FloatFormat.fp32.maxFinite := by
          norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.bias]
        linarith
      obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 ftz hmulInMax
      have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrHw hmulInMax
      have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
      have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-125 : ℤ) := by
        have hemin : FloatFormat.fp32.emin = -126 := by decide
        have hp : FloatFormat.fp32.p = 24 := by decide
        simp only [fitEta, roundEta, hemin, hp]; split_ifs <;> norm_num
      rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
      have hHw : (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) aTerm sTerm).hwVal unspecified envHw M0 =
          some (.num .fp32 (rHw : ExtReal ℝ)) := by
        conv_lhs => unfold SymTerm.hwVal; rw [haHw, hsHw]
        simp only [Option.bind_eq_bind, Option.bind_some]; apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofSH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe,
          show FTy.f32.fmt = FloatFormat.fp32 from rfl, hFlS_val, FP.bin, FP.mul]
        rw [show flushVal .fp32 ftz xAH * s = mulIn from rfl, hrHw]; rfl
      have hLoBnd : eOut.lo.toField ≤ xA * s := by
        have h1 := Dy.le_sound (𝕜 := ℝ) hLoLe
        simp only [Dy.toField_min, Dy.toField_mul] at h1
        have ha := mul_le_mul_of_nonneg_right hxALo hsPos.le
        rcases le_total (0 : ℝ) eA.lo.toField with h0 | h0
        · exact h1.trans ((min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hsLo h0).trans ha))
        · exact h1.trans ((min_le_left _ _).trans ((mul_le_mul_of_nonpos_left hsHi h0).trans ha))
      have hHiBnd : xA * s ≤ eOut.hi.toField := by
        have h1 := Dy.le_sound (𝕜 := ℝ) hHiLe
        simp only [Dy.toField_max, Dy.toField_mul] at h1
        have ha := mul_le_mul_of_nonneg_right hxAHi hsPos.le
        rcases le_total (0 : ℝ) eA.hi.toField with h0 | h0
        · exact (ha.trans ((mul_le_mul_of_nonneg_left hsHi h0).trans (le_max_left _ _))).trans h1
        · exact (ha.trans ((mul_le_mul_of_nonpos_left hsLo h0).trans (le_max_right _ _))).trans h1
      have hFinalErr : |rHw - xA * s| ≤ eOut.rel.toField * |xA * s| + eOut.abs.toField := by
        have htri := abs_sub_le rHw mulIn (xA * s)
        have hmAbs : |mulIn| ≤ |xA * s| + |mulIn - xA * s| := by
          have := abs_sub_abs_le_abs_sub mulIn (xA * s); linarith
        have hm1 := mul_le_mul_of_nonneg_left hmAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
        have hm2 := mul_le_mul_of_nonneg_left hmulInDiff (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-24 : ℤ))
        have hRel' := Dy.le_sound (𝕜 := ℝ) hRelLe
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2] at hRel'
        have hmR := mul_le_mul_of_nonneg_right hRel' (abs_nonneg (xA * s))
        have hAbs' := Dy.le_sound (𝕜 := ℝ) hAbsLe
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2] at hAbs'
        linarith only [htri, hrRound, hm1, hm2, hfitEtaLe, hmR, hAbs']
      exact ⟨.num .fp32 (rHw : ExtReal ℝ), hHw,
        Or.inr (Or.inr ⟨eOut, rfl, xA * s, rHw, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
          hLoBnd, hHiBnd, hFinalErr⟩)⟩

private theorem ulpRel_fp32_one_le : ((ulpRel .fp32 1 : ℚ) : ℝ) ≤ (4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
  have hq : ulpRel .fp32 1 ≤ 4 * (2 : ℚ) ^ (-24 : ℤ) := by
    norm_num [ulpRel, FloatFormat.fp32, FloatFormat.p]
  have h : ((ulpRel .fp32 1 : ℚ) : ℝ) ≤ ((4 * (2 : ℚ) ^ (-24 : ℤ) : ℚ) : ℝ) := Rat.cast_le.mpr hq
  push_cast at h; exact h

private theorem ulpAbs_fp32_one_le : ((ulpAbs .fp32 1 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-147 : ℤ) := by
  have hq : ulpAbs .fp32 1 ≤ (2 : ℚ) ^ (-147 : ℤ) := by
    norm_num [ulpAbs, FloatFormat.fp32, FloatFormat.p, FloatFormat.emin, FloatFormat.bias]
  have h : ((ulpAbs .fp32 1 : ℚ) : ℝ) ≤ (((2 : ℚ) ^ (-147 : ℤ) : ℚ) : ℝ) := Rat.cast_le.mpr hq
  push_cast at h; exact h

private theorem avgNormalize_pos_core {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    (ftz ftzRcp : Bool) {oE oH xL xLH S_m κ lam V τ ρL αL d magOut absOut : ℝ}
    (hxLHalf : (1 / 2 : ℝ) ≤ xL) (hxLHHalf : (1 / 2 : ℝ) ≤ xLH) (hxLHMax : xLH ≤ (2 : ℝ) ^ (30 : ℤ))
    (hκ0 : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hV0 : 0 ≤ V) (hτ0 : 0 ≤ τ) (hρL0 : 0 ≤ ρL) (hαL0 : 0 ≤ αL)
    (hdPos : 0 < d) (hdEq : d = 1 - (ρL + 2 * αL))
    (hS0 : 0 ≤ S_m) (hoES : |oE| ≤ S_m) (hSVL : S_m ≤ V * xL)
    (hoErr : |oH - oE| ≤ κ * S_m + lam * xL + τ)
    (hLErr : |xLH - xL| ≤ ρL * xL + αL)
    (hV20 : V ≤ (2 : ℝ) ^ (20 : ℤ))
    (hTot22 : V + (V * magOut + absOut) ≤ (2 : ℝ) ^ (22 : ℤ))
    (hMag0 : 0 ≤ magOut) (hAbs0 : 0 ≤ absOut)
    (hMagChk : (κ + (ρL + 2 * αL)) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) +
      d * ((6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) ≤ magOut * d)
    (hAbsChk : (lam + 2 * τ) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) +
      d * (2 : ℝ) ^ (-123 : ℤ) ≤ absOut * d) :
    ∃ rcpHw rHw : ℝ,
      FP.fit .f32 { ftz := ftzRcp, approx := true }
        ((unspecified.approx1 .rcp { ftz := ftzRcp, approx := true } .f32 (flushVal .fp32 ftzRcp xLH) : ℝ) : ExtReal ℝ) =
        some (rcpHw : ExtReal ℝ) ∧
      hwFit .f32 { ftz := ftz } ((flushVal .fp32 ftz oH * flushVal .fp32 ftz rcpHw : ℝ) : ExtReal ℝ) =
        some (rHw : ExtReal ℝ) ∧
      |oE * xL⁻¹| ≤ S_m / xL ∧
      S_m / xL ≤ V ∧
      |rHw - oE * xL⁻¹| ≤ magOut * (S_m / xL) + absOut := by
  have hxLPos : 0 < xL := by linarith
  have hxLHPos : 0 < xLH := by linarith
  have hflL : flushVal .fp32 ftzRcp xLH = xLH := by
    unfold flushVal
    have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |xLH| := by
      rw [abs_of_pos hxLHPos]; norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias]; linarith
    split_ifs with h
    · linarith
    · rfl
  have hInvPos : 0 < xLH⁻¹ := inv_pos.mpr hxLHPos
  have hInvLe2 : xLH⁻¹ ≤ 2 := by rw [inv_le_comm₀ hxLHPos (by norm_num)]; linarith
  have hInvGe30 : (2 : ℝ) ^ (-30 : ℤ) ≤ xLH⁻¹ := by
    rw [show (2 : ℝ) ^ (-30 : ℤ) = ((2 : ℝ) ^ (30 : ℤ))⁻¹ by rw [zpow_neg]]
    exact inv_anti₀ hxLHPos hxLHMax
  set yRcp : ℝ := unspecified.approx1 .rcp { ftz := ftzRcp, approx := true } .f32 xLH
  have hWithin : withinUlps .fp32 1 xLH⁻¹ yRcp :=
    hisa.1 .rcp { ftz := ftzRcp, approx := true } .f32 xLH xLH⁻¹ (by simp [FP.un, hxLHPos.ne'])
  have hyErr := abs_sub_le_of_withinUlps .fp32 (k := 1) (by norm_num)
    (by norm_num [FloatFormat.fp32, FloatFormat.p]) (by simpa using hWithin)
  rw [abs_of_pos hInvPos] at hyErr
  have hyErrRel : |yRcp - xLH⁻¹| ≤ ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ)) * xLH⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right ulpRel_fp32_one_le hInvPos.le
    have h2 : ((ulpAbs .fp32 1 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-117 : ℤ) * xLH⁻¹ := by
      have ha : ((ulpAbs .fp32 1 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-147 : ℤ) := ulpAbs_fp32_one_le
      have hb : (2 : ℝ) ^ (-147 : ℤ) = (2 : ℝ) ^ (-117 : ℤ) * (2 : ℝ) ^ (-30 : ℤ) := by norm_num
      have hc := mul_le_mul_of_nonneg_left hInvGe30 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-117 : ℤ))
      exact (ha.trans (by rw [hb])).trans hc
    calc |yRcp - xLH⁻¹|
        ≤ ((ulpRel .fp32 1 : ℚ) : ℝ) * xLH⁻¹ + ((ulpAbs .fp32 1 : ℚ) : ℝ) := hyErr
      _ ≤ (4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * xLH⁻¹ + (2 : ℝ) ^ (-117 : ℤ) * xLH⁻¹ := add_le_add h1 h2
      _ = ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ)) * xLH⁻¹ := by ring
  have hyRcpGeNorm : (2 : ℝ) ^ (-31 : ℤ) ≤ yRcp := by
    have h1 := (abs_le.mp hyErrRel).1
    have h2 : (1 - ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * (2 : ℝ) ^ (-30 : ℤ) ≤
        (1 - ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * xLH⁻¹ :=
      mul_le_mul_of_nonneg_left hInvGe30 (by norm_num)
    have h3 : (2 : ℝ) ^ (-31 : ℤ) ≤ (1 - ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * (2 : ℝ) ^ (-30 : ℤ) := by norm_num
    calc (2 : ℝ) ^ (-31 : ℤ)
        ≤ (1 - ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * (2 : ℝ) ^ (-30 : ℤ) := h3
      _ ≤ (1 - ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * xLH⁻¹ := h2
      _ = xLH⁻¹ - ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ)) * xLH⁻¹ := by ring
      _ ≤ yRcp := by linarith only [h1]
  have hyRcpPos : 0 < yRcp := lt_of_lt_of_le (zpow_pos (by norm_num) _) hyRcpGeNorm
  have hyRcpLe3 : yRcp ≤ 3 := by
    have h1 := (abs_le.mp hyErrRel).2
    have h2 : (1 + ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * xLH⁻¹ ≤
        (1 + ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * 2 :=
      mul_le_mul_of_nonneg_left hInvLe2 (by positivity)
    have h3 : (1 + ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * 2 ≤ 3 := by norm_num
    calc yRcp
        ≤ xLH⁻¹ + ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ)) * xLH⁻¹ := by linarith only [h1]
      _ = (1 + ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * xLH⁻¹ := by ring
      _ ≤ (1 + ((4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ))) * 2 := h2
      _ ≤ 3 := h3
  have hYNorm : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |yRcp| := by
    rw [abs_of_pos hyRcpPos, show FloatFormat.fp32.emin = -126 by decide]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega : (-126 : ℤ) ≤ -31)).trans hyRcpGeNorm
  -- Because `yRcp ∈ [2^-31, 3]` is strictly normal in fp32, `FP.fit` and `flushVal` fix `yRcp` EXACTLY!
  have hFitRcp : FP.fit .f32 { ftz := ftzRcp, approx := true } (yRcp : ExtReal ℝ) = some (yRcp : ExtReal ℝ) := by
    unfold FP.fit; dsimp only
    have hhs0 : (0 : ℝ) < FP.halfSubnormal .fp32 := by unfold FP.halfSubnormal; positivity
    have hhsLt : FP.halfSubnormal .fp32 < (2 : ℝ) ^ FloatFormat.fp32.emin := by
      unfold FP.halfSubnormal; exact zpow_lt_zpow_right₀ (by norm_num) (by decide)
    have hNoToZero : ¬((((none : Option FRnd) = none ∨ (none : Option FRnd) = some FRnd.rn) ∧ |yRcp| ≤ FP.halfSubnormal .fp32) ∨
        ((none : Option FRnd) = some .rz ∧ |yRcp| < 2 * FP.halfSubnormal .fp32) ∨
        ((none : Option FRnd) = some .rm ∧ 0 ≤ yRcp ∧ yRcp < 2 * FP.halfSubnormal .fp32) ∨
        ((none : Option FRnd) = some .rp ∧ -(2 * FP.halfSubnormal .fp32) < yRcp ∧ yRcp ≤ 0) ∨
        (ftzRcp = true ∧ |yRcp| < (if ((none : Option FRnd) = none ∨ (none : Option FRnd) = some FRnd.rn) then
          (2 : ℝ) ^ FloatFormat.fp32.emin - FP.halfSubnormal .fp32 else (2 : ℝ) ^ FloatFormat.fp32.emin))) := by
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
      · linarith only [h, hhsLt, hYNorm]
      · cases h
      · cases h
      · cases h
      · simp only [true_or, ↓reduceIte] at h
        linarith only [h, hhs0, hYNorm]
    have hNoOver : ¬(FloatFormat.fp32.maxFinite + FP.halfUlpMax .fp32 ≤ yRcp) := by
      have hM : (2 : ℝ) ^ (127 : ℤ) ≤ FloatFormat.fp32.maxFinite := by
        simpa using two_zpow_le_fp32_maxFinite (kPow := 127) le_rfl
      have hp : (0 : ℝ) < FP.halfUlpMax .fp32 := by unfold FP.halfUlpMax; positivity
      have hc : (3 : ℝ) < (2 : ℝ) ^ (127 : ℤ) := by norm_num
      linarith only [hM, hp, hc, hyRcpLe3]
    have hNoUnder : ¬(yRcp ≤ -(FloatFormat.fp32.maxFinite + FP.halfUlpMax .fp32)) := by
      have hM := maxFinite_nonneg (𝕜 := ℝ) .fp32
      have hp : (0 : ℝ) < FP.halfUlpMax .fp32 := by unfold FP.halfUlpMax; positivity
      linarith only [hM, hp, hyRcpPos]
    simp only [ExtReal.toReal?_coe, FTy.fmt]
    simp only [eq_self_iff_true] at hNoToZero
    rw [if_neg hNoToZero]
    simp only [hNoOver, hNoUnder, ↓reduceIte]
  have hFlRcp : flushVal .fp32 ftz yRcp = yRcp := by
    unfold flushVal
    split_ifs with h
    · linarith only [h.2, hYNorm]
    · rfl
  have hflBound (z : ℝ) : |flushVal .fp32 ftz z - z| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]; split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  -- Exact quotient magnitude `M = S_m / xL ≤ V` and unrounded error `|oH / xLH - oE / xL|`
  set M : ℝ := S_m / xL
  have hM0 : 0 ≤ M := div_nonneg hS0 hxLPos.le
  have hMV : M ≤ V := (div_le_iff₀ hxLPos).mpr hSVL
  have hqExAbs : |oE * xL⁻¹| ≤ M := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hxLPos), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hoES hxLPos.le
  have hxLHGe : d * xL ≤ xLH := by
    have h1 := (abs_le.mp hLErr).1
    have h2 : αL ≤ 2 * αL * xL := by nlinarith only [hαL0, hxLHalf]
    rw [hdEq]; linarith only [h1, h2]
  set mag0 : ℝ := (κ + (ρL + 2 * αL)) / d
  set abs0 : ℝ := (lam + 2 * τ) / d
  have hmag0_0 : 0 ≤ mag0 := div_nonneg (by positivity) hdPos.le
  have habs0_0 : 0 ≤ abs0 := div_nonneg (by positivity) hdPos.le
  have hq0Err : |oH * xLH⁻¹ - oE * xL⁻¹| ≤ mag0 * M + abs0 := by
    have heq : oH * xLH⁻¹ - oE * xL⁻¹ = ((oH - oE) - (oE * xL⁻¹) * (xLH - xL)) / xLH := by
      field_simp [hxLPos.ne', hxLHPos.ne']; ring
    rw [heq, abs_div, abs_of_pos hxLHPos]
    have hnum : |(oH - oE) - (oE * xL⁻¹) * (xLH - xL)| ≤
        ((κ + (ρL + 2 * αL)) * M + (lam + 2 * τ)) * xL := by
      have htri := abs_sub (oH - oE) ((oE * xL⁻¹) * (xLH - xL))
      rw [abs_mul] at htri
      have h1 : |oE * xL⁻¹| * |xLH - xL| ≤ M * ((ρL + 2 * αL) * xL) := by
        have hL2 : |xLH - xL| ≤ (ρL + 2 * αL) * xL := by
          have : αL ≤ 2 * αL * xL := by nlinarith only [hαL0, hxLHalf]
          linarith only [hLErr, this]
        exact mul_le_mul hqExAbs hL2 (abs_nonneg _) hM0
      have h2 : S_m = M * xL := (div_mul_cancel₀ S_m hxLPos.ne').symm
      have h3 : τ ≤ 2 * τ * xL := by nlinarith only [hτ0, hxLHalf]
      rw [h2] at hoErr
      calc |(oH - oE) - (oE * xL⁻¹) * (xLH - xL)|
          ≤ |oH - oE| + |oE * xL⁻¹| * |xLH - xL| := htri
        _ ≤ (κ * (M * xL) + lam * xL + τ) + M * ((ρL + 2 * αL) * xL) := add_le_add hoErr h1
        _ ≤ (κ * (M * xL) + lam * xL + 2 * τ * xL) + M * ((ρL + 2 * αL) * xL) := by linarith only [h3]
        _ = ((κ + (ρL + 2 * αL)) * M + (lam + 2 * τ)) * xL := by ring
    have hdiv1 : |(oH - oE) - (oE * xL⁻¹) * (xLH - xL)| / xLH ≤
        (((κ + (ρL + 2 * αL)) * M + (lam + 2 * τ)) * xL) / (d * xL) := by
      have hA := div_le_div_of_nonneg_right hnum hxLHPos.le
      have hB := div_le_div_of_nonneg_left (by positivity : 0 ≤ ((κ + (ρL + 2 * αL)) * M + (lam + 2 * τ)) * xL)
        (mul_pos hdPos hxLPos) hxLHGe
      exact hA.trans hB
    have hsimp : (((κ + (ρL + 2 * αL)) * M + (lam + 2 * τ)) * xL) / (d * xL) = mag0 * M + abs0 := by
      dsimp only [mag0, abs0]; field_simp [hdPos.ne', hxLPos.ne']
    rwa [hsimp] at hdiv1
  have hq0Abs : |oH * xLH⁻¹| ≤ (1 + mag0) * M + abs0 := by
    have := abs_sub_abs_le_abs_sub (oH * xLH⁻¹) (oE * xL⁻¹); linarith only [this, hq0Err, hqExAbs]
  have hMag0Le : mag0 * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤ magOut := by
    rw [← mul_le_mul_iff_left₀ hdPos]
    have hlhs : (mag0 * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) * d =
        (κ + (ρL + 2 * αL)) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + d * ((6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) := by
      dsimp only [mag0]; field_simp [hdPos.ne']
    rw [hlhs]; exact hMagChk
  have hAbs0Le : abs0 * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-123 : ℤ) ≤ absOut := by
    rw [← mul_le_mul_iff_left₀ hdPos]
    have hlhs : (abs0 * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-123 : ℤ)) * d =
        (lam + 2 * τ) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + d * (2 : ℝ) ^ (-123 : ℤ) := by
      dsimp only [abs0]; field_simp [hdPos.ne']
    rw [hlhs]; exact hAbsChk
  have hq0Cap : |oH * xLH⁻¹| ≤ (2 : ℝ) ^ (22 : ℤ) := by
    have h1 : mag0 ≤ magOut := by
      have : (0 : ℝ) ≤ mag0 * ((6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by positivity
      linarith only [hMag0Le, this]
    have h2 : abs0 ≤ absOut := by
      have : (0 : ℝ) ≤ abs0 * ((6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-123 : ℤ) := by positivity
      linarith only [hAbs0Le, this]
    have h3 : (1 + mag0) * M ≤ (1 + magOut) * V := mul_le_mul (by linarith only [h1]) hMV hM0 (by positivity)
    linarith only [hq0Abs, h3, h2, hTot22]
  set mulIn : ℝ := flushVal .fp32 ftz oH * yRcp
  set epsRcp : ℝ := (4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-117 : ℤ)
  have hMulInDiff : |mulIn - oH * xLH⁻¹| ≤ epsRcp * |oH * xLH⁻¹| + (3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by
    have heq : mulIn - oH * xLH⁻¹ = (flushVal .fp32 ftz oH - oH) * yRcp + oH * (yRcp - xLH⁻¹) := by
      simp [mulIn]; ring
    rw [heq]
    have htri := abs_add_le ((flushVal .fp32 ftz oH - oH) * yRcp) (oH * (yRcp - xLH⁻¹))
    rw [abs_mul, abs_mul, abs_of_pos hyRcpPos] at htri
    have h1 : |flushVal .fp32 ftz oH - oH| * yRcp ≤ (2 : ℝ) ^ (-126 : ℤ) * 3 :=
      mul_le_mul (hflBound oH) hyRcpLe3 hyRcpPos.le (by positivity)
    have h2 : |oH| * |yRcp - xLH⁻¹| ≤ epsRcp * |oH * xLH⁻¹| := by
      have hm := mul_le_mul_of_nonneg_left hyErrRel (abs_nonneg oH)
      rw [abs_mul, abs_of_pos hInvPos]
      calc |oH| * |yRcp - xLH⁻¹|
          ≤ |oH| * (epsRcp * xLH⁻¹) := hm
        _ = epsRcp * (|oH| * xLH⁻¹) := by ring
    calc |(flushVal .fp32 ftz oH - oH) * yRcp + oH * (yRcp - xLH⁻¹)|
        ≤ |flushVal .fp32 ftz oH - oH| * yRcp + |oH| * |yRcp - xLH⁻¹| := htri
      _ ≤ (2 : ℝ) ^ (-126 : ℤ) * 3 + epsRcp * |oH * xLH⁻¹| := add_le_add h1 h2
      _ = epsRcp * |oH * xLH⁻¹| + (3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by ring
  have hMulInMax : |mulIn| ≤ FloatFormat.fp32.maxFinite := by
    have h1 := abs_sub_abs_le_abs_sub mulIn (oH * xLH⁻¹)
    have h2 : (1 + epsRcp) * |oH * xLH⁻¹| ≤ (1 + epsRcp) * (2 : ℝ) ^ (22 : ℤ) :=
      mul_le_mul_of_nonneg_left hq0Cap (by positivity)
    have h3 : (1 + epsRcp) * (2 : ℝ) ^ (22 : ℤ) + (3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ) ≤ (2 : ℝ) ^ (24 : ℤ) := by
      norm_num [epsRcp]
    have hmaxF : (2 : ℝ) ^ (24 : ℤ) ≤ FloatFormat.fp32.maxFinite := by
      norm_num [FloatFormat.fp32, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.bias]
    linarith only [h1, hMulInDiff, h2, h3, hmaxF]
  obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 ftz hMulInMax
  have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrHw hMulInMax
  have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by
    simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
  have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ) := by
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    simp only [fitEta, roundEta, hemin, hp]; split_ifs <;> norm_num
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
  have hrDiffQ0 : |rHw - oH * xLH⁻¹| ≤ (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * |oH * xLH⁻¹| + (2 : ℝ) ^ (-123 : ℤ) := by
    have htri := abs_sub_le rHw mulIn (oH * xLH⁻¹)
    have hmAbs : |mulIn| ≤ (1 + epsRcp) * |oH * xLH⁻¹| + (3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by
      have := abs_sub_abs_le_abs_sub mulIn (oH * xLH⁻¹); linarith only [this, hMulInDiff]
    have hmul := mul_le_mul_of_nonneg_left hmAbs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
    have hc1 : epsRcp + (2 : ℝ) ^ (-24 : ℤ) * (1 + epsRcp) ≤ (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
      norm_num [epsRcp]
    have hc2 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) +
        ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) ≤ (2 : ℝ) ^ (-123 : ℤ) := by norm_num
    have hmulC := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (oH * xLH⁻¹))
    calc |rHw - oH * xLH⁻¹|
        ≤ |rHw - mulIn| + |mulIn - oH * xLH⁻¹| := htri
      _ ≤ ((2 : ℝ) ^ (-24 : ℤ) * |mulIn| + fitEta FloatFormat.fp32 { ftz := ftz }) +
          (epsRcp * |oH * xLH⁻¹| + (3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := add_le_add hrRound hMulInDiff
      _ ≤ ((2 : ℝ) ^ (-24 : ℤ) * ((1 + epsRcp) * |oH * xLH⁻¹| + (3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) +
            ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ))) +
          (epsRcp * |oH * xLH⁻¹| + (3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) :=
          add_le_add (add_le_add hmul hfitEtaLe) le_rfl
      _ = (epsRcp + (2 : ℝ) ^ (-24 : ℤ) * (1 + epsRcp)) * |oH * xLH⁻¹| +
          ((1 + (2 : ℝ) ^ (-24 : ℤ)) * ((3 : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) +
            ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ))) := by ring
      _ ≤ (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * |oH * xLH⁻¹| + (2 : ℝ) ^ (-123 : ℤ) := add_le_add hmulC hc2
  refine ⟨yRcp, rHw, by simpa only [hflL] using hFitRcp, by simpa only [hFlRcp] using hrHw, hqExAbs, hMV, ?_⟩
  have htri := abs_sub_le rHw (oH * xLH⁻¹) (oE * xL⁻¹)
  have hq0Mul := mul_le_mul_of_nonneg_left hq0Abs (by positivity : (0 : ℝ) ≤ (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ))
  have hMmul := mul_le_mul_of_nonneg_right hMag0Le hM0
  calc |rHw - oE * xL⁻¹|
      ≤ |rHw - oH * xLH⁻¹| + |oH * xLH⁻¹ - oE * xL⁻¹| := htri
    _ ≤ ((6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * |oH * xLH⁻¹| + (2 : ℝ) ^ (-123 : ℤ)) + (mag0 * M + abs0) :=
        add_le_add hrDiffQ0 hq0Err
    _ ≤ ((6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ((1 + mag0) * M + abs0) + (2 : ℝ) ^ (-123 : ℤ)) + (mag0 * M + abs0) :=
        add_le_add (add_le_add hq0Mul le_rfl) le_rfl
    _ = (mag0 * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) * M +
        (abs0 * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-123 : ℤ)) := by ring
    _ ≤ magOut * M + absOut := add_le_add hMmul hAbs0Le

/-- Generalized weighted-average output normalization supporting decoupled `ftz` (on `mul`) vs `ftzRcp`
(on `rcp`), commuted operand order (`comm = true` for `mul inv o`), and `InvKind.rcpSelp`
(`rcp.approx(selp (L != 0) L 1.0)`). Outputs BOTH `ShiftDyHolds outDy` and `ShiftMagHolds outMag`! -/
theorem rule_shift_avgNormalize_ext {S : KernelNumericsSummary} {ftz ftzRcp comm : Bool}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ} {M0 : Mem ℝ}
    (hZ : S.ZeroOrAtLeastShift unspecified envS0 envHw0 M0)
    (hAvgS : S.AverageShift unspecified envS0 envHw0 envW0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {sA sL : Nat} {cL : ℚ} {o xL : SymTerm} {ik : InvKind}
    (hsANotShift : S.shiftSites.contains sA = false)
    (hmemAvg : (sA, o, .app1 (.assumed sL) xL) ∈ S.averageSites)
    (hmemZ : (sL, cL, xL) ∈ S.zeroOrAtLeastSites)
    (hnmMul : readsMath (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) (ik.term ftzRcp (.app1 (.assumed sL) xL)) o
                         else .app2 (.fbin .mul { ftz := ftz } .f32) o (ik.term ftzRcp (.app1 (.assumed sL) xL))) = false)
    (hnmRcp : readsMath (.app1 (.fun1 .rcp { ftz := ftzRcp, approx := true } .f32) (.app1 (.assumed sL) xL)) = false)
    {κ lam V τ Lm : Dy} {eL outDy : DyEst} {outMag : MagDyEst}
    (hchk : checkAvgNormalize cL κ lam V τ eL outDy outMag = true)
    (ho : AvgHolds S.shiftSites κ lam V τ Lm unspecified envS envHw envW0 M0 o)
    (hL : ShiftDyHolds S.shiftSites eL unspecified envS envHw M0 .fp32 (.app1 (.assumed sL) xL)) :
    ShiftDyHolds S.shiftSites outDy unspecified envS envHw M0 .fp32
      (.app1 (.assumed sA)
        (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) (ik.term ftzRcp (.app1 (.assumed sL) xL)) o
         else .app2 (.fbin .mul { ftz := ftz } .f32) o (ik.term ftzRcp (.app1 (.assumed sL) xL)))) ∧
    ShiftMagHolds S.shiftSites outMag unspecified envS envHw M0 .fp32
      (.app1 (.assumed sA)
        (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) (ik.term ftzRcp (.app1 (.assumed sL) xL)) o
         else .app2 (.fbin .mul { ftz := ftz } .f32) o (ik.term ftzRcp (.app1 (.assumed sL) xL)))) := by
  set L : SymTerm := .app1 (.assumed sL) xL
  set invT : SymTerm := ik.term ftzRcp L
  set mulT : SymTerm := if comm then .app2 (.fbin .mul { ftz := ftz } .f32) invT o
                        else .app2 (.fbin .mul { ftz := ftz } .f32) o invT
  simp only [checkAvgNormalize, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcHalf, hκ0⟩, hlam0⟩, hV0⟩, hτ0⟩, hELValid⟩, hdPosB⟩, hL20⟩, hV20⟩, hTot22⟩,
    hMag0⟩, hAbs0⟩, hVHi⟩, hMagChk⟩, hAbsChk⟩, hOutValid⟩, hOutLo⟩, hOutHi⟩, hDyAbs⟩ := hchk
  have hκ0' : (0 : ℝ) ≤ κ.toField := Dy.nonneg_sound hκ0
  have hlam0' : (0 : ℝ) ≤ lam.toField := Dy.nonneg_sound hlam0
  have hV0' : (0 : ℝ) ≤ V.toField := Dy.nonneg_sound hV0
  have hτ0' : (0 : ℝ) ≤ τ.toField := Dy.nonneg_sound hτ0
  have hMag0' : (0 : ℝ) ≤ outMag.mag.toField := Dy.nonneg_sound hMag0
  have hAbs0' : (0 : ℝ) ≤ outMag.abs.toField := Dy.nonneg_sound hAbs0
  have hVHi' : (V.toField : ℝ) ≤ outMag.magHi.toField := Dy.le_sound hVHi
  have hOutRel0 : (0 : ℝ) ≤ outDy.rel.toField := Dy.nonneg_sound (by simp [DyEst.valid] at hOutValid; exact hOutValid.1.1)
  have hOutAbs0 : (0 : ℝ) ≤ outDy.abs.toField := Dy.nonneg_sound (by simp [DyEst.valid] at hOutValid; exact hOutValid.1.2)
  have hDyAbs' : (V.toField : ℝ) * outMag.mag.toField + outMag.abs.toField ≤ outDy.abs.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hDyAbs; simpa [Dy.toField_add, Dy.toField_mul] using this
  have hOutLo' : (outDy.lo.toField : ℝ) ≤ -V.toField := by simpa [Dy.toField_neg] using Dy.le_sound (𝕜 := ℝ) hOutLo
  have hOutHi' : (V.toField : ℝ) ≤ outDy.hi.toField := Dy.le_sound hOutHi
  have hdVal : (1 : ℝ) - (eL.rel.toField + 2 * eL.abs.toField) > 0 := by
    have := Dy.lt_sound (𝕜 := ℝ) hdPosB
    simpa [Dy.toField_sub, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_zero] using this
  have h10 : FP.ofVal (𝕜 := ℝ) .fp32 (.int 1065353216) = some ((1 : ℝ) : ExtReal ℝ) := ofVal_fp32_one
  have hMagV : ShiftMagHolds S.shiftSites ⟨outMag.mag, outMag.abs, V⟩ unspecified envS envHw M0 .fp32
      (.app1 (.assumed sA) mulT) := by
    refine ⟨hMag0', hAbs0', hV0', fun vE hvE => ?_⟩
    have hShAss : shiftVal S.shiftSites unspecified envS envHw M0 (.app1 (.assumed sA) mulT) =
        shiftVal S.shiftSites unspecified envS envHw M0 mulT := by
      simp only [shiftVal, readExpShift_assumed_notMem hsANotShift, shiftEvalVal, hsANotShift,
        Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
    rw [hShAss] at hvE
    have hMulSplit : ∃ vO vInv,
        shiftVal S.shiftSites unspecified envS envHw M0 o = some vO ∧
        shiftVal S.shiftSites unspecified envS envHw M0 invT = some vInv ∧
        (if comm then Fn2.evalVal envS M0 (.fbin .mul { ftz := ftz } .f32) vInv vO = some vE
         else Fn2.evalVal envS M0 (.fbin .mul { ftz := ftz } .f32) vO vInv = some vE) := by
      cases comm with
      | false =>
        simp only [mulT, Bool.false_eq_true, ↓reduceIte] at hnmMul hvE ⊢
        obtain ⟨vO, vInv, h1, h2, h3⟩ := shiftVal_app2_some hnmMul hvE
        exact ⟨vO, vInv, h1, h2, h3⟩
      | true =>
        simp only [mulT, ↓reduceIte] at hnmMul hvE ⊢
        obtain ⟨vInv, vO, h1, h2, h3⟩ := shiftVal_app2_some hnmMul hvE
        exact ⟨vO, vInv, h2, h1, h3⟩
    obtain ⟨vO, vInv, hvO, hvInv, hfMul⟩ := hMulSplit
    obtain ⟨oE, oH, W, S_m, vOH, hoHw, hofOE, hofOH, hW, hW0, _, hS0, hoES, hSVW, hoErr⟩ := ho.2.2.2.2.2 vO hvO
    have hTestExtract : ∀ (zk : ZeroTestKind) (cv : Val ℝ),
        shiftVal S.shiftSites unspecified envS envHw M0 (zk.term L) = some cv →
        ∃ vLE, shiftVal S.shiftSites unspecified envS envHw M0 L = some vLE := by
      intro zk cv hcv
      cases zk with
      | eqZero uo | neZero uo =>
        obtain ⟨vLE, _, h, _, _⟩ := shiftVal_app2_some rfl hcv; exact ⟨vLE, h⟩
      | eqZeroOrSelf _ _ _ =>
        obtain ⟨v1, _, h1, _, _⟩ := shiftVal_app2_some rfl hcv
        obtain ⟨vLE, _, h, _, _⟩ := shiftVal_app2_some rfl h1; exact ⟨vLE, h⟩
    have hLSome : ∃ vLE, shiftVal S.shiftSites unspecified envS envHw M0 L = some vLE := by
      cases ik with
      | rcp =>
        obtain ⟨vLE, h, _⟩ := shiftVal_app1_some hnmRcp rfl hvInv; exact ⟨vLE, h⟩
      | selp zk | selpZero zk =>
        dsimp only [invT, InvKind.term] at hvInv
        cases hzk : zk.isTrueWhenZero <;> (
          simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hvInv;
          obtain ⟨cv, hcv, _⟩ := shiftVal_selp_some hvInv;
          exact hTestExtract zk cv hcv)
      | rcpSelp zk =>
        dsimp only [invT, InvKind.term] at hvInv
        have hnmRS : readsMath (SymTerm.app1 (.fun1 .rcp { ftz := ftzRcp, approx := true } .f32)
            (if zk.isTrueWhenZero then .app3 .selp (zk.term L) (.const 1065353216) L
             else .app3 .selp (zk.term L) L (.const 1065353216))) = false := by
          cases zk.isTrueWhenZero <;> rfl
        obtain ⟨vArg, hvArg, _⟩ := shiftVal_app1_some hnmRS rfl hvInv
        cases hzk : zk.isTrueWhenZero <;> (
          simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hvArg;
          obtain ⟨cv, hcv, _⟩ := shiftVal_selp_some hvArg;
          exact hTestExtract zk cv hcv)
    obtain ⟨vLE, hvLE⟩ := hLSome
    obtain ⟨xL_E, xL_H, vLH, hLHw, hofLE, hofLH, hxLLo, hxLHi, hxLErr⟩ := hL.2.2 vLE hvLE
    have hWEqL : W = xL_E := by
      have h1 := hAvgS sA o L hmemAvg envS envHw hagS hagH hsh hth vLE xL_E hvLE hofLE
      rw [hW, Option.some.injEq] at h1; exact h1
    rw [hWEqL] at hW hW0 hSVW hoErr
    have hZpt := hZ sL cL xL hmemZ envS envHw hagS hagH hsh hth vLE vLH xL_E xL_H hvLE hLHw hofLE hofLH
    have hcHalfR : (1 / 2 : ℝ) ≤ (cL : ℝ) := half_le_rat_of_int hcHalf
    have hcPosR : (0 : ℝ) < (cL : ℝ) := by linarith
    have hWrapAss : ∀ vH, mulT.hwVal unspecified envHw M0 = some vH →
        (SymTerm.app1 (.assumed sA) mulT).hwVal unspecified envHw M0 = some vH := by
      intro vH hH
      simp only [SymTerm.hwVal, hH, Option.bind_eq_bind, Option.bind_some, Fn1.hwEvalWithInf,
        Fn1.hwEval, Fn1.evalVal]
    have hMulExactVal : ∀ (xInv : ℝ), FP.ofVal .fp32 vInv = some (xInv : ExtReal ℝ) →
        vE = .num FTy.f32.fmt ((oE * xInv : ℝ) : ExtReal ℝ) := by
      intro xInv hofInv
      cases comm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hfMul
        rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vO vInv, exactLanes_scalar _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofOE, elem_of_ofVal (ty := .f32) rfl hofInv,
          Option.bind_some, Option.bind_some] at hfMul
        simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfMul; exact hfMul.symm
      | true =>
        simp only [↓reduceIte] at hfMul
        rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vInv vO, exactLanes_scalar _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofInv, elem_of_ofVal (ty := .f32) rfl hofOE,
          Option.bind_some, Option.bind_some] at hfMul
        simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hfMul
        rw [mul_comm xInv oE] at hfMul; exact hfMul.symm
    have hMulHwVal : ∀ (vInvH : Val ℝ) (xInvH rHw : ℝ),
        invT.hwVal unspecified envHw M0 = some vInvH →
        FP.ofVal .fp32 vInvH = some (xInvH : ExtReal ℝ) →
        hwFit .f32 { ftz := ftz } ((flushVal .fp32 ftz oH * flushVal .fp32 ftz xInvH : ℝ) : ExtReal ℝ) =
          some (rHw : ExtReal ℝ) →
        mulT.hwVal unspecified envHw M0 = some (.num .fp32 (rHw : ExtReal ℝ)) := by
      intro vInvH xInvH rHw hInvHw hofInvH hrHw
      cases comm with
      | false =>
        simp only [mulT, Bool.false_eq_true, ↓reduceIte, SymTerm.hwVal, hoHw, hInvHw,
          Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofOH, elem_of_ofVal (ty := .f32) rfl hofInvH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe,
          FP.bin, FP.mul, show FTy.f32.fmt = FloatFormat.fp32 from rfl]
        rw [hrHw]; rfl
      | true =>
        simp only [mulT, ↓reduceIte, SymTerm.hwVal, hoHw, hInvHw,
          Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
          elem_of_ofVal (ty := .f32) rfl hofInvH, elem_of_ofVal (ty := .f32) rfl hofOH,
          Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, flushIn_coe,
          FP.bin, FP.mul, show FTy.f32.fmt = FloatFormat.fp32 from rfl,
          mul_comm (flushVal .fp32 ftz xInvH) (flushVal .fp32 ftz oH)]
        rw [hrHw]; rfl
    rcases hZpt with ⟨rfl, rfl⟩ | ⟨hxELo, hxHLo⟩
    · -- Case 1: `xL_E = 0 ∧ xL_H = 0` ⇒ `S_m = 0 ⇒ oE = 0 ∧ |oH| ≤ τ`!
      have hSm0 : S_m = 0 := by linarith only [hS0, hSVW, mul_zero (V.toField : ℝ)]
      have hoE0 : oE = 0 := by rw [hSm0] at hoES; exact abs_nonpos_iff.mp hoES
      subst hSm0; subst hoE0
      simp only [mul_zero, zero_add] at hoErr
      rw [sub_zero] at hoErr
      have hτLeAbs : (2 : ℝ) * τ.toField * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-123 : ℤ) ≤ outMag.abs.toField := by
        have h1 := Dy.le_sound (𝕜 := ℝ) hAbsChk
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2] at h1
        have h4 : (lam.toField + 2 * τ.toField) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) / (1 - (eL.rel.toField + 2 * eL.abs.toField)) +
            (2 : ℝ) ^ (-123 : ℤ) ≤ outMag.abs.toField := by
          rw [← mul_le_mul_iff_left₀ hdVal]
          have : ((lam.toField + 2 * τ.toField) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) /
              (1 - (eL.rel.toField + 2 * eL.abs.toField)) + (2 : ℝ) ^ (-123 : ℤ)) *
              (1 - (eL.rel.toField + 2 * eL.abs.toField)) =
            (lam.toField + 2 * τ.toField) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) +
              (1 - (eL.rel.toField + 2 * eL.abs.toField)) * (2 : ℝ) ^ (-123 : ℤ) := by
            field_simp [hdVal.ne']
          rw [this]; exact h1
        have h5 : (2 : ℝ) * τ.toField * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) ≤
            (lam.toField + 2 * τ.toField) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) /
              (1 - (eL.rel.toField + 2 * eL.abs.toField)) := by
          rw [le_div_iff₀ hdVal]
          have hdLe1 : (1 : ℝ) - (eL.rel.toField + 2 * eL.abs.toField) ≤ 1 := by
            have := hL.1; have := hL.2.1; linarith
          have hmul1 : (2 : ℝ) * τ.toField * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) *
              (1 - (eL.rel.toField + 2 * eL.abs.toField)) ≤
              (2 : ℝ) * τ.toField * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left hdLe1 (by positivity)
          have hmul2 : (2 : ℝ) * τ.toField * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) ≤
              (lam.toField + 2 * τ.toField) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hlam0']) (by positivity)
          linarith only [hmul1, hmul2]
        exact (add_le_add h5 le_rfl).trans h4
      have hTau22 : τ.toField ≤ (2 : ℝ) ^ (22 : ℤ) := by
        have h2 : outMag.abs.toField ≤ (2 : ℝ) ^ (22 : ℤ) := by
          have htot := Dy.le_sound (𝕜 := ℝ) hTot22
          simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_pow2] at htot
          have hpos : (0 : ℝ) ≤ V.toField + V.toField * outMag.mag.toField := by positivity
          linarith only [htot, hpos]
        have h3 : (τ.toField : ℝ) ≤ outMag.abs.toField := by
          have hpos1 : (0 : ℝ) ≤ τ.toField * (1 + (12 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-123 : ℤ) := by positivity
          linarith only [hτLeAbs, hpos1]
        exact h3.trans h2
      have hZeroFinish : ∀ (vInvH : Val ℝ) (xInvE xInvH : ℝ),
          FP.ofVal .fp32 vInv = some (xInvE : ExtReal ℝ) →
          invT.hwVal unspecified envHw M0 = some vInvH →
          FP.ofVal .fp32 vInvH = some (xInvH : ExtReal ℝ) →
          |xInvH| ≤ (3 / 2 : ℝ) →
          ∃ ex hw M : ℝ, ∃ vH : Val ℝ,
            (SymTerm.app1 (.assumed sA) mulT).hwVal unspecified envHw M0 = some vH ∧
            FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧
            FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
            |ex| ≤ M ∧ M ≤ V.toField ∧ |hw - ex| ≤ outMag.mag.toField * M + outMag.abs.toField := by
        intro vInvH xInvE xInvH hofInvE hInvHw hofInvH hxInvBnd
        have hvE0 : vE = .num FTy.f32.fmt ((0 : ℝ) : ExtReal ℝ) := by
          simpa using hMulExactVal xInvE hofInvE
        subst hvE0
        have hflOH : |flushVal .fp32 ftz oH| ≤ τ.toField := (abs_flushVal_le .fp32 ftz oH).trans hoErr
        have hflInv : |flushVal .fp32 ftz xInvH| ≤ (3 / 2 : ℝ) := (abs_flushVal_le .fp32 ftz xInvH).trans hxInvBnd
        have hMulInAbs : |flushVal .fp32 ftz oH * flushVal .fp32 ftz xInvH| ≤ (3 / 2 : ℝ) * τ.toField := by
          rw [abs_mul, mul_comm]; exact mul_le_mul hflInv hflOH (abs_nonneg _) (by positivity)
        have hMulInMax : |flushVal .fp32 ftz oH * flushVal .fp32 ftz xInvH| ≤ FloatFormat.fp32.maxFinite := by
          have h1 : (3 / 2 : ℝ) * τ.toField ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (22 : ℤ) :=
            mul_le_mul_of_nonneg_left hTau22 (by positivity)
          have h2 : (3 / 2 : ℝ) * (2 : ℝ) ^ (22 : ℤ) ≤ (2 : ℝ) ^ (127 : ℤ) := by norm_num
          exact (hMulInAbs.trans (h1.trans h2)).trans (by simpa using two_zpow_le_fp32_maxFinite (kPow := 127) le_rfl)
        obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 ftz hMulInMax
        have hrRound := abs_hwFit_sub_le .f32 { ftz := ftz } hrHw hMulInMax
        have huEq : roundUnit FloatFormat.fp32 none = (2 : ℝ) ^ (-24 : ℤ) := by simp [roundUnit, FloatFormat.fp32, FloatFormat.p]
        have hfitEtaLe : fitEta FloatFormat.fp32 { ftz := ftz } ≤ (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ) := by
          have hemin : FloatFormat.fp32.emin = -126 := by decide
          have hp : FloatFormat.fp32.p = 24 := by decide
          simp only [fitEta, roundEta, hemin, hp]; split_ifs <;> norm_num
        rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, huEq] at hrRound
        have hrAbs : |rHw| ≤ outMag.abs.toField := by
          have h1 := abs_sub_abs_le_abs_sub rHw (flushVal .fp32 ftz oH * flushVal .fp32 ftz xInvH)
          have h3 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * |flushVal .fp32 ftz oH * flushVal .fp32 ftz xInvH| ≤
              (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((3 / 2 : ℝ) * τ.toField) :=
            mul_le_mul_of_nonneg_left hMulInAbs (by positivity)
          have hc : (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ) ≤ (2 : ℝ) ^ (-123 : ℤ) := by norm_num
          have hcoeff : (1 + (2 : ℝ) ^ (-24 : ℤ)) * (3 / 2 : ℝ) ≤ (2 : ℝ) * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) := by norm_num
          have h4 : (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((3 / 2 : ℝ) * τ.toField) ≤ (2 : ℝ) * τ.toField * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) := by
            have := mul_le_mul_of_nonneg_right hcoeff hτ0'; linarith only [this]
          calc |rHw|
              ≤ |flushVal .fp32 ftz oH * flushVal .fp32 ftz xInvH| +
                  |rHw - flushVal .fp32 ftz oH * flushVal .fp32 ftz xInvH| := by linarith only [h1]
            _ ≤ (1 + (2 : ℝ) ^ (-24 : ℤ)) * |flushVal .fp32 ftz oH * flushVal .fp32 ftz xInvH| +
                  fitEta FloatFormat.fp32 { ftz := ftz } := by linarith only [hrRound]
            _ ≤ (1 + (2 : ℝ) ^ (-24 : ℤ)) * ((3 / 2 : ℝ) * τ.toField) +
                  ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-150 : ℤ)) := add_le_add h3 hfitEtaLe
            _ ≤ (2 : ℝ) * τ.toField * (1 + (6 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) + (2 : ℝ) ^ (-123 : ℤ) := add_le_add h4 hc
            _ ≤ outMag.abs.toField := hτLeAbs
        exact ⟨0, rHw, 0, .num .fp32 (rHw : ExtReal ℝ), hWrapAss _ (hMulHwVal vInvH xInvH rHw hInvHw hofInvH hrHw),
          by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal], by simp, hV0', by simpa using hrAbs⟩
      cases ik with
      | rcp =>
        obtain ⟨vLE', hvLE', hfRcp⟩ := shiftVal_app1_some hnmRcp rfl hvInv
        rw [hvLE, Option.some.injEq] at hvLE'; subst hvLE'
        rw [evalVal_fun1_exact M0 .rcp { ftz := ftzRcp, approx := true } .f32 vLE,
          exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some] at hfRcp
        simp [FP.un] at hfRcp
      | selp zk =>
        obtain ⟨hTestSh, hTestHw⟩ := zeroTest_eval_agree (zk := zk) hcPosR hvLE hLHw hofLE hofLH (Or.inl ⟨rfl, rfl⟩)
        have hvInv1 : vInv = .int 1065353216 := by
          dsimp only [invT, InvKind.term] at hvInv
          cases hzk : zk.isTrueWhenZero <;> (
            simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hTestSh hvInv;
            obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvInv;
            rw [hTestSh, Option.some.injEq] at hcv; subst hcv;
            simp only [Val.int.injEq, zero_ne_one, ↓reduceIte] at hbr;
            simp [shiftVal, readExpShift, shiftEvalVal] at hbr; exact hbr.symm)
        subst hvInv1
        have hInvHw1 : invT.hwVal unspecified envHw M0 = some (.int 1065353216) := by
          dsimp only [invT, InvKind.term]
          cases hzk : zk.isTrueWhenZero <;> (
            simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hTestHw ⊢;
            simp only [SymTerm.hwVal, hTestHw, Option.bind_eq_bind, Option.bind_some,
              Val.int.injEq, zero_ne_one, ↓reduceIte])
        exact hZeroFinish (.int 1065353216) 1 1 h10 hInvHw1 h10 (by norm_num)
      | rcpSelp zk =>
        obtain ⟨hTestSh, hTestHw⟩ := zeroTest_eval_agree (zk := zk) hcPosR hvLE hLHw hofLE hofLH (Or.inl ⟨rfl, rfl⟩)
        have hnmRS : readsMath invT = false := by dsimp only [invT, InvKind.term]; cases zk.isTrueWhenZero <;> rfl
        obtain ⟨vArg, hvArg, hfRcp⟩ := shiftVal_app1_some hnmRS rfl hvInv
        have hvArg1 : vArg = .int 1065353216 := by
          cases hzk : zk.isTrueWhenZero <;> (
            simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hTestSh hvArg;
            obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvArg;
            rw [hTestSh, Option.some.injEq] at hcv; subst hcv;
            simp only [Val.int.injEq, zero_ne_one, ↓reduceIte] at hbr;
            simp [shiftVal, readExpShift, shiftEvalVal] at hbr; exact hbr.symm)
        subst hvArg1
        rw [evalVal_fun1_exact M0 .rcp { ftz := ftzRcp, approx := true } .f32 (.int 1065353216),
          exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl h10, Option.bind_some] at hfRcp
        simp only [FP.un, one_ne_zero, ↓reduceIte, inv_one, Option.map_some, Option.some.injEq] at hfRcp; subst hfRcp
        have hArgHw1 : (if zk.isTrueWhenZero then SymTerm.app3 .selp (zk.term L) (.const 1065353216) L
            else SymTerm.app3 .selp (zk.term L) L (.const 1065353216)).hwVal unspecified envHw M0 =
            some (.int 1065353216) := by
          cases hzk : zk.isTrueWhenZero <;> (
            simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hTestHw ⊢;
            simp only [SymTerm.hwVal, hTestHw, Option.bind_eq_bind, Option.bind_some,
              Val.int.injEq, zero_ne_one, ↓reduceIte])
        set y1 : ℝ := unspecified.approx1 .rcp { ftz := ftzRcp, approx := true } .f32 1
        have hWithin1 : withinUlps .fp32 1 1 y1 :=
          hisa.1 .rcp { ftz := ftzRcp, approx := true } .f32 1 1 (by simp [FP.un])
        have hy1Err := abs_sub_le_of_withinUlps .fp32 (k := 1) (by norm_num)
          (by norm_num [FloatFormat.fp32, FloatFormat.p]) (by simpa using hWithin1)
        have hy1Bnd : |y1 - 1| ≤ (1 / 4 : ℝ) := by
          rw [abs_one, mul_one] at hy1Err
          calc |y1 - 1| ≤ ((ulpRel .fp32 1 : ℚ) : ℝ) + ((ulpAbs .fp32 1 : ℚ) : ℝ) := hy1Err
            _ ≤ (4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-147 : ℤ) :=
              add_le_add ulpRel_fp32_one_le ulpAbs_fp32_one_le
            _ ≤ 1 / 4 := by norm_num
        have hy1Lo : (3 / 4 : ℝ) ≤ y1 := by have := (abs_le.mp hy1Bnd).1; linarith
        have hy1Hi : y1 ≤ (5 / 4 : ℝ) := by have := (abs_le.mp hy1Bnd).2; linarith
        have hy1Abs : |y1| ≤ (3 / 2 : ℝ) := by rw [abs_of_pos (by linarith)]; linarith
        have hy1Norm : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |y1| := by
          rw [abs_of_pos (by linarith), show FloatFormat.fp32.emin = -126 by decide]; norm_num; linarith
        have hFit1 : FP.fit .f32 { ftz := ftzRcp, approx := true } (y1 : ExtReal ℝ) = some (y1 : ExtReal ℝ) := by
          unfold FP.fit; dsimp only
          have hhs0 : (0 : ℝ) < FP.halfSubnormal .fp32 := by unfold FP.halfSubnormal; positivity
          have hhsLt : FP.halfSubnormal .fp32 < (2 : ℝ) ^ FloatFormat.fp32.emin := by
            unfold FP.halfSubnormal; exact zpow_lt_zpow_right₀ (by norm_num) (by decide)
          have hNoToZero : ¬((((none : Option FRnd) = none ∨ (none : Option FRnd) = some FRnd.rn) ∧ |y1| ≤ FP.halfSubnormal .fp32) ∨
              ((none : Option FRnd) = some .rz ∧ |y1| < 2 * FP.halfSubnormal .fp32) ∨
              ((none : Option FRnd) = some .rm ∧ 0 ≤ y1 ∧ y1 < 2 * FP.halfSubnormal .fp32) ∨
              ((none : Option FRnd) = some .rp ∧ -(2 * FP.halfSubnormal .fp32) < y1 ∧ y1 ≤ 0) ∨
              (ftzRcp = true ∧ |y1| < (if ((none : Option FRnd) = none ∨ (none : Option FRnd) = some FRnd.rn) then
                (2 : ℝ) ^ FloatFormat.fp32.emin - FP.halfSubnormal .fp32 else (2 : ℝ) ^ FloatFormat.fp32.emin))) := by
            rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · linarith only [h, hhsLt, hy1Norm]
            · cases h
            · cases h
            · cases h
            · simp only [true_or, ↓reduceIte] at h; linarith only [h, hhs0, hy1Norm]
          have hNoOver : ¬(FloatFormat.fp32.maxFinite + FP.halfUlpMax .fp32 ≤ y1) := by
            have hM : (2 : ℝ) ^ (127 : ℤ) ≤ FloatFormat.fp32.maxFinite := by
              simpa using two_zpow_le_fp32_maxFinite (kPow := 127) le_rfl
            have hp : (0 : ℝ) < FP.halfUlpMax .fp32 := by unfold FP.halfUlpMax; positivity
            have hc : (5 / 4 : ℝ) < (2 : ℝ) ^ (127 : ℤ) := by norm_num
            linarith only [hM, hp, hc, hy1Hi]
          have hNoUnder : ¬(y1 ≤ -(FloatFormat.fp32.maxFinite + FP.halfUlpMax .fp32)) := by
            have hM := maxFinite_nonneg (𝕜 := ℝ) .fp32
            have hp : (0 : ℝ) < FP.halfUlpMax .fp32 := by unfold FP.halfUlpMax; positivity
            linarith only [hM, hp, hy1Lo]
          simp only [ExtReal.toReal?_coe, FTy.fmt]
          simp only [eq_self_iff_true] at hNoToZero
          rw [if_neg hNoToZero]; simp only [hNoOver, hNoUnder, ↓reduceIte]
        have hfl1 : flushVal .fp32 ftzRcp (1 : ℝ) = 1 := by
          unfold flushVal; split_ifs with h
          · norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias] at h
          · rfl
        have hInvHw1 : invT.hwVal unspecified envHw M0 = some (.num .fp32 (y1 : ExtReal ℝ)) := by
          conv_lhs => dsimp only [invT, InvKind.term]; unfold SymTerm.hwVal
          rw [hArgHw1]; simp only [Option.bind_eq_bind, Option.bind_some]
          apply fn1_hwEvalWithInf_of_some
          simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
            elem_of_ofVal (ty := .f32) rfl h10, Option.bind_eq_bind, Option.bind_some, flushIn_coe,
            show FTy.f32.fmt = FloatFormat.fp32 from rfl, hfl1, FP.un, one_ne_zero, ↓reduceIte,
            Option.pure_def, approxLane, ExtReal.toReal?_coe]
          rw [show unspecified.approx1 .rcp { ftz := ftzRcp, approx := true } .f32 1 = y1 from rfl, hFit1]; rfl
        exact hZeroFinish (.num .fp32 (y1 : ExtReal ℝ)) 1 y1 (by simp [FTy.fmt, FP.ofVal])
          hInvHw1 (by simp [FP.ofVal]) hy1Abs
      | selpZero zk =>
        obtain ⟨hTestSh, hTestHw⟩ := zeroTest_eval_agree (zk := zk) hcPosR hvLE hLHw hofLE hofLH (Or.inl ⟨rfl, rfl⟩)
        have hvInv0 : vInv = .int 0 := by
          dsimp only [invT, InvKind.term] at hvInv
          cases hzk : zk.isTrueWhenZero <;> (
            simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hTestSh hvInv;
            obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvInv;
            rw [hTestSh, Option.some.injEq] at hcv; subst hcv;
            simp only [Val.int.injEq, zero_ne_one, ↓reduceIte] at hbr;
            simp [shiftVal, readExpShift, shiftEvalVal] at hbr; exact hbr.symm)
        subst hvInv0
        have hInvHw0 : invT.hwVal unspecified envHw M0 = some (.int 0) := by
          dsimp only [invT, InvKind.term]
          cases hzk : zk.isTrueWhenZero <;> (
            simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hTestHw ⊢;
            simp only [SymTerm.hwVal, hTestHw, Option.bind_eq_bind, Option.bind_some,
              Val.int.injEq, zero_ne_one, ↓reduceIte])
        exact hZeroFinish (.int 0) 0 0 ofVal_fp32_zero hInvHw0 ofVal_fp32_zero (by norm_num)
    · -- Case 2: `xL_E ≥ cL ≥ 1/2` and `xL_H ≥ cL ≥ 1/2`!
      have hxEHalf : (1 / 2 : ℝ) ≤ xL_E := hcHalfR.trans hxELo
      have hxHHalf : (1 / 2 : ℝ) ≤ xL_H := hcHalfR.trans hxHLo
      have hxEPos : 0 < xL_E := by linarith
      have hxHPos : 0 < xL_H := by linarith
      have hxLHMax : xL_H ≤ (2 : ℝ) ^ (30 : ℤ) := by
        have hsz := DyEst.abs_le_size hxLLo hxLHi
        have h1 := abs_sub_abs_le_abs_sub xL_H xL_E
        have h2 := mul_le_mul_of_nonneg_left hsz hL.1
        have h3 := Dy.le_sound (𝕜 := ℝ) hL20
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_pow2] at h3
        rw [abs_of_pos hxHPos] at h1; linarith
      have hLErr' : |xL_H - xL_E| ≤ eL.rel.toField * xL_E + eL.abs.toField := by
        rwa [abs_of_pos hxEPos] at hxLErr
      have hV20' : V.toField ≤ (2 : ℝ) ^ (20 : ℤ) := by simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hV20
      have hTot22' : V.toField + (V.toField * outMag.mag.toField + outMag.abs.toField) ≤ (2 : ℝ) ^ (22 : ℤ) := by
        have := Dy.le_sound (𝕜 := ℝ) hTot22; simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_pow2] using this
      have hMagChk' := Dy.le_sound (𝕜 := ℝ) hMagChk
      have hAbsChk' := Dy.le_sound (𝕜 := ℝ) hAbsChk
      simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2] at hMagChk' hAbsChk'
      obtain ⟨rcpHw, rHw, hrcpFit, hrHw, hqExAbs, hMV, hFinalErr⟩ :=
        avgNormalize_pos_core hisa ftz ftzRcp hxEHalf hxHHalf hxLHMax hκ0' hlam0' hV0' hτ0' hL.1 hL.2.1
          hdVal rfl hS0 hoES hSVW hoErr hLErr' hV20' hTot22' hMag0' hAbs0' hMagChk' hAbsChk'
      have hflLPos : flushVal .fp32 ftzRcp xL_H ≠ 0 := by
        unfold flushVal
        have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |xL_H| := by
          rw [abs_of_pos hxHPos]; norm_num [FloatFormat.fp32, FloatFormat.emin, FloatFormat.bias]; linarith
        split_ifs with h
        · linarith
        · exact hxHPos.ne'
      have hRcpHwStep : Fn1.hwEvalWithInf unspecified M0 (.fun1 .rcp { ftz := ftzRcp, approx := true } .f32) vLH =
          some (.num .fp32 (rcpHw : ExtReal ℝ)) := by
        apply fn1_hwEvalWithInf_of_some
        simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
          elem_of_ofVal (ty := .f32) rfl hofLH, Option.bind_eq_bind, Option.bind_some, flushIn_coe,
          show FTy.f32.fmt = FloatFormat.fp32 from rfl, Bool.not_true, FP.un,
          hflLPos, Option.pure_def, approxLane, ExtReal.toReal?_coe, hrcpFit, Option.map_some]
      have hRcpEval : shiftVal S.shiftSites unspecified envS envHw M0
            (.app1 (.fun1 .rcp { ftz := ftzRcp, approx := true } .f32) L) =
            some (.num .fp32 ((xL_E⁻¹ : ℝ) : ExtReal ℝ)) ∧
          (SymTerm.app1 (.fun1 .rcp { ftz := ftzRcp, approx := true } .f32) L).hwVal unspecified envHw M0 =
            some (.num .fp32 (rcpHw : ExtReal ℝ)) := by
        constructor
        · simp only [shiftVal, readExpShift_of_readsMath_false hnmRcp rfl, readExpShiftChildren,
            shiftEvalVal, Option.bind_eq_bind]
          change (shiftVal S.shiftSites unspecified envS envHw M0 L).bind
            (Fn1.evalVal M0 (.fun1 .rcp { ftz := ftzRcp, approx := true } .f32)) = _
          rw [hvLE, Option.bind_some, evalVal_fun1_exact M0 .rcp { ftz := ftzRcp, approx := true } .f32 vLE,
            exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some]
          simp [FP.un, hxEPos.ne', FTy.fmt]
        · conv_lhs => unfold SymTerm.hwVal
          rw [hLHw, Option.bind_eq_bind, Option.bind_some]; exact hRcpHwStep
      have hInvRcp : vInv = .num .fp32 ((xL_E⁻¹ : ℝ) : ExtReal ℝ) ∧
          invT.hwVal unspecified envHw M0 = some (.num .fp32 (rcpHw : ExtReal ℝ)) := by
        cases ik with
        | rcp =>
          dsimp only [invT, InvKind.term] at hvInv ⊢
          rw [hRcpEval.1, Option.some.injEq] at hvInv; exact ⟨hvInv.symm, hRcpEval.2⟩
        | selp zk | selpZero zk =>
          obtain ⟨hTestSh, hTestHw⟩ := zeroTest_eval_agree (zk := zk) hcPosR hvLE hLHw hofLE hofLH (Or.inr ⟨hxELo, hxHLo⟩)
          have hxEne : xL_E ≠ 0 := hxEPos.ne'
          simp only [hxEne, ↓reduceIte] at hTestSh hTestHw
          dsimp only [invT, InvKind.term] at hvInv ⊢
          cases hzk : zk.isTrueWhenZero with
          | true =>
            simp only [hzk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTestSh hTestHw hvInv ⊢
            obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvInv
            rw [hTestSh, Option.some.injEq] at hcv; subst hcv
            simp only [Val.int.injEq, zero_ne_one, ↓reduceIte] at hbr
            rw [hRcpEval.1, Option.some.injEq] at hbr
            refine ⟨hbr.symm, ?_⟩
            simp only [SymTerm.hwVal, hTestHw, Option.bind_eq_bind, Option.bind_some, Val.int.injEq,
              zero_ne_one, ↓reduceIte]
            exact hRcpEval.2
          | false =>
            simp only [hzk, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hTestSh hTestHw hvInv ⊢
            obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvInv
            rw [hTestSh, Option.some.injEq] at hcv; subst hcv
            simp only [↓reduceIte] at hbr
            rw [hRcpEval.1, Option.some.injEq] at hbr
            refine ⟨hbr.symm, ?_⟩
            simp only [SymTerm.hwVal, hTestHw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
            exact hRcpEval.2
        | rcpSelp zk =>
          obtain ⟨hTestSh, hTestHw⟩ := zeroTest_eval_agree (zk := zk) hcPosR hvLE hLHw hofLE hofLH (Or.inr ⟨hxELo, hxHLo⟩)
          have hxEne : xL_E ≠ 0 := hxEPos.ne'
          simp only [hxEne, ↓reduceIte] at hTestSh hTestHw
          have hnmRS : readsMath invT = false := by dsimp only [invT, InvKind.term]; cases zk.isTrueWhenZero <;> rfl
          obtain ⟨vArg, hvArg, hfRcp⟩ := shiftVal_app1_some hnmRS rfl hvInv
          have hArgEq : vArg = vLE ∧
              (if zk.isTrueWhenZero then SymTerm.app3 .selp (zk.term L) (.const 1065353216) L
               else SymTerm.app3 .selp (zk.term L) L (.const 1065353216)).hwVal unspecified envHw M0 = some vLH := by
            cases hzk : zk.isTrueWhenZero with
            | true =>
              simp only [hzk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTestSh hTestHw hvArg ⊢
              obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvArg
              rw [hTestSh, Option.some.injEq] at hcv; subst hcv
              simp only [Val.int.injEq, zero_ne_one, ↓reduceIte] at hbr
              rw [hvLE, Option.some.injEq] at hbr
              exact ⟨hbr.symm, by simp [SymTerm.hwVal, hTestHw, hLHw]⟩
            | false =>
              simp only [hzk, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hTestSh hTestHw hvArg ⊢
              obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvArg
              rw [hTestSh, Option.some.injEq] at hcv; subst hcv
              simp only [↓reduceIte] at hbr
              rw [hvLE, Option.some.injEq] at hbr
              exact ⟨hbr.symm, by simp [SymTerm.hwVal, hTestHw, hLHw]⟩
          obtain ⟨hvArgEq, hArgHw⟩ := hArgEq
          rw [hvArgEq] at hfRcp
          rw [evalVal_fun1_exact M0 .rcp { ftz := ftzRcp, approx := true } .f32 vLE,
            exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofLE, Option.bind_some] at hfRcp
          simp only [FP.un, hxEPos.ne', ↓reduceIte, Option.map_some, Option.some.injEq] at hfRcp
          refine ⟨hfRcp.symm, ?_⟩
          conv_lhs => dsimp only [invT, InvKind.term]; unfold SymTerm.hwVal
          rw [hArgHw, Option.bind_eq_bind, Option.bind_some]; exact hRcpHwStep
      obtain ⟨rfl, hInvHw⟩ := hInvRcp
      have hvEeq := hMulExactVal (xL_E⁻¹) (by simp [FP.ofVal])
      subst hvEeq
      have hMulHw := hMulHwVal (.num .fp32 (rcpHw : ExtReal ℝ)) rcpHw rHw hInvHw (by simp [FP.ofVal]) hrHw
      exact ⟨oE * xL_E⁻¹, rHw, S_m / xL_E, .num .fp32 (rHw : ExtReal ℝ), hWrapAss _ hMulHw,
        by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal], hqExAbs, hMV, hFinalErr⟩
  constructor
  · refine ⟨hOutRel0, hOutAbs0, fun vE hvE => ?_⟩
    obtain ⟨ex, hw, M, vH, hHw, hofE, hofH, hexM, hMV, hErr⟩ := hMagV.2.2.2 vE hvE
    obtain ⟨hexL, hexR⟩ := abs_le.mp (hexM.trans hMV)
    refine ⟨ex, hw, vH, hHw, hofE, hofH, hOutLo'.trans hexL, hexR.trans hOutHi', ?_⟩
    have hm1 : outMag.mag.toField * M ≤ outMag.mag.toField * V.toField := mul_le_mul_of_nonneg_left hMV hMag0'
    have hm2 : 0 ≤ outDy.rel.toField * |ex| := mul_nonneg hOutRel0 (abs_nonneg ex)
    linarith only [hErr, hm1, hm2, hDyAbs']
  · refine ⟨hMag0', hAbs0', hV0'.trans hVHi', fun vE hvE => ?_⟩
    obtain ⟨ex, hw, M, vH, hHw, hofE, hofH, hexM, hMV, hErr⟩ := hMagV.2.2.2 vE hvE
    exact ⟨ex, hw, M, vH, hHw, hofE, hofH, hexM, hMV.trans hVHi', hErr⟩

/-- Rule: weighted-average output normalization `assumed sA (mul.ftz o inv)` where
`(sA, o, L) ∈ S.averageSites`, `L = assumed sL xL`, `(sL, cL, xL) ∈ S.zeroOrAtLeastSites` (`cL ≥ 1/2`),
`inv` is `ik.term ftz L` (`rcp(L)`, `selp (L == 0 [|| L != L]) 1.0 (rcp L)`, or `rcp(selp ...)`).
Outputs BOTH `ShiftDyHolds outDy` and `ShiftMagHolds outMag`! -/
theorem rule_shift_avgNormalize {S : KernelNumericsSummary} {ftz : Bool}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ} {M0 : Mem ℝ}
    (hZ : S.ZeroOrAtLeastShift unspecified envS0 envHw0 M0)
    (hAvgS : S.AverageShift unspecified envS0 envHw0 envW0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {sA sL : Nat} {cL : ℚ} {o xL : SymTerm} {ik : InvKind}
    (hsANotShift : S.shiftSites.contains sA = false)
    (hmemAvg : (sA, o, .app1 (.assumed sL) xL) ∈ S.averageSites)
    (hmemZ : (sL, cL, xL) ∈ S.zeroOrAtLeastSites)
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) o (ik.term ftz (.app1 (.assumed sL) xL))) = false)
    (hnmRcp : readsMath (.app1 (.fun1 .rcp { ftz := ftz, approx := true } .f32) (.app1 (.assumed sL) xL)) = false)
    {κ lam V τ Lm : Dy} {eL outDy : DyEst} {outMag : MagDyEst}
    (hchk : checkAvgNormalize cL κ lam V τ eL outDy outMag = true)
    (ho : AvgHolds S.shiftSites κ lam V τ Lm unspecified envS envHw envW0 M0 o)
    (hL : ShiftDyHolds S.shiftSites eL unspecified envS envHw M0 .fp32 (.app1 (.assumed sL) xL)) :
    ShiftDyHolds S.shiftSites outDy unspecified envS envHw M0 .fp32
      (.app1 (.assumed sA) (.app2 (.fbin .mul { ftz := ftz } .f32) o (ik.term ftz (.app1 (.assumed sL) xL)))) ∧
    ShiftMagHolds S.shiftSites outMag unspecified envS envHw M0 .fp32
      (.app1 (.assumed sA) (.app2 (.fbin .mul { ftz := ftz } .f32) o (ik.term ftz (.app1 (.assumed sL) xL)))) :=
  rule_shift_avgNormalize_ext (ftz := ftz) (ftzRcp := ftz) (comm := false)
    hisa hZ hAvgS hagS hagH hsh hth hsANotShift hmemAvg hmemZ hnmMul hnmRcp hchk ho hL

/-- Rule: float range cut (`Spec.KernelAssert.exactRange` on float expressions, e.g. `flash_bwd`'s
`P ∈ [0, 1 + 1/1024]`): intersects `ShiftDyHolds` exact interval `[lo, hi]` with `[aLo, aHi]`. -/
theorem rule_shift_assumedFloatRange {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hFR : S.AssumedFloatRangesHold unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {s : Nat} {F : FloatFormat} {aLo aHi : ℚ} {a : SymTerm} {eIn out : DyEst}
    (hsNotShift : S.shiftSites.contains s = false)
    (hmem : (s, F, aLo, aHi, a) ∈ S.assumedFloatRanges)
    (hchk : (out.valid && eIn.rel.le out.rel && eIn.abs.le out.abs &&
      out.lo.leRat aLo && Dy.ratLe aHi out.hi) = true)
    (ha : ShiftDyHolds S.shiftSites eIn unspecified envS envHw M0 F a) :
    ShiftDyHolds S.shiftSites out unspecified envS envHw M0 F (.app1 (.assumed s) a) := by
  simp only [Bool.and_eq_true, DyEst.valid] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hORel0, hOAbs0⟩, _⟩, hRelLe⟩, hAbsLe⟩, hLoLe⟩, hHiLe⟩ := hchk
  refine ⟨Dy.nonneg_sound hORel0, Dy.nonneg_sound hOAbs0, fun vE hvE => ?_⟩
  obtain ⟨xR, hofR, hxLoR, hxHiR⟩ := hFR s F aLo aHi a hmem envS envHw hagS hagH hsh hth vE hvE
  have hShEq : shiftVal S.shiftSites unspecified envS envHw M0 (.app1 (.assumed s) a) =
      shiftVal S.shiftSites unspecified envS envHw M0 a := by
    simp only [shiftVal, readExpShift_assumed_notMem hsNotShift, shiftEvalVal, hsNotShift,
      Bool.false_eq_true, ↓reduceIte]
  rw [hShEq] at hvE
  obtain ⟨ex, hw, vH, hHwA, hofE, hofH, _, _, hErr⟩ := ha.2.2 vE hvE
  rw [hofE, Option.some.injEq] at hofR
  have hxEq : ex = xR := WithTop.coe_inj.mp (WithBot.coe_inj.mp hofR)
  subst hxEq
  have hHw : (SymTerm.app1 (.assumed s) a).hwVal unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hHwA, Option.bind_eq_bind, Option.bind_some, Fn1.hwEvalWithInf,
      Fn1.hwEval, Fn1.evalVal]
  refine ⟨ex, hw, vH, hHw, hofE, hofH, (Dy.leRat_sound hLoLe).trans hxLoR, hxHiR.trans (Dy.ratLe_sound hHiLe), ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := ℝ) hRelLe) (abs_nonneg ex)
  have h2 := Dy.le_sound (𝕜 := ℝ) hAbsLe
  linarith

end EpilogueRules

/-! ## 9. Decidable Step Combinators for Zero-Tactic `WriteFits` Replay -/

section StepCombinators

/-- Decidable log upper bound: `Real.log ((5/4) * 2^k) ≤ (k + 1) * dyLn2HiTight ≤ logSmax`. -/
theorem log_five_fourths_pow2_le {k : ℕ} {logSmax : Dy}
    (hchk : ((Dy.ofInt (k + 1)).mul dyLn2HiTight).le logSmax = true) :
    Real.log ((5 / 4 : ℝ) * (Dy.pow2 (k : ℤ)).toField) ≤ logSmax.toField := by
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : (5 / 4 : ℝ) * (Dy.pow2 (k : ℤ)).toField ≤ (2 : ℝ) ^ (k + 1) := by
    rw [Dy.toField_pow2, zpow_natCast, pow_succ]; linarith
  have h2 : Real.log ((5 / 4 : ℝ) * (Dy.pow2 (k : ℤ)).toField) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log ((5 / 4 : ℝ) * (Dy.pow2 (k : ℤ)).toField)
        ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log (by rw [Dy.toField_pow2, zpow_natCast]; positivity) h1
      _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 1)
  have h3 : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((k + 1 : ℕ) : ℝ) * dyLn2HiTight.toField :=
    mul_le_mul_of_nonneg_left ((le_of_lt ln2_lt).trans ln2_le_dyLn2HiTight) (Nat.cast_nonneg _)
  have h4 : ((k + 1 : ℕ) : ℝ) * dyLn2HiTight.toField ≤ logSmax.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) hchk
    simpa only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] using h
  exact (h2.trans h3).trans h4

/-- Prove `hkLe` for `rule_shift_{rowSum,avgMma,max}FoldCall` directly from `evalIntIv_nonneg64_sound`
when `f.trips = some kArg` and `noLocalVars kArg = true`. -/
theorem foldCall_hkLe_of_trips {S : KernelNumericsSummary} {N_max : ℕ}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm}
    (htrips : f.trips = some kArg)
    (hnoLoc : noLocalVars kArg = true)
    (hpure : isPureIntW S .w64 kArg = true)
    (hchk : decide (0 ≤ (evalIntIv S .w64 true kArg).1 ∧ (evalIntIv S .w64 true kArg).2 ≤ (N_max : ℤ) ∧
      (N_max : ℤ) < 2 ^ 63) = true) :
    ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n := by
  simp only [decide_eq_true_eq] at hchk
  intro kv hkv
  have h0n : 0 ≤ kv ∧ kv ≤ (N_max : ℤ) :=
    evalIntIv_nonneg64_sound hparams hint hagH hpure
      (by simp only [decide_eq_true_eq]; exact ⟨hchk.1, hchk.2.1, le_refl 0, hchk.2.2⟩) hkv
  refine ⟨h0n.1, h0n.2, fun tv _ j hj n hn => ?_⟩
  rw [htrips, Option.bind_some] at hn
  rw [evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl envHw0).envAt f.depth tv j) hnoLoc] at hn
  rw [evalVal_eq_of_noLocalVars hagH hnoLoc] at hkv
  rw [hkv, Option.some.injEq, Val.int.injEq] at hn
  omega

/-- Whether `t` is an integer-valued predicate expression (`setp`, `pbin`, `zcmp`), which always
evaluates to `.int _` whenever its `evalVal` is `some`. -/
def isIntCond : SymTerm → Bool
  | .app2 (.setp _ _) _ _ | .app2 (.pbin _) _ _ | .app2 (.zcmp _) _ _ => true
  | _ => false

private theorem isIntCond_isPureIntW {S : KernelNumericsSummary} {c : SymTerm}
    (h : isIntCond c = true) : isPureIntW S .w32 c = true := by
  cases c with
  | app2 f a b => cases f <;> simp [isIntCond] at h ⊢ <;> rfl
  | _ => simp [isIntCond] at h

/-- Whether predicate `t` is guaranteed to evaluate to an integer `≠ 1` given `neg` (each known to
evaluate to an integer `≠ 1` along the current `selp` else-branch path). -/
def isPathFalse (neg : List SymTerm) : SymTerm → Bool
  | .app2 (.pbin .or) p q => isPathFalse neg p && isPathFalse neg q
  | t => neg.any (symTermEq · t)

private theorem isPathFalse_sound {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {neg : List SymTerm} {t : SymTerm}
    (hneg : ∀ p ∈ neg, ∃ z : ℤ, p.evalVal env M0 = some (.int z) ∧ z ≠ 1)
    (ht : isPathFalse neg t = true) :
    ∃ z : ℤ, t.evalVal env M0 = some (.int z) ∧ z ≠ 1 := by
  induction t with
  | app2 f p q ihp ihq =>
    cases f with
    | pbin op =>
      cases op with
      | or =>
        simp only [isPathFalse, Bool.and_eq_true] at ht
        obtain ⟨zp, hzp, hneP⟩ := ihp ht.1
        obtain ⟨zq, hzq, hneQ⟩ := ihq ht.2
        refine ⟨0, ?_, by omega⟩
        simp only [SymTerm.evalVal, hzp, hzq, Option.bind_eq_bind, Option.bind_some,
          Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
          Option.some.injEq, Val.int.injEq]
        have h1 : (zp == 1) = false := beq_false_of_ne hneP
        have h2 : (zq == 1) = false := beq_false_of_ne hneQ
        simp [h1, h2]
      | _ =>
        simp only [isPathFalse, List.any_eq_true] at ht
        obtain ⟨p0, hp0, heq⟩ := ht
        rw [← symTermEq_eq heq]; exact hneg p0 hp0
    | _ =>
      simp only [isPathFalse, List.any_eq_true] at ht
      obtain ⟨p0, hp0, heq⟩ := ht
      rw [← symTermEq_eq heq]; exact hneg p0 hp0
  | _ =>
    simp only [isPathFalse, List.any_eq_true] at ht
    obtain ⟨p0, hp0, heq⟩ := ht
    rw [← symTermEq_eq heq]; exact hneg p0 hp0

/-- Whether `t` is guaranteed to produce a canonical 32-bit unsigned integer representative
`0 ≤ z < 2^32` whenever `t.evalVal env M0 = some (.int z)`, optionally using parameter /
special-register ranges from `S?`. -/
def isMod32With (S? : Option KernelNumericsSummary) : SymTerm → Bool
  | .const z => decide (0 ≤ z ∧ z < 2 ^ 32)
  | .var (.param off .w32) =>
    match S? with
    | some S =>
      match S.intParamRange off .w32 with
      | some (lo, hi) => decide (0 ≤ lo ∧ hi < 2 ^ 32)
      | none => false
    | none => false
  | .var (.sreg r) =>
    match S? with
    | some S =>
      match S.sregRanges.find? (fun (r', _, _) => r' == r) with
      | some (_, lo, hi) => decide (0 ≤ lo ∧ hi < 2 ^ 32)
      | none => false
    | none => false
  | .app1 (.iun _ ty) _ => ty.width == .w32
  | .app1 (.assumed _) a => isMod32With S? a
  | .app2 (.ibin op ty) _ _ => isArithIBin op && ty.width == .w32
  | .app2 (.shr ty) _ _ => ty.basic == .s && ty.width == .w32
  | .app3 .selp _ a b => isMod32With S? a && isMod32With S? b
  | _ => false

def isMod32 : SymTerm → Bool := isMod32With none

private theorem isMod32With_sound {S? : Option KernelNumericsSummary}
    {envHw0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hS : ∀ S', S? = some S' → S'.ParamsWithin envHw0 M0)
    (hagree : EnvGlobalAgree envHw0 env) :
    ∀ {t : SymTerm} {v : Val ℝ}, isMod32With S? t = true → t.evalVal env M0 = some v →
      ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32
  | .const c, v, hm, hv => by
    simp only [isMod32With, decide_eq_true_eq] at hm
    simp only [SymTerm.evalVal, Option.some.injEq] at hv
    exact ⟨c, hv.symm, hm.1, hm.2⟩
  | .var w, v, hm, hv => by
    cases w with
    | param off wd =>
      cases wd with
      | w32 =>
        cases hS' : S? with
        | none => simp [isMod32With, hS'] at hm
        | some S' =>
          simp only [isMod32With, hS'] at hm
          cases hr : S'.intParamRange off .w32 with
          | none => simp [hr] at hm
          | some p =>
            rcases p with ⟨lo, hi⟩
            rw [hr] at hm
            simp only [decide_eq_true_eq] at hm
            have hp := (hS S' hS').of_agree hagree
            obtain ⟨n, rfl, hlo, hhi⟩ := hp.2.1 off .w32 lo hi hr v hv
            exact ⟨n, rfl, by omega, by omega⟩
      | _ => simp [isMod32With] at hm
    | sreg r =>
      cases hS' : S? with
      | none => simp [isMod32With, hS'] at hm
      | some S' =>
        simp only [isMod32With, hS'] at hm
        cases hr : S'.sregRanges.find? (fun (r', _, _) => r' == r) with
        | none => simp [hr] at hm
        | some triple =>
          rcases triple with ⟨r', lo, hi⟩
          rw [hr] at hm
          simp only [decide_eq_true_eq] at hm
          have hmem := List.mem_of_find?_eq_some hr
          have hreq : r' = r := beq_iff_eq.mp (by simpa using List.find?_some hr)
          subst hreq
          have hp := (hS S' hS').of_agree hagree
          obtain ⟨n, rfl, hlo, hhi⟩ := hp.2.2.1 r' lo hi hmem v hv
          exact ⟨n, rfl, by omega, by omega⟩
    | _ => simp [isMod32With] at hm
  | .app1 f a, v, hm, hv => by
    cases f with
    | iun op ty =>
      simp only [isMod32With, beq_iff_eq] at hm
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, _, hf⟩ := hv
      obtain ⟨z, rfl, hz0, hz1⟩ := fn1_iun_evalVal_int hf
      rw [hm] at hz1; exact ⟨z, rfl, hz0, hz1⟩
    | assumed s =>
      simp only [isMod32With] at hm
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, ha, hf⟩ := hv
      simp only [Fn1.evalVal, Option.some.injEq] at hf; subst hf
      exact isMod32With_sound hS hagree hm ha
    | _ => simp [isMod32With] at hm
  | .app2 f a b, v, hm, hv => by
    cases f with
    | ibin op ty =>
      simp only [isMod32With, Bool.and_eq_true, beq_iff_eq] at hm
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, _, vb, _, hf⟩ := hv
      obtain ⟨z, rfl, hz0, hz1⟩ := fn2_ibin_arith_evalVal_int hm.1 hf
      rw [hm.2] at hz1; exact ⟨z, rfl, hz0, hz1⟩
    | shr ty =>
      simp only [isMod32With, Bool.and_eq_true, beq_iff_eq] at hm
      cases ty with
      | mk bas wd =>
        dsimp only at hm
        obtain ⟨rfl, rfl⟩ := hm
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, _, vb, _, hf⟩ := hv
        exact fn2_shr_signed_evalVal_int hf
    | _ => simp [isMod32With] at hm
  | .app3 f c a b, v, hm, hv => by
    cases f with
    | selp =>
      simp only [isMod32With, Bool.and_eq_true] at hm
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨vc, _, hbr⟩ := hv
      split_ifs at hbr
      · exact isMod32With_sound hS hagree hm.1 hbr
      · exact isMod32With_sound hS hagree hm.2 hbr
    | _ => simp [isMod32With] at hm
  | .unknown, _, hm, _ => by simp [isMod32With] at hm

private def checkSDivBiasWith (S? : Option KernelNumericsSummary) (k : ℤ) (x b : SymTerm) :
    Option (SymTerm × ℤ) :=
  match b with
  | .app2 (.shr { basic := .u, width := .w32 })
      (.app2 (.shr { basic := .s, width := .w32 }) x' (.const s))
      (.const r) =>
    if decide (1 ≤ k ∧ k < 31 ∧ r = 32 - k ∧ k - 1 ≤ s ∧ s < 32) &&
       isMod32With S? x && symTermEq x x'
    then some (x, k) else none
  | _ => none

/-- Match the standard 32-bit compiler signed division-by-`2^k` idiom (Hacker's Delight 10-1):
`shr.s32 (add.s32 x (shr.u32 (shr.s32 x s) (32 - k))) k` (or with commuted `add.s32` operands)
for `1 ≤ k < 31`, `k - 1 ≤ s < 32`, and `isMod32With S? x = true`. -/
def matchSDivPow2W32With (S? : Option KernelNumericsSummary) : SymTerm → Option (SymTerm × ℤ)
  | .app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) lhs rhs)
      (.const k) =>
    match checkSDivBiasWith S? k lhs rhs with
    | some p => some p
    | none => checkSDivBiasWith S? k rhs lhs
  | _ => none

def matchSDivPow2W32 : SymTerm → Option (SymTerm × ℤ) := matchSDivPow2W32With none

private theorem sdiv_pow2_w32_arith {z k s : ℤ}
    (hz0 : 0 ≤ z) (hz32 : z < 2 ^ 32)
    (hk1 : 1 ≤ k) (hk31 : k < 31)
    (hs1 : k - 1 ≤ s) (hs32 : s < 32) :
    let x := toSigned .w32 z
    let bias := ((x / 2 ^ s.toNat) % 2 ^ 32) / 2 ^ (32 - k).toNat
    (toSigned .w32 ((x + bias) % 2 ^ 32) / 2 ^ k.toNat) % 2 ^ 32 =
    (x.tdiv (2 ^ k.toNat)) % 2 ^ 32 := by
  dsimp only
  set kn : ℕ := k.toNat
  set sn : ℕ := s.toNat
  set rn : ℕ := (32 - k).toNat
  have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hsn : (sn : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hrn : (rn : ℤ) = 32 - k := Int.toNat_of_nonneg (by omega)
  have hkn1 : 1 ≤ kn := by omega
  have hkn31 : kn < 31 := by omega
  have hsn32 : sn < 32 := by omega
  have hrnEq : rn = 32 - kn := by omega
  have hkr : kn + rn = 32 := by omega
  have h31s : 31 - sn ≤ rn := by omega
  have hpowK_pos : (0 : ℤ) < 2 ^ kn := by positivity
  have hpowS_pos : (0 : ℤ) < 2 ^ sn := by positivity
  have hpowR_pos : (0 : ℤ) < 2 ^ rn := by positivity
  have hpowK_lt : (2 : ℤ) ^ kn < 2 ^ 31 := by
    exact pow_lt_pow_right₀ (by norm_num) hkn31
  have hpowKR : (2 : ℤ) ^ kn * 2 ^ rn = 2 ^ 32 := by
    rw [← pow_add, hkr]
  have hpow31S : (2 : ℤ) ^ (31 - sn) ≤ 2 ^ rn := by
    exact pow_le_pow_right₀ (by norm_num) h31s
  have hpow31Eq : (2 : ℤ) ^ (31 - sn) * 2 ^ sn = 2 ^ 31 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  unfold toSigned
  simp only [Width.bits]
  by_cases hzSign : (2 : ℤ) ^ 31 ≤ z
  · -- Negative signed 32-bit value: `x = z - 2^32 ∈ [-2^31, -1]`
    have hNeg : z - 2 ^ 32 < 0 := by omega
    have hGeMin : -(2 ^ 31 : ℤ) ≤ z - 2 ^ 32 := by omega
    have hqNeg : (z - 2 ^ 32) / 2 ^ sn ≤ -1 := by
      rw [Int.ediv_le_iff_le_mul hpowS_pos]; omega
    have hqLo : -((2 : ℤ) ^ (31 - sn)) ≤ (z - 2 ^ 32) / 2 ^ sn := by
      rw [Int.le_ediv_iff_mul_le hpowS_pos]
      have : -((2 : ℤ) ^ (31 - sn)) * 2 ^ sn = -(2 ^ 31) := by linarith
      linarith
    have hmodQ : ((z - 2 ^ 32) / 2 ^ sn) % 2 ^ 32 = (z - 2 ^ 32) / 2 ^ sn + 2 ^ 32 := by
      have h1 : 0 ≤ (z - 2 ^ 32) / 2 ^ sn + 2 ^ 32 := by linarith [show (2 : ℤ) ^ (31 - sn) ≤ 2 ^ 31 from pow_le_pow_right₀ (by norm_num) (by omega)]
      have h2 : (z - 2 ^ 32) / 2 ^ sn + 2 ^ 32 < 2 ^ 32 := by omega
      rw [← Int.add_emod_right, Int.emod_eq_of_lt h1 h2]
    have hBias : (((z - 2 ^ 32) / 2 ^ sn) % 2 ^ 32) / 2 ^ rn = 2 ^ kn - 1 := by
      rw [hmodQ]
      have hlo : (2 ^ kn - 1 : ℤ) * 2 ^ rn ≤ (z - 2 ^ 32) / 2 ^ sn + 2 ^ 32 := by nlinarith
      have hhi : (z - 2 ^ 32) / 2 ^ sn + 2 ^ 32 < ((2 ^ kn - 1 : ℤ) + 1) * 2 ^ rn := by nlinarith
      have hge : (2 ^ kn - 1 : ℤ) ≤ ((z - 2 ^ 32) / 2 ^ sn + 2 ^ 32) / 2 ^ rn :=
        (Int.le_ediv_iff_mul_le hpowR_pos).2 hlo
      have hlt : ((z - 2 ^ 32) / 2 ^ sn + 2 ^ 32) / 2 ^ rn < (2 ^ kn - 1 : ℤ) + 1 :=
        (Int.ediv_lt_iff_lt_mul hpowR_pos).2 hhi
      omega
    have hSumSign : toSigned .w32 ((z - 2 ^ 32 + (2 ^ kn - 1)) % 2 ^ 32) = z - 2 ^ 32 + (2 ^ kn - 1) := by
      unfold toSigned; simp only [Width.bits]
      by_cases hs0 : 0 ≤ z - 2 ^ 32 + (2 ^ kn - 1)
      · rw [Int.emod_eq_of_lt hs0 (by omega)]
        split_ifs <;> omega
      · have hsMod : (z - 2 ^ 32 + (2 ^ kn - 1)) % 2 ^ 32 = z - 2 ^ 32 + (2 ^ kn - 1) + 2 ^ 32 := by
          rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hsMod]
        split_ifs <;> omega
    simp only [hzSign, ↓reduceIte, hBias]
    rw [show (if (2 : ℤ) ^ 31 ≤ (z - 2 ^ 32 + (2 ^ kn - 1)) % 2 ^ 32 then
        (z - 2 ^ 32 + (2 ^ kn - 1)) % 2 ^ 32 - 2 ^ 32
      else (z - 2 ^ 32 + (2 ^ kn - 1)) % 2 ^ 32) =
      toSigned .w32 ((z - 2 ^ 32 + (2 ^ kn - 1)) % 2 ^ 32) from rfl, hSumSign]
    -- Show `(x + (d - 1)) / d = x.tdiv d` for `x < 0` and `d > 0`
    have htdiv : (z - 2 ^ 32 + (2 ^ kn - 1)) / 2 ^ kn = (z - 2 ^ 32).tdiv (2 ^ kn) := by
      set x := z - 2 ^ 32
      set d := (2 : ℤ) ^ kn
      have hdiv_mod := Int.mul_ediv_add_emod (-x) d
      have hmod0 := Int.emod_nonneg (-x) (by omega : d ≠ 0)
      have hmodLt := Int.emod_lt_of_pos (-x) hpowK_pos
      have hqt : x.tdiv d = -((-x) / d) := by
        have h := Int.neg_tdiv (-x) d
        rw [neg_neg] at h
        rw [h, Int.tdiv_eq_ediv_of_nonneg (by omega)]
      rw [hqt]
      have hlo : (-((-x) / d)) * d ≤ x + (d - 1) := by nlinarith
      have hhi : x + (d - 1) < (-((-x) / d) + 1) * d := by nlinarith
      have hge : -((-x) / d) ≤ (x + (d - 1)) / d := (Int.le_ediv_iff_mul_le hpowK_pos).2 hlo
      have hlt : (x + (d - 1)) / d < -((-x) / d) + 1 := (Int.ediv_lt_iff_lt_mul hpowK_pos).2 hhi
      omega
    rw [htdiv]
  · -- Non-negative signed 32-bit value: `x = z ∈ [0, 2^31)`
    simp only [hzSign, ↓reduceIte]
    have hq0 : 0 ≤ z / 2 ^ sn := Int.ediv_nonneg hz0 (by positivity)
    have hqLt : z / 2 ^ sn < 2 ^ (31 - sn) := by
      rw [Int.ediv_lt_iff_lt_mul hpowS_pos]; linarith
    have hmodQ : (z / 2 ^ sn) % 2 ^ 32 = z / 2 ^ sn :=
      Int.emod_eq_of_lt hq0 (by linarith [show (2 : ℤ) ^ (31 - sn) ≤ 2 ^ 31 from pow_le_pow_right₀ (by norm_num) (by omega)])
    have hBias : ((z / 2 ^ sn) % 2 ^ 32) / 2 ^ rn = 0 := by
      rw [hmodQ]
      exact Int.ediv_eq_zero_of_lt hq0 (lt_of_lt_of_le hqLt hpow31S)
    rw [hBias, add_zero, Int.emod_eq_of_lt hz0 hz32]
    simp only [hzSign, ↓reduceIte]
    rw [Int.tdiv_eq_ediv_of_nonneg hz0]

private theorem evalVal_matchSDivPow2W32With {S? : Option KernelNumericsSummary}
    {envHw0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hS : ∀ S', S? = some S' → S'.ParamsWithin envHw0 M0)
    (hagree : EnvGlobalAgree envHw0 env)
    {t x : SymTerm} {k : ℤ}
    (hm : matchSDivPow2W32With S? t = some (x, k)) :
    t.evalVal env M0 =
      (SymTerm.app2 (.ibin .div { basic := .s, width := .w32 }) x (.const ((2 : ℤ) ^ k.toNat))).evalVal env M0 := by
  have hEval : ∀ (u v : SymTerm) (k' : ℤ),
      checkSDivBiasWith S? k' u v = some (x, k) →
      ∀ (comm : Bool),
      (SymTerm.app2 (.shr { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (if comm then v else u) (if comm then u else v))
        (.const k')).evalVal env M0 =
      (SymTerm.app2 (.ibin .div { basic := .s, width := .w32 }) x (.const ((2 : ℤ) ^ k.toNat))).evalVal env M0 := by
    intro u v k' hcb comm
    unfold checkSDivBiasWith at hcb
    cases v with
    | app2 fv va vb =>
      cases fv with
      | shr tyu =>
        cases tyu with
        | mk bu wu =>
          cases bu <;> cases wu <;> try (simp at hcb)
          cases va with
          | app2 fvs vx vs =>
            cases fvs with
            | shr tys =>
              cases tys with
              | mk bs ws =>
                cases bs <;> cases ws <;> try (simp at hcb)
                cases vs with
                | const s =>
                  cases vb with
                  | const r =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb
                    split_ifs at hcb with hc
                    simp only [Option.some.injEq, Prod.mk.injEq] at hcb
                    obtain ⟨rfl, rfl⟩ := hcb
                    obtain ⟨⟨⟨hk1, hk31, rfl, hs1, hs32⟩, hmod⟩, hxeq⟩ := hc
                    have hxe := symTermEq_eq hxeq; subst hxe
                    cases hx : u.evalVal env M0 with
                    | none => cases comm <;> simp [SymTerm.evalVal, hx]
                    | some vxVal =>
                      obtain ⟨z, rfl, hz0, hz32⟩ := isMod32With_sound hS hagree hmod hx
                      have hminS : min s.toNat 32 = s.toNat := Nat.min_eq_left (by omega)
                      have hminR : min (32 - k').toNat 32 = (32 - k').toNat := Nat.min_eq_left (by omega)
                      have hminK : min k'.toNat 32 = k'.toNat := Nat.min_eq_left (by omega)
                      have hpowK_lt31 : (2 : ℤ) ^ k'.toNat < 2 ^ 31 :=
                        pow_lt_pow_right₀ (by norm_num) (by omega)
                      have hpowK_pos : (0 : ℤ) < 2 ^ k'.toNat := by positivity
                      have hBias_nonneg : 0 ≤ ((toSigned .w32 z / 2 ^ s.toNat) % 2 ^ 32) / 2 ^ (32 - k').toNat :=
                        Int.ediv_nonneg (Int.emod_nonneg _ (by positivity)) (by positivity)
                      have hBias_lt31 : ((toSigned .w32 z / 2 ^ s.toNat) % 2 ^ 32) / 2 ^ (32 - k').toNat < 2 ^ 31 := by
                        have hlt32 : (toSigned .w32 z / 2 ^ s.toNat) % 2 ^ 32 < 2 ^ 32 :=
                          Int.emod_lt_of_pos _ (by positivity)
                        have hrPos : (0 : ℤ) < 2 ^ (32 - k').toNat := by positivity
                        rw [Int.ediv_lt_iff_lt_mul hrPos]
                        have h2 : (2 : ℤ) ^ 32 ≤ 2 ^ 31 * 2 ^ (32 - k').toNat := by
                          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
                        omega
                      set bias := ((toSigned .w32 z / 2 ^ s.toNat) % 2 ^ 32) / 2 ^ (32 - k').toNat
                      have htsBias : toSigned .w32 bias = bias := by
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      have htsPowK : toSigned .w32 ((2 : ℤ) ^ k'.toNat) = 2 ^ k'.toNat := by
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      have hDivNotUb : ¬ ((2 : ℤ) ^ k'.toNat = 0 ∨
                          True ∧ toSigned .w32 z = -2 ^ (32 - 1) ∧ (2 : ℤ) ^ k'.toNat = -1) := by
                        omega
                      have harith := sdiv_pow2_w32_arith hz0 hz32 hk1 hk31 (by omega : k' - 1 ≤ s) hs32
                      dsimp only at harith
                      cases comm <;>
                      · simp only [↓reduceIte, reduceCtorEq, SymTerm.evalVal, hx, Option.bind_eq_bind, Option.bind_some,
                          Fn2.evalVal, Fn2.isData, Bool.false_eq_true, Fn2.eval, ITy.read, Width.bits,
                          IBin.eval, hminS, hminR, hminK, htsPowK, hDivNotUb,
                          Option.map_some, Option.some.injEq, Val.int.injEq]
                        have hBiasMod : bias % 2 ^ 32 = bias :=
                          Int.emod_eq_of_lt hBias_nonneg (by omega)
                        change (toSigned .w32 ((_ + _) % 2 ^ 32) / 2 ^ k'.toNat) % 2 ^ 32 = _
                        rw [hBiasMod, htsBias]
                        try rw [add_comm bias]
                        exact harith

                  | _ => simp at hcb
                | _ => simp at hcb
            | _ => simp at hcb
          | _ => simp at hcb
      | _ => simp at hcb
    | _ => simp at hcb
  cases t with
  | app2 f a b =>
    cases f with
    | shr ty =>
      cases ty with
      | mk bas wd =>
        cases bas <;> cases wd <;> try (simp [matchSDivPow2W32With] at hm)
        cases a with
        | app2 fa lhs rhs =>
          cases fa with
          | ibin op tya =>
            cases op <;> try (simp [matchSDivPow2W32With] at hm)
            cases tya with
            | mk basa wda =>
              cases basa <;> cases wda <;> try (simp [matchSDivPow2W32With] at hm)
              cases b with
              | const k' =>
                dsimp only [matchSDivPow2W32With] at hm
                cases h1 : checkSDivBiasWith S? k' lhs rhs with
                | some p =>
                  rw [h1, Option.some.injEq] at hm; subst hm
                  exact hEval lhs rhs k' h1 false
                | none =>
                  rw [h1] at hm
                  exact hEval rhs lhs k' hm true
              | _ => simp [matchSDivPow2W32With] at hm
          | _ => simp [matchSDivPow2W32With] at hm
        | _ => simp [matchSDivPow2W32With] at hm
    | _ => simp [matchSDivPow2W32With] at hm
  | _ => simp [matchSDivPow2W32With] at hm

/-- One-sided check: `a` is a 32-bit signed division-by-`2^k` shift idiom (`matchSDivPow2W32With`)
matching `b = div.s32 x2 (2^k)` with `recEquiv x1 x2 = true`. -/
def pathEquivSDivWith (S? : Option KernelNumericsSummary) (recEquiv : SymTerm → SymTerm → Bool)
    (a b : SymTerm) : Bool :=
  match matchSDivPow2W32With S? a, b with
  | some (x1, k), .app2 (.ibin .div { basic := .s, width := .w32 }) x2 (.const d) =>
    decide (d = (2 : ℤ) ^ k.toNat) && recEquiv x1 x2
  | _, _ => false

def pathEquivSDiv (recEquiv : SymTerm → SymTerm → Bool) (a b : SymTerm) : Bool :=
  pathEquivSDivWith none recEquiv a b

private theorem evalVal_eq_of_pathEquivSDivWith {S? : Option KernelNumericsSummary}
    {envHw0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hS : ∀ S', S? = some S' → S'.ParamsWithin envHw0 M0)
    (hagree : EnvGlobalAgree envHw0 env)
    {recEquiv : SymTerm → SymTerm → Bool}
    (hrec : ∀ x y, recEquiv x y = true → x.evalVal env M0 = y.evalVal env M0)
    {a b : SymTerm} (h : pathEquivSDivWith S? recEquiv a b = true) :
    a.evalVal env M0 = b.evalVal env M0 := by
  unfold pathEquivSDivWith at h
  cases hm : matchSDivPow2W32With S? a with
  | none => simp [hm] at h
  | some pk =>
    rcases pk with ⟨x1, k⟩
    simp only [hm] at h
    cases b with
    | app2 fb x2 bd =>
      cases fb with
      | ibin op ty =>
        cases op <;> try (simp at h)
        cases ty with
        | mk bas wd =>
          cases bas <;> cases wd <;> try (simp at h)
          cases bd with
          | const d =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨rfl, hx⟩ := h
            rw [evalVal_matchSDivPow2W32With hS hagree hm]
            simp only [SymTerm.evalVal, hrec x1 x2 hx]
          | _ => simp at h
      | _ => simp at h
    | _ => simp at h

/-- Structurally recursive, kernel-reducible path-condition equivalence on `SymTerm`s:
decides whether `a` and `b` evaluate identically under any valid launch environment by
tracking negated `selp` guards (`isIntCond`) down `else` branches, dropping dead `selp`s,
and recognizing the 32-bit signed division-by-`2^k` shift idiom (`matchSDivPow2W32With`). -/
def pathEquivWith (S? : Option KernelNumericsSummary) : Nat → List SymTerm → SymTerm → SymTerm → Bool
  | 0, _, a, b => symTermEq a b
  | fuel + 1, neg, a, b =>
    if symTermEq a b then true
    else match a, b with
    | .app3 .selp c1 a1 b1, .app3 .selp c2 a2 b2 =>
      if symTermEq c1 c2 then
        pathEquivWith S? fuel neg a1 a2 &&
        pathEquivWith S? fuel (if isIntCond c1 then c1 :: neg else neg) b1 b2
      else if isPathFalse neg c1 then pathEquivWith S? fuel neg b1 (.app3 .selp c2 a2 b2)
      else if isPathFalse neg c2 then pathEquivWith S? fuel neg (.app3 .selp c1 a1 b1) b2
      else false
    | .app3 .selp c1 _ b1, t2 => isPathFalse neg c1 && pathEquivWith S? fuel neg b1 t2
    | t1, .app3 .selp c2 _ b2 => isPathFalse neg c2 && pathEquivWith S? fuel neg t1 b2
    | .app1 f1 a1, .app1 f2 a2 => decide (f1 = f2) && pathEquivWith S? fuel neg a1 a2
    | .app2 f1 a1 b1, .app2 f2 a2 b2 =>
      if decide (f1 = f2) then
        pathEquivWith S? fuel neg a1 a2 && pathEquivWith S? fuel neg b1 b2
      else
        pathEquivSDivWith S? (pathEquivWith S? fuel neg) (.app2 f1 a1 b1) (.app2 f2 a2 b2) ||
        pathEquivSDivWith S? (pathEquivWith S? fuel neg) (.app2 f2 a2 b2) (.app2 f1 a1 b1)
    | .app3 f1 a1 b1 c1, .app3 f2 a2 b2 c2 =>
      match f1 with
      | .reduce .. | .familyReadOf .. | .wgElemOf .. => false
      | _ => decide (f1 = f2) && pathEquivWith S? fuel neg a1 a2 && pathEquivWith S? fuel neg b1 b2 && pathEquivWith S? fuel neg c1 c2
    | _, _ => false

def pathEquiv : Nat → List SymTerm → SymTerm → SymTerm → Bool := pathEquivWith none

theorem evalVal_eq_of_pathEquivWith {S : KernelNumericsSummary}
    {envHw0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagree : EnvGlobalAgree envHw0 env)
    (S? : Option KernelNumericsSummary)
    (hS : ∀ S', S? = some S' → S'.ParamsWithin envHw0 M0) :
    ∀ (fuel : Nat) (neg : List SymTerm) (a b : SymTerm),
      (∀ p ∈ neg, ∃ z : ℤ, p.evalVal env M0 = some (.int z) ∧ z ≠ 1) →
      pathEquivWith S? fuel neg a b = true →
      a.evalVal env M0 = b.evalVal env M0
  | 0, _, a, b, _, h => by rw [symTermEq_eq h]
  | fuel + 1, neg, a, b, hneg, h => by
    unfold pathEquivWith at h
    split_ifs at h with hab
    · rw [symTermEq_eq hab]
    · have hSelpFalse : ∀ (c x y : SymTerm), isPathFalse neg c = true →
          (SymTerm.app3 .selp c x y).evalVal env M0 = y.evalVal env M0 := by
        intro c x y hpf
        obtain ⟨z, hz, hne⟩ := isPathFalse_sound hneg hpf
        simp only [SymTerm.evalVal, hz, Option.bind_eq_bind, Option.bind_some]
        have hneV : (Val.int (𝕜 := ℝ) z) ≠ .int 1 := fun heq => hne (Val.int.inj heq)
        simp [hneV]
      cases a with
      | app3 fa a1 a2 a3 =>
        cases fa with
        | selp =>
          cases b with
          | app3 fb b1 b2 b3 =>
            cases fb with
            | selp =>
              dsimp only at h
              by_cases hc : symTermEq a1 b1 = true
              · simp only [hc, ↓reduceIte, Bool.and_eq_true] at h
                have hcEq := symTermEq_eq hc; subst hcEq
                simp only [SymTerm.evalVal, Option.bind_eq_bind]
                cases hv : a1.evalVal env M0 with
                | none => rfl
                | some v =>
                  simp only [Option.bind_some]
                  split_ifs with hv1
                  · exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a2 b2 hneg h.1
                  · apply evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel
                      (if isIntCond a1 then a1 :: neg else neg) a3 b3 _ h.2
                    intro p hp
                    by_cases hic : isIntCond a1 = true
                    · simp only [hic, ↓reduceIte, List.mem_cons] at hp
                      rcases hp with rfl | hpm
                      · obtain ⟨z, rfl, _, _⟩ := isPureIntW_sound hparams hint hagree (isIntCond_isPureIntW hic) hv
                        exact ⟨z, hv, fun hz1 => hv1 (by rw [hz1])⟩
                      · exact hneg p hpm
                    · simp [hic] at hp
                      exact hneg p hp
              · by_cases hpf1 : isPathFalse neg a1 = true
                · simp only [hc, hpf1, ↓reduceIte] at h
                  rw [hSelpFalse a1 a2 a3 hpf1]
                  exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a3 (.app3 .selp b1 b2 b3) hneg h
                · by_cases hpf2 : isPathFalse neg b1 = true
                  · simp only [hc, hpf1, hpf2, ↓reduceIte] at h
                    rw [hSelpFalse b1 b2 b3 hpf2]
                    exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg (.app3 .selp a1 a2 a3) b3 hneg h
                  · simp [hc, hpf1, hpf2] at h
            | _ =>
              simp only [Bool.and_eq_true] at h
              rw [hSelpFalse a1 a2 a3 h.1]
              exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a3 _ hneg h.2
          | _ =>
            simp only [Bool.and_eq_true] at h
            rw [hSelpFalse a1 a2 a3 h.1]
            exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a3 _ hneg h.2
        | reduce _ _ =>
          cases b with
          | app3 fb b1 b2 b3 =>
            cases fb with
            | selp =>
              simp only [Bool.and_eq_true] at h
              rw [hSelpFalse b1 b2 b3 h.1]
              exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg _ b3 hneg h.2
            | _ => simp at h
          | _ => simp at h
        | familyReadOf _ _ _ =>
          cases b with
          | app3 fb b1 b2 b3 =>
            cases fb with
            | selp =>
              simp only [Bool.and_eq_true] at h
              rw [hSelpFalse b1 b2 b3 h.1]
              exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg _ b3 hneg h.2
            | _ => simp at h
          | _ => simp at h
        | wgElemOf _ _ _ =>
          cases b with
          | app3 fb b1 b2 b3 =>
            cases fb with
            | selp =>
              simp only [Bool.and_eq_true] at h
              rw [hSelpFalse b1 b2 b3 h.1]
              exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg _ b3 hneg h.2
            | _ => simp at h
          | _ => simp at h
        | _ =>
          cases b with
          | app3 fb b1 b2 b3 =>
            cases fb with
            | selp =>
              simp only [Bool.and_eq_true] at h
              rw [hSelpFalse b1 b2 b3 h.1]
              exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg _ b3 hneg h.2
            | _ =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨hfeq, h1⟩, h2⟩, h3⟩ := h
              try rw [← hfeq]
              simp only [SymTerm.evalVal,
                evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a1 b1 hneg h1,
                evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a2 b2 hneg h2,
                evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a3 b3 hneg h3]
          | _ => simp at h
      | app1 fa a1 =>
        cases b with
        | app3 fb b1 b2 b3 =>
          cases fb with
          | selp =>
            simp only [Bool.and_eq_true] at h
            rw [hSelpFalse b1 b2 b3 h.1]
            exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg _ b3 hneg h.2
          | _ => simp at h
        | app1 fb b1 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h1⟩ := h
          simp only [SymTerm.evalVal, evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a1 b1 hneg h1]
        | _ => simp at h
      | app2 fa a1 a2 =>
        cases b with
        | app3 fb b1 b2 b3 =>
          cases fb with
          | selp =>
            simp only [Bool.and_eq_true] at h
            rw [hSelpFalse b1 b2 b3 h.1]
            exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg _ b3 hneg h.2
          | _ => simp at h
        | app2 fb b1 b2 =>
          dsimp only at h
          by_cases hfe : decide (fa = fb) = true
          · simp only [hfe, ↓reduceIte, Bool.and_eq_true] at h
            have rfl_f : fa = fb := of_decide_eq_true hfe
            subst rfl_f
            simp only [SymTerm.evalVal,
              evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a1 b1 hneg h.1,
              evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg a2 b2 hneg h.2]
          · simp only [hfe, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
            rcases h with h1 | h2
            · exact evalVal_eq_of_pathEquivSDivWith hS hagree
                (fun x y hxy => evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg x y hneg hxy) h1
            · exact (evalVal_eq_of_pathEquivSDivWith hS hagree
                (fun x y hxy => evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg x y hneg hxy) h2).symm
        | _ => simp at h
      | _ =>
        cases b with
        | app3 fb b1 b2 b3 =>
          cases fb with
          | selp =>
            simp only [Bool.and_eq_true] at h
            rw [hSelpFalse b1 b2 b3 h.1]
            exact evalVal_eq_of_pathEquivWith hparams hint hagree S? hS fuel neg _ b3 hneg h.2
          | _ => simp at h
        | _ => simp at h

theorem evalVal_eq_of_pathEquiv {S : KernelNumericsSummary}
    {envHw0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagree : EnvGlobalAgree envHw0 env) :
    ∀ (fuel : Nat) (neg : List SymTerm) (a b : SymTerm),
      (∀ p ∈ neg, ∃ z : ℤ, p.evalVal env M0 = some (.int z) ∧ z ≠ 1) →
      pathEquiv fuel neg a b = true →
      a.evalVal env M0 = b.evalVal env M0 :=
  evalVal_eq_of_pathEquivWith hparams hint hagree none (fun _ h => by cases h)

/-- Generalization of `foldCall_hkLe_of_trips` when the call's trip argument `kArg` is
path-condition-equivalent (`pathEquiv`) to `f.trips` (e.g., shuffled partner calls keeping
a dead `selp` guard inside an already-resolved `else` branch). -/
theorem foldCall_hkLe_of_trips_equiv {S : KernelNumericsSummary} {N_max : ℕ}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tr tArg kArg : SymTerm}
    (htrips : f.trips = some tr)
    (hnoLocTr : noLocalVars tr = true)
    (hnoLocK : noLocalVars kArg = true)
    (heq : pathEquiv 64 [] tr kArg = true)
    (hpure : isPureIntW S .w64 tr = true)
    (hchk : decide (0 ≤ (evalIntIv S .w64 true tr).1 ∧ (evalIntIv S .w64 true tr).2 ≤ (N_max : ℤ) ∧
      (N_max : ℤ) < 2 ^ 63) = true) :
    ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n := by
  intro kv hkv
  have hkv0 : kArg.evalVal envHw0 M0 = some (.int kv) := by
    rwa [evalVal_eq_of_noLocalVars hagH hnoLocK] at hkv
  have htr0 : tr.evalVal envHw0 M0 = some (.int kv) := by
    rw [evalVal_eq_of_pathEquiv hparams hint (EnvGlobalAgree.refl envHw0) 64 [] tr kArg (by simp) heq]
    exact hkv0
  have htrH : tr.evalVal envHw M0 = some (.int kv) := by
    rwa [evalVal_eq_of_noLocalVars hagH hnoLocTr]
  exact foldCall_hkLe_of_trips hparams hint hagH htrips hnoLocTr hpure hchk kv htrH

/-- Parameter-range-aware variant of `foldCall_hkLe_of_trips_equiv` using `pathEquivWith (some S)`. -/
theorem foldCall_hkLe_of_trips_equivS {S : KernelNumericsSummary} {N_max : ℕ}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tr tArg kArg : SymTerm}
    (htrips : f.trips = some tr)
    (hnoLocTr : noLocalVars tr = true)
    (hnoLocK : noLocalVars kArg = true)
    (heq : pathEquivWith (some S) 64 [] tr kArg = true)
    (hpure : isPureIntW S .w64 tr = true)
    (hchk : decide (0 ≤ (evalIntIv S .w64 true tr).1 ∧ (evalIntIv S .w64 true tr).2 ≤ (N_max : ℤ) ∧
      (N_max : ℤ) < 2 ^ 63) = true) :
    ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n := by
  intro kv hkv
  have hkv0 : kArg.evalVal envHw0 M0 = some (.int kv) := by
    rwa [evalVal_eq_of_noLocalVars hagH hnoLocK] at hkv
  have htr0 : tr.evalVal envHw0 M0 = some (.int kv) := by
    rw [evalVal_eq_of_pathEquivWith hparams hint (EnvGlobalAgree.refl envHw0) (some S)
      (fun _ h => by cases h; exact hparams) 64 [] tr kArg (by simp) heq]
    exact hkv0
  have htrH : tr.evalVal envHw M0 = some (.int kv) := by
    rwa [evalVal_eq_of_noLocalVars hagH hnoLocTr]
  exact foldCall_hkLe_of_trips hparams hint hagH htrips hnoLocTr hpure hchk kv htrH

/-- Warp-wide `rule_maxFold`: induces on `k` before quantifying over `t`, so `hstep` receives
`MaxHwOk` for ALL threads `t'` at iteration `k` (supporting warp-shuffled `max` trees across lanes!). -/
theorem rule_maxFold_all {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    (htripsNoLoc : ∀ c, f.trips = some c → noLocalVars c = true)
    (hinit : ∀ t : ℤ, MaxHwOk ftz mBound unspecified (envAt env0 f.depth t 0) M0 f.init)
    (hstep : ∀ (t : ℤ) (k : ℕ),
      (∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n) →
      (∀ (t' : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t' k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) →
      MaxDomHolds ftz mBound unspecified (envAt env0 f.depth t k) M0
        (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) f.update)
    (hfDepth : f.depth = 0 := by rfl) :
    (∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) ∧
    (∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vP vC : Val ℝ,
        env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vP →
        env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (k + 1)) = some vC →
        ∃ xP xC : ExtReal ℝ, FP.ofVal .fp32 vP = some xP ∧ FP.ofVal .fp32 vC = some xC ∧ xP ≤ xC) := by
  have hTripsIndep : ∀ (t t' : ℤ) (j : ℕ) (n : ℤ),
      (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) →
      (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) := by
    intro t t' j n hn
    cases htr : f.trips with
    | none => rw [htr] at hn; simp at hn
    | some c =>
      rw [htr, Option.bind_some] at hn
      simp only [Option.bind_some]
      have hnl := htripsNoLoc c htr
      rw [evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl env0).envAt f.depth t' j) hnl] at hn
      rw [evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl env0).envAt f.depth t j) hnl]
      exact hn
  have hOkAll : ∀ (k : ℕ),
      (∀ (t' : ℤ) (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ (t : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH := by
    intro k
    induction k with
    | zero =>
      intro _ t vH hvH
      simp only [Nat.cast_zero] at hvH
      have h0 := (hruns.2.2.1 f hf hth t).2.1
      rw [show foldKey env0 f.depth 0 = 0 from by rw [hfDepth]; rfl] at h0
      rw [h0] at hvH
      exact hinit t vH hvH
    | succ k ih =>
      intro hlt t vH hvH
      have hltPrev : ∀ (t' : ℤ) (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
        fun t' j hj => hlt t' j (Nat.lt_succ_of_lt hj)
      have hltLe : ∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
        fun t' j hj => hlt t' j (Nat.lt_succ_of_le hj)
      have hUpdEq := foldUpdate_hwVal_eq hruns hf hth t k (hltLe t k le_rfl) hfDepth
      have hvH' : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t ((k : ℤ) + 1)) = some vH := by
        simpa [Nat.cast_add, Nat.cast_one] using hvH
      rw [← hUpdEq] at hvH'
      exact (hstep t k hltLe (ih hltPrev)).1 vH hvH'
  refine ⟨fun t k hlt vH hvH => hOkAll k (fun t' j hj n hn => hlt j hj n (hTripsIndep t t' j n hn)) t vH hvH, ?_⟩
  intro t k hlt vP vC hvP hvC
  have hltLe : ∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
    fun t' j hj n hn => hlt j hj n (hTripsIndep t t' j n hn)
  have hltPrev : ∀ (t' : ℤ) (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
    fun t' j hj => hltLe t' j (Nat.le_of_lt hj)
  have hPrevAll := hOkAll k hltPrev
  have hDom := hstep t k hltLe hPrevAll
  have hCarHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))).hwVal
      unspecified (envAt env0 f.depth t k) M0 = some vP := by
    simp only [SymTerm.hwVal, envAt, Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf,
      Fn2.hwEval, reduceCtorEq, ↓reduceIte, hvP]
  have hUpdEq := foldUpdate_hwVal_eq hruns hf hth t k (hlt k le_rfl) hfDepth
  have hvC' : f.update.hwVal unspecified (envAt env0 f.depth t k) M0 = some vC := by
    rw [hUpdEq]; simpa [Nat.cast_add, Nat.cast_one] using hvC
  obtain ⟨xP, xC, hofP, hofC, _, hphiLe⟩ := hDom.2 vP vC hCarHw hvC'
  obtain ⟨xP2, hofP2, hokP⟩ := hPrevAll t vP hvP
  rw [hofP, Option.some.injEq] at hofP2; subst hofP2
  rw [hokP.phiExt_eq] at hphiLe
  exact ⟨xP, xC, hofP, hofC, hphiLe⟩

/-- Warp-wide `MaxHwOk` fold induction (no dominance required, e.g., non-self-referential max copies). -/
theorem rule_maxFold_ok_all {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    (htripsNoLoc : ∀ c, f.trips = some c → noLocalVars c = true)
    (hinit : ∀ t : ℤ, MaxHwOk ftz mBound unspecified (envAt env0 f.depth t 0) M0 f.init)
    (hstep : ∀ (t : ℤ) (k : ℕ),
      (∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n) →
      (∀ (t' : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t' k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) →
      MaxHwOk ftz mBound unspecified (envAt env0 f.depth t k) M0 f.update)
    (hfDepth : f.depth = 0 := by rfl) :
    ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH := by
  have hTripsIndep : ∀ (t t' : ℤ) (j : ℕ) (n : ℤ),
      (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) →
      (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) := by
    intro t t' j n hn
    cases htr : f.trips with
    | none => rw [htr] at hn; simp at hn
    | some c =>
      rw [htr, Option.bind_some] at hn
      simp only [Option.bind_some]
      have hnl := htripsNoLoc c htr
      rw [evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl env0).envAt f.depth t' j) hnl] at hn
      rw [evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl env0).envAt f.depth t j) hnl]
      exact hn
  have hOkAll : ∀ (k : ℕ),
      (∀ (t' : ℤ) (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ (t : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH := by
    intro k
    induction k with
    | zero =>
      intro _ t vH hvH
      simp only [Nat.cast_zero] at hvH
      have h0 := (hruns.2.2.1 f hf hth t).2.1
      rw [show foldKey env0 f.depth 0 = 0 from by rw [hfDepth]; rfl] at h0
      rw [h0] at hvH
      exact hinit t vH hvH
    | succ k ih =>
      intro hlt t vH hvH
      have hltPrev : ∀ (t' : ℤ) (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
        fun t' j hj => hlt t' j (Nat.lt_succ_of_lt hj)
      have hltLe : ∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
        fun t' j hj => hlt t' j (Nat.lt_succ_of_le hj)
      have hUpdEq := foldUpdate_hwVal_eq hruns hf hth t k (hltLe t k le_rfl) hfDepth
      have hvH' : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t ((k : ℤ) + 1)) = some vH := by
        simpa [Nat.cast_add, Nat.cast_one] using hvH
      rw [← hUpdEq] at hvH'
      exact hstep t k hltLe (ih hltPrev) vH hvH'
  intro t k hlt vH hvH
  exact hOkAll k (fun t' j hj n hn => hlt j hj n (hTripsIndep t t' j n hn)) t vH hvH

/-- Lift a single-iteration warp-wide `MaxHwOk` hypothesis `hPrevAll` (inside `rule_maxFold_all`)
to `MaxHwOk` for any `(.app2 (.carried ...) tArg (.var (.iter f.depth)))`. -/
theorem maxFold_prevAll_carried_ok {f : FoldSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hag : EnvGlobalAgree env0 envHw) {k : ℕ} {tArg : SymTerm}
    (hkEq : envHw (.iter f.depth) = some (.int k))
    (hPrevAll : ∀ (t' : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t' k) = some vH →
      ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) :
    MaxHwOk ftz mBound unspecified envHw M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (.var (.iter f.depth))) := by
  intro vH hvH
  simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvH
  obtain ⟨vt, _, vk, hvk, hf⟩ := hvH
  have hvk' : vk = .int k := by rw [hkEq, Option.some.injEq] at hvk; exact hvk.symm
  subst hvk'
  cases vt with
  | int tv =>
    simp only [Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond, hag (.carriedHwAt f.site f.reg.1 f.reg.2 tv k) rfl] at hf
    cases hcv : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv k) with
    | none => simp [hcv] at hf
    | some vc =>
      simp only [hcv, Option.some.injEq] at hf; subst hf
      exact hPrevAll tv vc hcv
  | num _ _ | pair _ _ => simp [Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond] at hf

/-- Prove `MaxHwOk` for any max-tree fold (including non-self-referential register copies). -/
theorem rule_maxFold_ok {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    (hinit : ∀ t : ℤ, MaxHwOk ftz mBound unspecified (envAt env0 f.depth t 0) M0 f.init)
    (hstep : ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      MaxHwOk ftz mBound unspecified (envAt env0 f.depth t k) M0
        (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) →
      MaxHwOk ftz mBound unspecified (envAt env0 f.depth t k) M0 f.update)
    (hfDepth : f.depth = 0 := by rfl) :
    ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH := by
  intro t k
  induction k with
  | zero =>
    intro _ vH hvH
    simp only [Nat.cast_zero] at hvH
    have hEq := (hruns.2.2.1 f hf hth t).2.1
    rw [show foldKey env0 f.depth 0 = 0 from by rw [hfDepth]; rfl] at hEq
    rw [hEq] at hvH
    exact hinit t vH hvH
  | succ k ih =>
    intro hlt vH hvH
    have hltPrev : ∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
      fun j hj => hlt j (Nat.lt_succ_of_lt hj)
    have hltLe : ∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
      fun j hj => hlt j (Nat.lt_succ_of_le hj)
    have hCarOk : MaxHwOk ftz mBound unspecified (envAt env0 f.depth t k) M0
        (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) := by
      intro vC hvC
      simp only [SymTerm.hwVal, envAt, Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf,
        Fn2.hwEval, Fn2.hwBeyond, reduceCtorEq, ↓reduceIte] at hvC
      cases hcv : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) with
      | none => simp [hcv] at hvC
      | some vc =>
        simp only [hcv, Option.some.injEq] at hvC; subst hvC
        exact ih hltPrev vc hcv
    have hUpdEq := foldUpdate_hwVal_eq hruns hf hth t k (hltLe k le_rfl) hfDepth
    have hvH' : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t ((k : ℤ) + 1)) = some vH := by
      simpa [Nat.cast_add, Nat.cast_one] using hvH
    rw [← hUpdEq] at hvH'
    exact hstep t k hltLe hCarOk vH hvH'

/-- Lift a proved `maxFold` invariant `hOk` to `MaxHwOk` in any `envHw` agreeing globally with `env0`
and binding `.iter f.depth` to `(k : ℤ)` (works identically in `envAt`, `envAtIndices`, and `envAtElem`). -/
theorem maxFold_carried_ok_env {f : FoldSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hag : EnvGlobalAgree env0 envHw) {k : ℕ} {tArg : SymTerm}
    (hkEq : envHw (.iter f.depth) = some (.int k))
    (hlt : ∀ (t' : ℤ) (j : ℕ), j < k →
      ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n)
    (hOk : ∀ (t' : ℤ) (k' : ℕ),
      (∀ j : ℕ, j < k' → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t' k') = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) :
    MaxHwOk ftz mBound unspecified envHw M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (.var (.iter f.depth))) := by
  intro vH hvH
  simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvH
  obtain ⟨vt, _, vk, hvk, hf⟩ := hvH
  have hvk' : vk = .int k := by rw [hkEq, Option.some.injEq] at hvk; exact hvk.symm
  subst hvk'
  cases vt with
  | int tv =>
    simp only [Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond, hag (.carriedHwAt f.site f.reg.1 f.reg.2 tv k) rfl] at hf
    cases hcv : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv k) with
    | none => simp [hcv] at hf
    | some vc =>
      simp only [hcv, Option.some.injEq] at hf; subst hf
      exact hOk tv k (hlt tv) vc hcv
  | num _ _ | pair _ _ => simp [Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond] at hf

/-- Left-associated `fadd{.ftz}.f32` chain: `(((acc + p0) + p1) + ...)`. -/
def mkAddChain (ftz : Bool) : SymTerm → List SymTerm → SymTerm
  | acc, [] => acc
  | acc, p :: ps => mkAddChain ftz (.app2 (.fbin .add { ftz := ftz } .f32) acc p) ps

/-- Computable check that every `fadd` node in `mkAddChain` has `readsMath = false`. -/
def checkAddChainNoMath (ftz : Bool) : SymTerm → List SymTerm → Bool
  | _, [] => true
  | acc, p :: ps =>
    !readsMath (.app2 (.fbin .add { ftz := ftz } .f32) acc p) &&
    checkAddChainNoMath ftz (.app2 (.fbin .add { ftz := ftz } .f32) acc p) ps

/-- Inductive `row_sum` add-chain lemma: chains `m = ps.length` `rule_rowSum_addStep` applications. -/
theorem rule_rowSum_addChain {sites : List Nat} {ftz : Bool}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {eP : DyEst} (hePLo0 : (0 : ℝ) ≤ eP.lo.toField) (hePAbs0 : (0 : ℝ) ≤ eP.abs.toField)
    (hePHi0 : (0 : ℝ) ≤ eP.hi.toField) :
    ∀ (ps : List SymTerm) (acc : SymTerm) (ρ α B : ℝ),
      checkAddChainNoMath ftz acc ps = true →
      0 ≤ ρ → 0 ≤ α → 0 ≤ B → eP.rel.toField ≤ ρ →
      (∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          acc.hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
          0 ≤ ex ∧ ex ≤ B ∧ |hw - ex| ≤ ρ * ex + α) →
      (∀ p ∈ ps, ShiftDyHolds sites eP unspecified envS envHw M0 .fp32 p) →
      ((1 + ρ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length) * (B + (ps.length : ℝ) * eP.hi.toField) +
        (α + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
          (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length ≤ (2 : ℝ) ^ (126 : ℤ) →
      ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (mkAddChain ftz acc ps) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          (mkAddChain ftz acc ps).hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
          0 ≤ ex ∧ ex ≤ B + (ps.length : ℝ) * eP.hi.toField ∧
          |hw - ex| ≤
            ((1 + ρ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length - 1) * ex +
            (α + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
              (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length := by
  intro ps
  induction ps with
  | nil =>
    intro acc ρ α B _ _ _ _ _ hAcc _ _ vE hvE
    obtain ⟨ex, hw, vH, hHw, hE, hH, h0, hB, herr⟩ := hAcc vE hvE
    exact ⟨ex, hw, vH, hHw, hE, hH, h0, by simpa using hB, by simpa using herr⟩
  | cons p ps ih =>
    intro acc ρ α B hnm hρ0 hα0 hB0 hρP hAcc hps hMax
    simp only [checkAddChainNoMath, Bool.and_eq_true, Bool.not_eq_true'] at hnm
    have huPos : (0 : ℝ) < (2 : ℝ) ^ (-24 : ℤ) := by positivity
    have h1u : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-24 : ℤ) := by linarith
    have hPowGe1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (ps.length + 1) := one_le_pow₀ h1u
    have hPowPsGe1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length := one_le_pow₀ h1u
    have hMax1 : (1 + ρ) * (B + eP.hi.toField) + (α + eP.abs.toField) ≤ (2 : ℝ) ^ (126 : ℤ) := by
      have hBLe : B + eP.hi.toField ≤ B + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ps.length]
      have hALe : α + eP.abs.toField ≤ α + ((ps.length + 1 : ℕ) : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (-124 : ℤ) := by positivity
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ps.length]
      have hm1 : (1 + ρ) * (B + eP.hi.toField) ≤
          ((1 + ρ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (ps.length + 1)) * (B + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField) := by
        have hA : 1 + ρ ≤ (1 + ρ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (ps.length + 1) := le_mul_of_one_le_right (by linarith) hPowGe1
        exact mul_le_mul hA hBLe (add_nonneg hB0 hePHi0) (by positivity)
      have hm2 : α + eP.abs.toField ≤
          (α + ((ps.length + 1 : ℕ) : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
            (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (ps.length + 1) :=
        hALe.trans (le_mul_of_one_le_right (by positivity) hPowGe1)
      simpa only [List.length_cons] using (add_le_add hm1 hm2).trans hMax
    have hStep1 := rule_rowSum_addStep hnm.1 hρ0 hα0 hB0 hePLo0 hρP hAcc (hps p (List.Mem.head _)) hMax1
    set ρ1 : ℝ := (1 + ρ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) - 1
    set α1 : ℝ := (α + eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) * (1 + (2 : ℝ) ^ (-24 : ℤ))
    set B1 : ℝ := B + eP.hi.toField
    have hρ1_0 : 0 ≤ ρ1 := by dsimp only [ρ1]; nlinarith
    have hα1_0 : 0 ≤ α1 := by dsimp only [α1]; positivity
    have hB1_0 : 0 ≤ B1 := add_nonneg hB0 hePHi0
    have hρP1 : eP.rel.toField ≤ ρ1 := by dsimp only [ρ1]; nlinarith
    have hAcc1 : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .add { ftz := ftz } .f32) acc p) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          (SymTerm.app2 (.fbin .add { ftz := ftz } .f32) acc p).hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
          0 ≤ ex ∧ ex ≤ B1 ∧ |hw - ex| ≤ ρ1 * ex + α1 := by
      intro vE hvE
      obtain ⟨ex, hw, vH, hHw, hE, hH, h0, hB, herr⟩ := hStep1 vE hvE
      refine ⟨ex, hw, vH, hHw, hE, hH, h0, hB, herr.trans ?_⟩
      dsimp only [ρ1, α1]
      have : (2 : ℝ) ^ (-124 : ℤ) ≤ (2 : ℝ) ^ (-124 : ℤ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) :=
        le_mul_of_one_le_right (by positivity) h1u
      linarith
    have hPowEq : (1 + ρ1) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length =
        (1 + ρ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (ps.length + 1) := by
      dsimp only [ρ1]; rw [pow_succ]; ring
    have hBEq : B1 + (ps.length : ℝ) * eP.hi.toField = B + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField := by
      dsimp only [B1]; push_cast; ring
    have hALeNext : (α1 + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
          (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length ≤
        (α + ((ps.length + 1 : ℕ) : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
          (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (ps.length + 1) := by
      dsimp only [α1]
      have hC0 : (0 : ℝ) ≤ (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) := by positivity
      have hstep : (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) ≤
          ((ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * (1 + (2 : ℝ) ^ (-24 : ℤ)) :=
        le_mul_of_one_le_right hC0 h1u
      have hlin : (α + eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) +
          (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) ≤
          (α + ((ps.length + 1 : ℕ) : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * (1 + (2 : ℝ) ^ (-24 : ℤ)) := by
        push_cast; linarith
      rw [pow_succ]
      calc ((α + eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) * (1 + (2 : ℝ) ^ (-24 : ℤ)) +
              (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length
          ≤ ((α + ((ps.length + 1 : ℕ) : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
              (1 + (2 : ℝ) ^ (-24 : ℤ))) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length :=
            mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = (α + ((ps.length + 1 : ℕ) : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
              ((1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length * (1 + (2 : ℝ) ^ (-24 : ℤ))) := by ring
    have hMaxNext : ((1 + ρ1) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length) * (B1 + (ps.length : ℝ) * eP.hi.toField) +
        (α1 + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
          (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length ≤ (2 : ℝ) ^ (126 : ℤ) := by
      rw [hPowEq, hBEq]
      simp only [List.length_cons] at hMax
      linarith
    intro vE hvE
    obtain ⟨ex, hw, vH, hHw, hE, hH, h0, hB, herr⟩ :=
      ih (.app2 (.fbin .add { ftz := ftz } .f32) acc p) ρ1 α1 B1 hnm.2 hρ1_0 hα1_0 hB1_0 hρP1 hAcc1
        (fun q hq => hps q (List.Mem.tail _ hq)) hMaxNext vE hvE
    refine ⟨ex, hw, vH, hHw, hE, hH, h0, ?_, ?_⟩
    · simp only [List.length_cons]; rw [← hBEq]; exact hB
    · simp only [List.length_cons]; rw [← hPowEq]
      exact herr.trans (add_le_add le_rfl hALeNext)

/-- Decidable check for `row_sum` initial add-chain `mkAddChain ftz p0 ps` (with `m = ps.length`). -/
def checkRowSumInit (m : ℕ) (eP : DyEst) (ρ0 α0 B0 : Dy) : Bool :=
  let g := dyPowUpFuel 16 (Dy.one.add (Dy.pow2 (-24))) m
  let ρOut := ((Dy.one.add eP.rel).mul g).sub Dy.one
  let αOut := (eP.abs.add ((Dy.ofInt m).mul (eP.abs.add (Dy.pow2 (-124))))).mul g
  let BOut := (Dy.ofInt (m + 1)).mul eP.hi
  m < 2 ^ 16 && eP.valid && Dy.zero.le eP.lo &&
  ρ0.nonneg && α0.nonneg && B0.nonneg &&
  (((Dy.one.add eP.rel).mul g).mul BOut |>.add αOut).le (Dy.pow2 126) &&
  ρOut.le ρ0 && αOut.le α0 && BOut.le B0

/-- Prove `row_sum` `hInit` for `mkAddChain ftz p0 ps` from one `CheckTree` boolean. -/
theorem rule_rowSum_init_addChain {sites : List Nat} {ftz : Bool}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {p0 : SymTerm} {ps : List SymTerm} {eP : DyEst} {ρ0 α0 B0 : Dy}
    (hnm : checkAddChainNoMath ftz p0 ps = true)
    (hchk : checkRowSumInit ps.length eP ρ0 α0 B0 = true)
    (hp0 : ShiftDyHolds sites eP unspecified envS envHw M0 .fp32 p0)
    (hps : ∀ p ∈ ps, ShiftDyHolds sites eP unspecified envS envHw M0 .fp32 p) :
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (mkAddChain ftz p0 ps) = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        (mkAddChain ftz p0 ps).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B0.toField ∧ |hw - ex| ≤ ρ0.toField * ex + α0.toField := by
  simp only [checkRowSumInit, Bool.and_eq_true, DyEst.valid, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmLt, ⟨⟨hPRel0, hPAbs0⟩, hPLoHi⟩⟩, hPLo0⟩, _⟩, _⟩, _⟩, hMaxC⟩, hρC⟩, hαC⟩, hBC⟩ := hchk
  have hPLo0' : (0 : ℝ) ≤ eP.lo.toField := by simpa [Dy.toField_zero] using Dy.le_sound (𝕜 := ℝ) hPLo0
  have hPHi0' : (0 : ℝ) ≤ eP.hi.toField := hPLo0'.trans (Dy.le_sound hPLoHi)
  have hPRel0' : (0 : ℝ) ≤ eP.rel.toField := Dy.nonneg_sound hPRel0
  have hPAbs0' : (0 : ℝ) ≤ eP.abs.toField := Dy.nonneg_sound hPAbs0
  set g : Dy := dyPowUpFuel 16 (Dy.one.add (Dy.pow2 (-24))) ps.length
  have hPowLe : (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length ≤ g.toField := by
    have h := dyPowUpFuel_sound (𝕜 := ℝ) (base := Dy.one.add (Dy.pow2 (-24)))
      (by simp only [Dy.toField_add, Dy.toField_one, Dy.toField_pow2]; positivity) 16 ps.length hmLt
    simpa only [Dy.toField_add, Dy.toField_one, Dy.toField_pow2] using h
  have hBsum : eP.hi.toField + (ps.length : ℝ) * eP.hi.toField = ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField := by
    push_cast; ring
  have hAcc0 : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 p0 = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        p0.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ eP.hi.toField ∧ |hw - ex| ≤ eP.rel.toField * ex + eP.abs.toField := by
    intro vE hvE
    obtain ⟨ex, hw, vH, hHw, hE, hH, hLo, hHi, herr⟩ := hp0.2.2 vE hvE
    have hex0 : 0 ≤ ex := hPLo0'.trans hLo
    rw [abs_of_nonneg hex0] at herr
    exact ⟨ex, hw, vH, hHw, hE, hH, hex0, hHi, herr⟩
  have hMaxR : ((1 + eP.rel.toField) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length) * (eP.hi.toField + (ps.length : ℝ) * eP.hi.toField) +
      (eP.abs.toField + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) *
        (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length ≤ (2 : ℝ) ^ (126 : ℤ) := by
    have hm1 := mul_le_mul_of_nonneg_left hPowLe (by linarith : (0 : ℝ) ≤ 1 + eP.rel.toField)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : (0 : ℝ) ≤ eP.hi.toField + (ps.length : ℝ) * eP.hi.toField)
    have hm3 := mul_le_mul_of_nonneg_left hPowLe (by positivity : 0 ≤ eP.abs.toField + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)))
    have hMC := Dy.le_sound (𝕜 := ℝ) hMaxC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
      Int.cast_add, Int.cast_natCast, Int.cast_one] at hMC
    rw [hBsum] at hm2 ⊢; push_cast at hm2 hMC ⊢; linarith
  intro vE hvE
  obtain ⟨ex, hw, vH, hHw, hE, hH, h0, hB, herr⟩ :=
    rule_rowSum_addChain hPLo0' hPAbs0' hPHi0' ps p0 eP.rel.toField eP.abs.toField eP.hi.toField
      hnm hPRel0' hPAbs0' hPHi0' le_rfl hAcc0 hps hMaxR vE hvE
  refine ⟨ex, hw, vH, hHw, hE, hH, h0, ?_, ?_⟩
  · have hBC' := Dy.le_sound (𝕜 := ℝ) hBC
    simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one] at hBC'
    rw [hBsum] at hB; push_cast at hB hBC'; exact hB.trans hBC'
  · have hρC' := Dy.le_sound (𝕜 := ℝ) hρC
    simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one] at hρC'
    have hαC' := Dy.le_sound (𝕜 := ℝ) hαC
    simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_natCast] at hαC'
    have hm1 := mul_le_mul_of_nonneg_left hPowLe (by linarith : (0 : ℝ) ≤ 1 + eP.rel.toField)
    have hm2 := mul_le_mul_of_nonneg_right (by linarith : (1 + eP.rel.toField) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ ps.length - 1 ≤ ρ0.toField) h0
    have hm3 := mul_le_mul_of_nonneg_left hPowLe (by positivity : 0 ≤ eP.abs.toField + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)))
    linarith

/-- Decidable check for `row_sum` FMA + add-chain update step (`m = ps.length` adds after 1 `ffma`). -/
def checkRowSumFmaStep (mBound N_max m : ℕ) (ηRes ηMRes ηStep ηMPot G ρ0 α0 B0 αStep BStep : Dy)
    (eP : DyEst) : Bool :=
  let g := dyPowUpFuel 16 (Dy.one.add (Dy.pow2 (-24))) (m + 1)
  let ρMax := (G.mul (Dy.one.add ρ0)).sub Dy.one
  let αMax := G.mul (α0.add ((Dy.ofInt N_max).mul αStep))
  let BMax := B0.add ((Dy.ofInt N_max).mul BStep)
  let δsMax := ηRes.add (ηMRes.mul (Dy.ofInt (2 * mBound)))
  let αAdd := (g.mul (eP.abs.add ((Dy.pow2 (-89)).add ((Dy.ofInt m).mul (eP.abs.add (Dy.pow2 (-124)))))))
  let BAdd := (Dy.ofInt (m + 1)).mul eP.hi
  let maxChain := ((((Dy.one.add ρMax).mul (Dy.ofInt 2)).mul g).mul (BMax.add BAdd)).add
    (((αMax.mul (Dy.ofInt 2)).add (eP.abs.add ((Dy.pow2 (-89)).add ((Dy.ofInt m).mul (eP.abs.add (Dy.pow2 (-124))))))).mul g)
  m + 1 < 2 ^ 16 && eP.valid && Dy.zero.le eP.lo && eP.rel.le ρ0 &&
  ηRes.nonneg && ηMRes.nonneg && ηStep.nonneg && ηMPot.nonneg &&
  ρ0.nonneg && α0.nonneg && B0.nonneg && αStep.nonneg && BStep.nonneg && Dy.one.le G &&
  δsMax.le Dy.one &&
  ((Dy.one.add ηRes).mul g).le (Dy.one.add ηStep) &&
  (ηMRes.mul g).le ηMPot &&
  αAdd.le αStep && BAdd.le BStep &&
  ((BMax.mul (Dy.one.add ρMax)).add αMax).le (Dy.pow2 30) &&
  (((Dy.one.add eP.rel).mul eP.hi).add eP.abs).le (Dy.pow2 30) &&
  maxChain.le (Dy.pow2 126)

/-- `deltaMaxOpt` is always in `[0, 2 * mBound]` under `RescaleHolds`. -/
private theorem RescaleHolds.deltaMaxOpt_bounds {sites : List Nat} {ftz : Bool} {mBound : ℕ} {ηRes ηM : Dy}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur sTerm : SymTerm}
    (hRes : RescaleHolds sites ftz mBound ηRes ηM unspecified envS envHw M0 mPrev mCur sTerm) :
    0 ≤ deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) ∧
    deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) ≤ (2 * mBound : ℕ) := by
  unfold deltaMaxOpt
  cases hvP : mPrev.hwVal unspecified envHw M0 with
  | none => simp
  | some vP =>
    cases hvC : mCur.hwVal unspecified envHw M0 with
    | none => simp
    | some vC =>
      obtain ⟨xP, hofP, hokP⟩ := hRes.2.2.1 vP hvP
      obtain ⟨xC, hofC, hokC⟩ := hRes.2.2.2.1 vC hvC
      obtain ⟨xP2, xC2, hofP2, hofC2, hle⟩ := hRes.2.2.2.2.1 vP vC hvP hvC
      rw [hofP, Option.some.injEq] at hofP2; subst hofP2
      rw [hofC, Option.some.injEq] at hofC2; subst hofC2
      simp only [Option.bind_some, hofP, hofC]
      unfold deltaMaxVal
      rcases hokP with rfl | ⟨mp, rfl, hmp, _⟩ <;> rcases hokC with rfl | ⟨mc, rfl, hmc, _⟩
      · exact ⟨le_rfl, by positivity⟩
      · exact ⟨le_rfl, by positivity⟩
      · exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
      · have hleR : mp ≤ mc := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle)
        have h1 := (abs_le.mp hmp).1; have h2 := (abs_le.mp hmc).2
        exact ⟨by dsimp only; linarith, by dsimp only; push_cast; linarith⟩

/-- If `shiftVal` succeeds on `mkAddChain ftz acc ps`, then it succeeds on `acc`. -/
private theorem shiftVal_mkAddChain_base_some {sites : List Nat} {ftz : Bool}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} :
    ∀ (ps : List SymTerm) (acc : SymTerm),
      checkAddChainNoMath ftz acc ps = true →
      ∀ vE, shiftVal sites unspecified envS envHw M0 (mkAddChain ftz acc ps) = some vE →
        ∃ vA, shiftVal sites unspecified envS envHw M0 acc = some vA
  | [], acc, _, vE, hvE => ⟨vE, hvE⟩
  | p :: ps, acc, hnm, vE, hvE => by
    simp only [checkAddChainNoMath, Bool.and_eq_true, Bool.not_eq_true'] at hnm
    obtain ⟨vStep, hvStep⟩ := shiftVal_mkAddChain_base_some ps (.app2 (.fbin .add { ftz := ftz } .f32) acc p) hnm.2 vE hvE
    obtain ⟨vA, _, hvA, _, _⟩ := shiftVal_app2_some hnm.1 hvStep
    exact ⟨vA, hvA⟩

/-- Prove `row_sum` `hStep` for `mkAddChain ftz (ffma.ftz acc rescale p0) ps` from one `CheckTree` boolean! -/
theorem rule_rowSum_step_fmaChain {sites : List Nat} {ftz : Bool} {mBound N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm p0 : SymTerm} {ps : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G ρ0 α0 B0 αStep BStep : Dy} {eP : DyEst} {ρ α B : ℝ}
    (hnmFma : readsMath (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) = false)
    (hnmAdd : checkAddChainNoMath ftz (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) ps = true)
    (hchk : checkRowSumFmaStep mBound N_max ps.length ηRes ηMRes ηStep ηMPot G ρ0 α0 B0 αStep BStep eP = true)
    (hρLo : ρ0.toField ≤ ρ) (hρHi : ρ ≤ G.toField * (1 + ρ0.toField) - 1)
    (hαLo : 0 ≤ α) (hαHi : α ≤ G.toField * (α0.toField + (N_max : ℝ) * αStep.toField))
    (hBLo : 0 ≤ B) (hBHi : B ≤ B0.toField + (N_max : ℝ) * BStep.toField)
    (hRes : RescaleHolds sites ftz mBound ηRes ηMRes unspecified envS envHw M0 mPrev mCur sTerm)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B ∧ |hw - ex| ≤ ρ * ex + α)
    (hp0 : ShiftDyHolds sites eP unspecified envS envHw M0 .fp32 p0)
    (hps : ∀ p ∈ ps, ShiftDyHolds sites eP unspecified envS envHw M0 .fp32 p) :
    ∀ vE' : Val ℝ, shiftVal sites unspecified envS envHw M0
        (mkAddChain ftz (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) ps) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ ex' hw' : ℝ, ∃ vH' : Val ℝ,
        (mkAddChain ftz (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) ps).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (ex' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (hw' : ExtReal ℝ) ∧
        0 ≤ ex' ∧ ex' ≤ B + BStep.toField ∧
        |hw' - ex'| ≤
          ((1 + ρ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * ex' +
          (α * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + αStep.toField) := by
  simp only [checkRowSumFmaStep, Bool.and_eq_true, DyEst.valid, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmLt, ⟨⟨hPRel0, hPAbs0⟩, hPLoHi⟩⟩, hPLo0⟩, hPρ0⟩, hηRes0⟩, hηM0⟩, _⟩, _⟩, hρ0_0⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, hδCapC⟩, hηStepC⟩, hηMC⟩, hαAddC⟩, hBAddC⟩, hAccSmC⟩, hPSmC⟩, hMaxChC⟩ := hchk
  have hPLo0' : (0 : ℝ) ≤ eP.lo.toField := by simpa [Dy.toField_zero] using Dy.le_sound (𝕜 := ℝ) hPLo0
  have hPHi0' : (0 : ℝ) ≤ eP.hi.toField := hPLo0'.trans (Dy.le_sound hPLoHi)
  have hPAbs0' : (0 : ℝ) ≤ eP.abs.toField := Dy.nonneg_sound hPAbs0
  have hρ0' : (0 : ℝ) ≤ ρ0.toField := Dy.nonneg_sound hρ0_0
  have hρ0 : 0 ≤ ρ := hρ0'.trans hρLo
  have hρP : eP.rel.toField ≤ ρ := (Dy.le_sound hPρ0).trans hρLo
  have hηM0' : (0 : ℝ) ≤ ηMRes.toField := Dy.nonneg_sound hηM0
  have hηRes0' : (0 : ℝ) ≤ ηRes.toField := Dy.nonneg_sound hηRes0
  obtain ⟨hDelta0, hDeltaLe⟩ := hRes.deltaMaxOpt_bounds
  set δs : ℝ := ηRes.toField + ηMRes.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)
  have hδs0 : 0 ≤ δs := add_nonneg hηRes0' (mul_nonneg hηM0' hDelta0)
  have hδsCapMax : (ηRes.toField : ℝ) + ηMRes.toField * ((2 * mBound : ℕ) : ℝ) ≤ 1 := by
    have hC := Dy.le_sound (𝕜 := ℝ) hδCapC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hC
    push_cast; linarith
  have hδsCap : δs ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hDeltaLe hηM0'
    dsimp only [δs]; linarith
  have hAccSmall : B * (1 + ρ) + α ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have hC := Dy.le_sound (𝕜 := ℝ) hAccSmC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_natCast] at hC
    have hm := mul_le_mul hBHi (by linarith : 1 + ρ ≤ 1 + (G.toField * (1 + ρ0.toField) - 1)) (by linarith) (by linarith)
    linarith
  have hPSmall : (1 + eP.rel.toField) * eP.hi.toField + eP.abs.toField ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have hC := Dy.le_sound (𝕜 := ℝ) hPSmC
    simpa only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2] using hC
  have hFmaAll := rule_rowSum_rescaleFma hnmFma hρ0 hαLo hBLo hPLo0' hρP hRes hδsCapMax hAcc hp0 hAccSmall hPSmall
  set u : ℝ := (2 : ℝ) ^ (-24 : ℤ)
  have h1u : (1 : ℝ) ≤ 1 + u := by dsimp only [u]; norm_num
  set g : Dy := dyPowUpFuel 16 (Dy.one.add (Dy.pow2 (-24))) (ps.length + 1)
  have hPowLe : (1 + u) ^ (ps.length + 1) ≤ g.toField := by
    have h := dyPowUpFuel_sound (𝕜 := ℝ) (base := Dy.one.add (Dy.pow2 (-24)))
      (by simp only [Dy.toField_add, Dy.toField_one, Dy.toField_pow2]; positivity) 16 (ps.length + 1) hmLt
    simpa only [Dy.toField_add, Dy.toField_one, Dy.toField_pow2, u] using h
  have hg0 : (0 : ℝ) ≤ g.toField := (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + u) _).trans hPowLe
  set ρ1 : ℝ := (1 + ρ) * (1 + δs) * (1 + u) - 1
  set α1 : ℝ := (α * (1 + δs) + eP.abs.toField) * (1 + u) + (2 : ℝ) ^ (-89 : ℤ)
  set B1 : ℝ := B + eP.hi.toField
  have hProdGe1 : (1 : ℝ) ≤ (1 + δs) * (1 + u) := one_le_mul_of_one_le_of_one_le (by linarith) h1u
  have hρ1_0 : 0 ≤ ρ1 := by
    have h1 : 1 ≤ (1 + ρ) * ((1 + δs) * (1 + u)) := one_le_mul_of_one_le_of_one_le (by linarith) hProdGe1
    dsimp only [ρ1]; linarith
  have hα1_0 : 0 ≤ α1 := by dsimp only [α1]; positivity
  have hB1_0 : 0 ≤ B1 := add_nonneg hBLo hPHi0'
  have hρP1 : eP.rel.toField ≤ ρ1 := by
    have h1 : 1 + ρ ≤ (1 + ρ) * ((1 + δs) * (1 + u)) := le_mul_of_one_le_right (by linarith) hProdGe1
    dsimp only [ρ1]; linarith
  have hFma : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B1 ∧ |hw - ex| ≤ ρ1 * ex + α1 := by
    intro vE hvE
    obtain ⟨_, ex, hw, vH, hHw, hE, hH, h0, hB', herr⟩ := hFmaAll vE hvE
    refine ⟨ex, hw, vH, hHw, hE, hH, h0, hB', ?_⟩
    simpa only [ρ1, α1, δs, u, add_assoc] using herr
  have hPowMul : (1 + ρ1) * (1 + u) ^ ps.length = (1 + ρ) * ((1 + δs) * (1 + u) ^ (ps.length + 1)) := by
    dsimp only [ρ1]; rw [pow_succ]; ring
  have hαChainLe : (α1 + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * (1 + u) ^ ps.length ≤
      α * ((1 + δs) * (1 + u) ^ (ps.length + 1)) +
      (eP.abs.toField + (2 : ℝ) ^ (-89 : ℤ) + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * g.toField := by
    dsimp only [α1]
    have h0a : (0 : ℝ) ≤ (2 : ℝ) ^ (-89 : ℤ) + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) := by positivity
    have ht1 : (2 : ℝ) ^ (-89 : ℤ) + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) ≤
        ((2 : ℝ) ^ (-89 : ℤ) + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * (1 + u) :=
      le_mul_of_one_le_right h0a h1u
    have ht2 : (α * (1 + δs) + eP.abs.toField) * (1 + u) + (2 : ℝ) ^ (-89 : ℤ) +
        (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) ≤
        (α * (1 + δs) + (eP.abs.toField + (2 : ℝ) ^ (-89 : ℤ) + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)))) * (1 + u) := by
      linarith only [ht1]
    have ht3 := mul_le_mul_of_nonneg_right ht2 (pow_nonneg (by linarith only [h1u] : (0 : ℝ) ≤ 1 + u) ps.length)
    have ht4 := mul_le_mul_of_nonneg_left hPowLe (add_nonneg hPAbs0' h0a)
    rw [pow_succ] at ht4 ⊢
    linarith only [ht3, ht4]
  have hFactorLe : (1 + δs) * (1 + u) ^ (ps.length + 1) ≤
      1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) := by
    have hS := Dy.le_sound (𝕜 := ℝ) hηStepC
    have hM := Dy.le_sound (𝕜 := ℝ) hηMC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one] at hS hM
    have h1 := mul_le_mul_of_nonneg_left hPowLe (by linarith only [hδs0] : 0 ≤ 1 + δs)
    have h2 : (1 + δs) * g.toField = (1 + ηRes.toField) * g.toField +
        (ηMRes.toField * g.toField) * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) := by
      dsimp only [δs]; ring
    have h3 := mul_le_mul_of_nonneg_right hM hDelta0
    linarith only [h1, h2, h3, hS]
  have hBsum : B1 + (ps.length : ℝ) * eP.hi.toField = B + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField := by
    dsimp only [B1]; push_cast; ring
  have hMaxChain : ((1 + ρ1) * (1 + u) ^ ps.length) * (B1 + (ps.length : ℝ) * eP.hi.toField) +
      (α1 + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * (1 + u) ^ ps.length ≤ (2 : ℝ) ^ (126 : ℤ) := by
    have hC := Dy.le_sound (𝕜 := ℝ) hMaxChC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
      Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_ofNat] at hC
    rw [hPowMul, hBsum]
    have hPow0 : (0 : ℝ) ≤ (1 + u) ^ (ps.length + 1) := pow_nonneg (by linarith only [h1u]) _
    have hFac0 : (0 : ℝ) ≤ (1 + δs) * (1 + u) ^ (ps.length + 1) := mul_nonneg (by linarith only [hδs0]) hPow0
    have hFac2 : (1 + δs) * (1 + u) ^ (ps.length + 1) ≤ 2 * g.toField :=
      mul_le_mul (by linarith only [hδsCap] : 1 + δs ≤ 2) hPowLe hPow0 (by norm_num)
    have h1 : (1 + ρ) * ((1 + δs) * (1 + u) ^ (ps.length + 1)) * (B + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField) ≤
        ((1 + (G.toField * (1 + ρ0.toField) - 1)) * 2 * g.toField) *
          ((B0.toField + (N_max : ℝ) * BStep.toField) + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField) := by
      have ha : (1 + ρ) * ((1 + δs) * (1 + u) ^ (ps.length + 1)) ≤ (1 + (G.toField * (1 + ρ0.toField) - 1)) * (2 * g.toField) :=
        mul_le_mul (by linarith only [hρHi]) hFac2 hFac0 (by linarith only [hρ0, hρHi])
      have hb : B + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField ≤ (B0.toField + (N_max : ℝ) * BStep.toField) + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField := by
        linarith only [hBHi]
      have hBpos : (0 : ℝ) ≤ B + ((ps.length + 1 : ℕ) : ℝ) * eP.hi.toField :=
        add_nonneg hBLo (mul_nonneg (Nat.cast_nonneg _) hPHi0')
      have hRpos : (0 : ℝ) ≤ (1 + (G.toField * (1 + ρ0.toField) - 1)) * (2 * g.toField) :=
        mul_nonneg (by linarith only [hρ0, hρHi]) (mul_nonneg (by norm_num) hg0)
      have hm := mul_le_mul ha hb hBpos hRpos
      simpa only [mul_assoc] using hm
    have h2 : α * ((1 + δs) * (1 + u) ^ (ps.length + 1)) ≤ (G.toField * (α0.toField + (N_max : ℝ) * αStep.toField)) * 2 * g.toField := by
      have hm := mul_le_mul hαHi hFac2 hFac0 (by linarith only [hαLo, hαHi])
      simpa only [mul_assoc] using hm
    push_cast at h1 hC hαChainLe ⊢
    linarith only [h1, h2, hαChainLe, hC]
  intro vE' hvE'
  obtain ⟨vBase, hvBase⟩ := shiftVal_mkAddChain_base_some ps (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) hnmAdd vE' hvE'
  have hNoDrop := (hFmaAll vBase hvBase).1
  obtain ⟨ex', hw', vH', hHw, hE, hH, h0, hB', herr⟩ :=
    rule_rowSum_addChain hPLo0' hPAbs0' hPHi0' ps (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0)
      ρ1 α1 B1 hnmAdd hρ1_0 hα1_0 hB1_0 hρP1 hFma hps hMaxChain vE' hvE'
  refine ⟨hNoDrop, ex', hw', vH', hHw, hE, hH, h0, ?_, ?_⟩
  · have hBC := Dy.le_sound (𝕜 := ℝ) hBAddC
    simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one] at hBC
    rw [hBsum] at hB'; push_cast at hB' hBC; linarith only [hB', hBC]
  · have hαC := Dy.le_sound (𝕜 := ℝ) hαAddC
    simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_natCast] at hαC
    rw [hPowMul] at herr
    have hm1 := mul_le_mul_of_nonneg_left hFactorLe (by linarith only [hρ0] : 0 ≤ 1 + ρ)
    have hm2 := mul_le_mul_of_nonneg_right (by linarith only [hm1] : (1 + ρ) * ((1 + δs) * (1 + u) ^ (ps.length + 1)) - 1 ≤
        (1 + ρ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) h0
    have hm3 := mul_le_mul_of_nonneg_left hFactorLe hαLo
    linarith only [herr, hαChainLe, hαC, hm2, hm3]

/-- Decidable check for `row_sum` Mul + add-chain update step (`m = ps.length` adds after `mul`). -/
def checkRowSumMulStep (mBound N_max m : ℕ) (ηRes ηMRes ηStep ηMPot G ρ0 α0 B0 αStep BStep : Dy)
    (eP : DyEst) : Bool :=
  let g := dyPowUpFuel 16 (Dy.one.add (Dy.pow2 (-24))) (m + 1)
  let ρMax := (G.mul (Dy.one.add ρ0)).sub Dy.one
  let αMax := G.mul (α0.add ((Dy.ofInt N_max).mul αStep))
  let BMax := B0.add ((Dy.ofInt N_max).mul BStep)
  let δsMax := ηRes.add (ηMRes.mul (Dy.ofInt (2 * mBound)))
  let αAdd := g.mul ((Dy.pow2 (-90)).add ((Dy.ofInt m).mul (eP.abs.add (Dy.pow2 (-124)))))
  let BAdd := (Dy.ofInt m).mul eP.hi
  let maxChain := ((((Dy.one.add ρMax).mul (Dy.ofInt 2)).mul g).mul (BMax.add BAdd)).add
    (((αMax.mul (Dy.ofInt 2)).add ((Dy.pow2 (-90)).add ((Dy.ofInt m).mul (eP.abs.add (Dy.pow2 (-124)))))).mul g)
  m + 1 < 2 ^ 16 && eP.valid && Dy.zero.le eP.lo && eP.rel.le ρ0 &&
  ηRes.nonneg && ηMRes.nonneg && ηStep.nonneg && ηMPot.nonneg &&
  ρ0.nonneg && α0.nonneg && B0.nonneg && αStep.nonneg && BStep.nonneg && Dy.one.le G &&
  δsMax.le Dy.one &&
  ((Dy.one.add ηRes).mul g).le (Dy.one.add ηStep) &&
  (ηMRes.mul g).le ηMPot &&
  αAdd.le αStep && BAdd.le BStep &&
  ((BMax.mul (Dy.one.add ρMax)).add αMax).le (Dy.pow2 30) &&
  maxChain.le (Dy.pow2 126)

/-- Prove `row_sum` `hStep` for `mkAddChain ftz (mul.ftz acc rescale) ps` from one `CheckTree` boolean! -/
theorem rule_rowSum_step_mulChain {sites : List Nat} {ftz : Bool} {mBound N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ps : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G ρ0 α0 B0 αStep BStep : Dy} {eP : DyEst} {ρ α B : ℝ}
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = false)
    (hnmAdd : checkAddChainNoMath ftz (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) ps = true)
    (hchk : checkRowSumMulStep mBound N_max ps.length ηRes ηMRes ηStep ηMPot G ρ0 α0 B0 αStep BStep eP = true)
    (hρLo : ρ0.toField ≤ ρ) (hρHi : ρ ≤ G.toField * (1 + ρ0.toField) - 1)
    (hαLo : 0 ≤ α) (hαHi : α ≤ G.toField * (α0.toField + (N_max : ℝ) * αStep.toField))
    (hBLo : 0 ≤ B) (hBHi : B ≤ B0.toField + (N_max : ℝ) * BStep.toField)
    (hRes : RescaleHolds sites ftz mBound ηRes ηMRes unspecified envS envHw M0 mPrev mCur sTerm)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B ∧ |hw - ex| ≤ ρ * ex + α)
    (hps : ∀ p ∈ ps, ShiftDyHolds sites eP unspecified envS envHw M0 .fp32 p) :
    ∀ vE' : Val ℝ, shiftVal sites unspecified envS envHw M0
        (mkAddChain ftz (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) ps) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ ex' hw' : ℝ, ∃ vH' : Val ℝ,
        (mkAddChain ftz (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) ps).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (ex' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (hw' : ExtReal ℝ) ∧
        0 ≤ ex' ∧ ex' ≤ B + BStep.toField ∧
        |hw' - ex'| ≤
          ((1 + ρ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * ex' +
          (α * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + αStep.toField) := by
  simp only [checkRowSumMulStep, Bool.and_eq_true, DyEst.valid, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmLt, ⟨⟨hPRel0, hPAbs0⟩, hPLoHi⟩⟩, hPLo0⟩, hPρ0⟩, hηRes0⟩, hηM0⟩, _⟩, _⟩, hρ0_0⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, hδCapC⟩, hηStepC⟩, hηMC⟩, hαAddC⟩, hBAddC⟩, hAccSmC⟩, hMaxChC⟩ := hchk
  have hPLo0' : (0 : ℝ) ≤ eP.lo.toField := by simpa [Dy.toField_zero] using Dy.le_sound (𝕜 := ℝ) hPLo0
  have hPHi0' : (0 : ℝ) ≤ eP.hi.toField := hPLo0'.trans (Dy.le_sound hPLoHi)
  have hPAbs0' : (0 : ℝ) ≤ eP.abs.toField := Dy.nonneg_sound hPAbs0
  have hρ0' : (0 : ℝ) ≤ ρ0.toField := Dy.nonneg_sound hρ0_0
  have hρ0 : 0 ≤ ρ := hρ0'.trans hρLo
  have hρP : eP.rel.toField ≤ ρ := (Dy.le_sound hPρ0).trans hρLo
  have hηM0' : (0 : ℝ) ≤ ηMRes.toField := Dy.nonneg_sound hηM0
  have hηRes0' : (0 : ℝ) ≤ ηRes.toField := Dy.nonneg_sound hηRes0
  obtain ⟨hDelta0, hDeltaLe⟩ := hRes.deltaMaxOpt_bounds
  set δs : ℝ := ηRes.toField + ηMRes.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)
  have hδs0 : 0 ≤ δs := add_nonneg hηRes0' (mul_nonneg hηM0' hDelta0)
  have hδsCapMax : (ηRes.toField : ℝ) + ηMRes.toField * ((2 * mBound : ℕ) : ℝ) ≤ 1 := by
    have hC := Dy.le_sound (𝕜 := ℝ) hδCapC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hC
    push_cast; linarith
  have hδsCap : δs ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hDeltaLe hηM0'
    dsimp only [δs]; linarith
  have hAccSmall : B * (1 + ρ) + α ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have hC := Dy.le_sound (𝕜 := ℝ) hAccSmC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_natCast] at hC
    have hm := mul_le_mul hBHi (by linarith : 1 + ρ ≤ 1 + (G.toField * (1 + ρ0.toField) - 1)) (by linarith) (by linarith)
    linarith
  have hMulAll := rule_rowSum_rescaleMul hnmMul hρ0 hαLo hBLo hRes hδsCapMax hAcc hAccSmall
  set u : ℝ := (2 : ℝ) ^ (-24 : ℤ)
  have h1u : (1 : ℝ) ≤ 1 + u := by dsimp only [u]; norm_num
  set g : Dy := dyPowUpFuel 16 (Dy.one.add (Dy.pow2 (-24))) (ps.length + 1)
  have hPowLe : (1 + u) ^ (ps.length + 1) ≤ g.toField := by
    have h := dyPowUpFuel_sound (𝕜 := ℝ) (base := Dy.one.add (Dy.pow2 (-24)))
      (by simp only [Dy.toField_add, Dy.toField_one, Dy.toField_pow2]; positivity) 16 (ps.length + 1) hmLt
    simpa only [Dy.toField_add, Dy.toField_one, Dy.toField_pow2, u] using h
  have hg0 : (0 : ℝ) ≤ g.toField := (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + u) _).trans hPowLe
  set ρ1 : ℝ := (1 + ρ) * (1 + δs) * (1 + u) - 1
  set α1 : ℝ := α * (1 + δs) * (1 + u) + (2 : ℝ) ^ (-90 : ℤ)
  have hProdGe1 : (1 : ℝ) ≤ (1 + δs) * (1 + u) := one_le_mul_of_one_le_of_one_le (by linarith) h1u
  have hρ1_0 : 0 ≤ ρ1 := by
    have h1 : 1 ≤ (1 + ρ) * ((1 + δs) * (1 + u)) := one_le_mul_of_one_le_of_one_le (by linarith) hProdGe1
    dsimp only [ρ1]; linarith
  have hα1_0 : 0 ≤ α1 := by dsimp only [α1]; positivity
  have hρP1 : eP.rel.toField ≤ ρ1 := by
    have h1 : 1 + ρ ≤ (1 + ρ) * ((1 + δs) * (1 + u)) := le_mul_of_one_le_right (by linarith) hProdGe1
    dsimp only [ρ1]; linarith
  have hMul : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = some vE →
      ∃ ex hw : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
        0 ≤ ex ∧ ex ≤ B ∧ |hw - ex| ≤ ρ1 * ex + α1 := by
    intro vE hvE
    obtain ⟨_, ex, hw, vH, hHw, hE, hH, h0, hB', herr⟩ := hMulAll vE hvE
    refine ⟨ex, hw, vH, hHw, hE, hH, h0, hB', ?_⟩
    simpa only [ρ1, α1, δs, u, add_assoc] using herr
  have hPowMul : (1 + ρ1) * (1 + u) ^ ps.length = (1 + ρ) * ((1 + δs) * (1 + u) ^ (ps.length + 1)) := by
    dsimp only [ρ1]; rw [pow_succ]; ring
  have hαChainLe : (α1 + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * (1 + u) ^ ps.length ≤
      α * ((1 + δs) * (1 + u) ^ (ps.length + 1)) +
      ((2 : ℝ) ^ (-90 : ℤ) + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * g.toField := by
    dsimp only [α1]
    have h0a : (0 : ℝ) ≤ (2 : ℝ) ^ (-90 : ℤ) + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) := by positivity
    have ht1 := le_mul_of_one_le_right h0a h1u
    have ht2 : α * (1 + δs) * (1 + u) + (2 : ℝ) ^ (-90 : ℤ) +
        (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)) ≤
        (α * (1 + δs) + ((2 : ℝ) ^ (-90 : ℤ) + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ)))) * (1 + u) := by
      linarith only [ht1]
    have ht3 := mul_le_mul_of_nonneg_right ht2 (pow_nonneg (by linarith only [h1u] : (0 : ℝ) ≤ 1 + u) ps.length)
    have ht4 := mul_le_mul_of_nonneg_left hPowLe h0a
    rw [pow_succ] at ht4 ⊢
    linarith only [ht3, ht4]
  have hFactorLe : (1 + δs) * (1 + u) ^ (ps.length + 1) ≤
      1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) := by
    have hS := Dy.le_sound (𝕜 := ℝ) hηStepC
    have hM := Dy.le_sound (𝕜 := ℝ) hηMC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one] at hS hM
    have h1 := mul_le_mul_of_nonneg_left hPowLe (by linarith only [hδs0] : 0 ≤ 1 + δs)
    have h2 : (1 + δs) * g.toField = (1 + ηRes.toField) * g.toField +
        (ηMRes.toField * g.toField) * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) := by
      dsimp only [δs]; ring
    have h3 := mul_le_mul_of_nonneg_right hM hDelta0
    linarith only [h1, h2, h3, hS]
  have hMaxChain : ((1 + ρ1) * (1 + u) ^ ps.length) * (B + (ps.length : ℝ) * eP.hi.toField) +
      (α1 + (ps.length : ℝ) * (eP.abs.toField + (2 : ℝ) ^ (-124 : ℤ))) * (1 + u) ^ ps.length ≤ (2 : ℝ) ^ (126 : ℤ) := by
    have hC := Dy.le_sound (𝕜 := ℝ) hMaxChC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
      Int.cast_natCast, Int.cast_ofNat] at hC
    rw [hPowMul]
    have hPow0 : (0 : ℝ) ≤ (1 + u) ^ (ps.length + 1) := pow_nonneg (by linarith only [h1u]) _
    have hFac0 : (0 : ℝ) ≤ (1 + δs) * (1 + u) ^ (ps.length + 1) := mul_nonneg (by linarith only [hδs0]) hPow0
    have hFac2 : (1 + δs) * (1 + u) ^ (ps.length + 1) ≤ 2 * g.toField :=
      mul_le_mul (by linarith only [hδsCap] : 1 + δs ≤ 2) hPowLe hPow0 (by norm_num)
    have h1 : (1 + ρ) * ((1 + δs) * (1 + u) ^ (ps.length + 1)) * (B + (ps.length : ℝ) * eP.hi.toField) ≤
        ((1 + (G.toField * (1 + ρ0.toField) - 1)) * 2 * g.toField) *
          ((B0.toField + (N_max : ℝ) * BStep.toField) + (ps.length : ℝ) * eP.hi.toField) := by
      have ha : (1 + ρ) * ((1 + δs) * (1 + u) ^ (ps.length + 1)) ≤ (1 + (G.toField * (1 + ρ0.toField) - 1)) * (2 * g.toField) :=
        mul_le_mul (by linarith only [hρHi]) hFac2 hFac0 (by linarith only [hρ0, hρHi])
      have hb : B + (ps.length : ℝ) * eP.hi.toField ≤ (B0.toField + (N_max : ℝ) * BStep.toField) + (ps.length : ℝ) * eP.hi.toField := by
        linarith only [hBHi]
      have hBpos : (0 : ℝ) ≤ B + (ps.length : ℝ) * eP.hi.toField :=
        add_nonneg hBLo (mul_nonneg (Nat.cast_nonneg _) hPHi0')
      have hRpos : (0 : ℝ) ≤ (1 + (G.toField * (1 + ρ0.toField) - 1)) * (2 * g.toField) :=
        mul_nonneg (by linarith only [hρ0, hρHi]) (mul_nonneg (by norm_num) hg0)
      have hm := mul_le_mul ha hb hBpos hRpos
      simpa only [mul_assoc] using hm
    have h2 : α * ((1 + δs) * (1 + u) ^ (ps.length + 1)) ≤ (G.toField * (α0.toField + (N_max : ℝ) * αStep.toField)) * 2 * g.toField := by
      have hm := mul_le_mul hαHi hFac2 hFac0 (by linarith only [hαLo, hαHi])
      simpa only [mul_assoc] using hm
    linarith only [h1, h2, hαChainLe, hC]
  intro vE' hvE'
  obtain ⟨vBase, hvBase⟩ := shiftVal_mkAddChain_base_some ps (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) hnmAdd vE' hvE'
  have hNoDrop := (hMulAll vBase hvBase).1
  obtain ⟨ex', hw', vH', hHw, hE, hH, h0, hB', herr⟩ :=
    rule_rowSum_addChain hPLo0' hPAbs0' hPHi0' ps (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm)
      ρ1 α1 B hnmAdd hρ1_0 hα1_0 hBLo hρP1 hMul hps hMaxChain vE' hvE'
  refine ⟨hNoDrop, ex', hw', vH', hHw, hE, hH, h0, ?_, ?_⟩
  · have hBC := Dy.le_sound (𝕜 := ℝ) hBAddC
    simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] at hBC
    linarith only [hB', hBC]
  · have hαC := Dy.le_sound (𝕜 := ℝ) hαAddC
    simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_natCast] at hαC
    rw [hPowMul] at herr
    have hm1 := mul_le_mul_of_nonneg_left hFactorLe (by linarith only [hρ0] : 0 ≤ 1 + ρ)
    have hm2 := mul_le_mul_of_nonneg_right (by linarith only [hm1] : (1 + ρ) * ((1 + δs) * (1 + u) ^ (ps.length + 1)) - 1 ≤
        (1 + ρ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) h0
    have hm3 := mul_le_mul_of_nonneg_left hFactorLe hαLo
    linarith only [herr, hαChainLe, hαC, hm2, hm3]

/-- Decidable check comparing `rule_shift_rowSumFold` final bounds against `out : DyEst`. -/
def checkRowSumFoldOut (N_max : ℕ) (G ρ0 α0 B0 αStep BStep : Dy) (out : DyEst) : Bool :=
  let ρF := (G.mul (Dy.one.add ρ0)).sub Dy.one
  let αF := G.mul (α0.add ((Dy.ofInt N_max).mul αStep))
  let BF := B0.add ((Dy.ofInt N_max).mul BStep)
  out.valid && out.lo.le Dy.zero && ρF.le out.rel && αF.le out.abs && BF.le out.hi

/-- Zero-tactic `rule_shift_rowSumFoldCall` wrapper using `checkRowSumFoldOut`. -/
theorem rule_shift_rowSumFoldCall_dy {S : KernelNumericsSummary} {N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm} {G ρ0 α0 B0 αStep BStep : Dy} {out : DyEst}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hkLe : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hchk : checkRowSumFoldOut N_max G ρ0 α0 B0 αStep BStep out = true)
    (hFold : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
          0 ≤ ex ∧ ex ≤ B0.toField + (N_max : ℝ) * BStep.toField ∧
          |hw - ex| ≤
            (G.toField * (1 + ρ0.toField) - 1) * ex +
            G.toField * (α0.toField + (N_max : ℝ) * αStep.toField)) :
    ShiftDyHolds S.shiftSites out unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
  simp only [checkRowSumFoldOut, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hVal, hLo0⟩, hρC⟩, hαC⟩, hBC⟩ := hchk
  refine rule_shift_rowSumFoldCall hsh hagS hagH htNoR htNe hkNoR hkNe hkLe hVal hLo0 ?_ ?_ ?_ hFold
  · simpa only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hρC
  · simpa only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hαC
  · simpa only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hBC

/-- Left-associated `mmaAcc` chain: `((acc + d0) + d1) + ...`. -/
def mkMmaChain : SymTerm → List SymTerm → SymTerm
  | acc, [] => acc
  | acc, d :: ds => mkMmaChain (.app2 .mmaAcc acc d) ds

/-- If `shiftVal` succeeds on `mkMmaChain acc ds`, then it succeeds on `acc`. -/
private theorem shiftVal_mkMmaChain_base_some {sites : List Nat}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} :
    ∀ (ds : List SymTerm) (acc : SymTerm) (vE : Val ℝ),
      shiftVal sites unspecified envS envHw M0 (mkMmaChain acc ds) = some vE →
      ∃ vA, shiftVal sites unspecified envS envHw M0 acc = some vA
  | [], acc, vE, hvE => ⟨vE, hvE⟩
  | d :: ds, acc, vE, hvE => by
    obtain ⟨vStep, hvStep⟩ := shiftVal_mkMmaChain_base_some ds (.app2 .mmaAcc acc d) vE hvE
    obtain ⟨vA, _, hvA, _, _⟩ := shiftVal_app2_some rfl hvStep
    exact ⟨vA, hvA⟩

/-- Inductive `avgMma` MMA-chain lemma: chains `m = ds.length` uniform `rule_avgMma_mmaStep` applications. -/
theorem rule_avgMma_mmaChain {sites : List Nat}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {ty : FTy} {n : Nat} {eP eV : DyEst} {V : ℝ}
    (hV0 : 0 ≤ V) (heP0 : (0 : ℝ) ≤ eP.lo.toField) (hePHi0 : (0 : ℝ) ≤ eP.hi.toField)
    (hePRel0 : (0 : ℝ) ≤ eP.rel.toField) (hePAbs0 : (0 : ℝ) ≤ eP.abs.toField)
    (heVRel0 : (0 : ℝ) ≤ eV.rel.toField) (heVAbs0 : (0 : ℝ) ≤ eV.abs.toField)
    (heVLe : eV.size.toField ≤ V) :
    let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
    let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
    let hwSzP : ℝ := eP.size.toField + errP
    let hwSzV : ℝ := eV.size.toField + errV
    let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
      ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
    let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
    let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
    let su : ℝ := step + u
    let lamP : ℝ := eV.abs.toField * (1 + eP.rel.toField)
    let τAdd : ℝ := (n : ℝ) * (eP.abs.toField * hwSzV) + step * pad + (2 : ℝ) ^ (-148 : ℤ)
    ∀ (ds : List SymTerm) (acc : SymTerm) (κ lam τ Lm : ℝ),
      0 ≤ κ → 0 ≤ lam → 0 ≤ τ → 0 ≤ Lm →
      eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ →
      (∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          acc.hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          weightSumVal sites unspecified envS envHw envW M0 acc = some W ∧
          0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
          |oH - oE| ≤ κ * S_m + lam * W + τ) →
      (∀ d ∈ ds, UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d ∧ isDotCallTerm d) →
      (((1 + κ) * (1 + su) ^ ds.length) * V +
          (lam + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length) *
          (Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (τ + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤ FloatFormat.fp32.maxFinite →
      ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (mkMmaChain acc ds) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          (mkMmaChain acc ds).hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          weightSumVal sites unspecified envS envHw envW M0 (mkMmaChain acc ds) = some W ∧
          0 ≤ W ∧ W ≤ Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField) ∧
          0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
          |oH - oE| ≤
            ((1 + κ) * (1 + su) ^ ds.length - 1) * S_m +
            ((lam + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length) * W +
            (τ + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length := by
  intro errP errV hwSzP hwSzV pad u step su lamP τAdd ds
  have hSzP0 : (0 : ℝ) ≤ eP.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hSzV0 : (0 : ℝ) ≤ eV.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hhwV0 : 0 ≤ hwSzV := by dsimp only [hwSzV, errV]; positivity
  have hpad0 : 0 ≤ pad := le_max_of_le_left (by positivity)
  have hstep0 : 0 ≤ step := by dsimp only [step, u]; positivity
  have hsu0 : 0 ≤ su := by dsimp only [su, u]; linarith only [hstep0, show (0 : ℝ) ≤ (2 : ℝ) ^ (-23 : ℤ) by positivity]
  have h1su : (1 : ℝ) ≤ 1 + su := by linarith only [hsu0]
  have h1su0 : (0 : ℝ) ≤ 1 + su := by linarith only [hsu0]
  have hlamP0 : 0 ≤ lamP := mul_nonneg heVAbs0 (by linarith only [hePRel0])
  have hsp0 : 0 ≤ step * pad + (2 : ℝ) ^ (-148 : ℤ) :=
    add_nonneg (mul_nonneg hstep0 hpad0) (by positivity)
  have hτAdd0 : 0 ≤ τAdd :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hePAbs0 hhwV0)) (mul_nonneg hstep0 hpad0)) (by positivity)
  have hnp0 : (0 : ℝ) ≤ (n : ℝ) * eP.hi.toField := mul_nonneg (Nat.cast_nonneg n) hePHi0
  induction ds with
  | nil =>
    intro acc κ lam τ Lm _ _ _ _ _ hAcc _ _ vE hvE
    obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ := hAcc vE hvE
    exact ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, by simpa using hWLm, hS0, hoS, hSV, by simpa using herr⟩
  | cons d ds ih =>
    intro acc κ lam τ Lm hκ0 hlam0 hτ0 hLm0 hκP hAcc hds hMax
    have hPowPsGe1 : (1 : ℝ) ≤ (1 + su) ^ ds.length := one_le_pow₀ h1su
    have hPowPs0 : (0 : ℝ) ≤ (1 + su) ^ ds.length := by linarith only [hPowPsGe1]
    have hlen0 : (0 : ℝ) ≤ (ds.length : ℝ) := Nat.cast_nonneg ds.length
    have hMax1 :
        ((1 + (κ + su * (1 + κ))) * V + (lam + lamP) * (1 + su)) * (Lm + (n : ℝ) * eP.hi.toField) +
          ((τ + (n : ℝ) * (eP.abs.toField * hwSzV)) * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ)) ≤
          FloatFormat.fp32.maxFinite := by
      have hκLe : 1 + (κ + su * (1 + κ)) ≤ (1 + κ) * (1 + su) ^ (ds.length + 1) := by
        have h1 : 1 + (κ + su * (1 + κ)) = (1 + κ) * (1 + su) := by ring
        rw [h1, pow_succ]
        have hm := le_mul_of_one_le_left (mul_nonneg (by linarith only [hκ0] : (0 : ℝ) ≤ 1 + κ) h1su0) hPowPsGe1
        have hassoc : (1 + κ) * ((1 + su) ^ ds.length * (1 + su)) = (1 + su) ^ ds.length * ((1 + κ) * (1 + su)) := by ring
        linarith only [hm, hassoc]
      have hlamLe : (lam + lamP) * (1 + su) ≤ (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * (1 + su) ^ (ds.length + 1) := by
        have h1 : lam + lamP ≤ lam + ((ds.length + 1 : ℕ) : ℝ) * lamP := by
          have := mul_nonneg hlen0 hlamP0; push_cast; linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right h1 h1su0
        rw [pow_succ]
        have h3 := le_mul_of_one_le_left
          (mul_nonneg (add_nonneg hlam0 (mul_nonneg (Nat.cast_nonneg (ds.length + 1)) hlamP0)) h1su0) hPowPsGe1
        have hassoc : (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * ((1 + su) ^ ds.length * (1 + su)) =
            (1 + su) ^ ds.length * ((lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * (1 + su)) := by ring
        linarith only [h2, h3, hassoc]
      have hLmLe : Lm + (n : ℝ) * eP.hi.toField ≤ Lm + ((ds.length + 1 : ℕ) : ℝ) * ((n : ℝ) * eP.hi.toField) := by
        have := mul_nonneg hlen0 hnp0; push_cast; linarith only [this]
      have hτLe : (τ + (n : ℝ) * (eP.abs.toField * hwSzV)) * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ) ≤
          (τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd) * (1 + su) ^ (ds.length + 1) := by
        have ht1 : step * pad + (2 : ℝ) ^ (-148 : ℤ) ≤ (step * pad + (2 : ℝ) ^ (-148 : ℤ)) * (1 + su) :=
          le_mul_of_one_le_right hsp0 h1su
        have ht2 : τ + (n : ℝ) * (eP.abs.toField * hwSzV) + (step * pad + (2 : ℝ) ^ (-148 : ℤ)) ≤
            τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd := by
          have h1 := mul_nonneg hlen0 hτAdd0
          have hdef : τAdd = (n : ℝ) * (eP.abs.toField * hwSzV) + (step * pad + (2 : ℝ) ^ (-148 : ℤ)) := by
            dsimp only [τAdd]; ring
          push_cast; linarith only [h1, hdef]
        have ht3 := mul_le_mul_of_nonneg_right ht2 h1su0
        rw [pow_succ]
        have ht4 := le_mul_of_one_le_left
          (mul_nonneg (add_nonneg hτ0 (mul_nonneg (Nat.cast_nonneg (ds.length + 1)) hτAdd0)) h1su0) hPowPsGe1
        have hassoc : (τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd) * ((1 + su) ^ ds.length * (1 + su)) =
            (1 + su) ^ ds.length * ((τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd) * (1 + su)) := by ring
        linarith only [ht1, ht3, ht4, hassoc]
      have hmA : (1 + (κ + su * (1 + κ))) * V + (lam + lamP) * (1 + su) ≤
          ((1 + κ) * (1 + su) ^ (ds.length + 1)) * V + (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * (1 + su) ^ (ds.length + 1) :=
        add_le_add (mul_le_mul_of_nonneg_right hκLe hV0) hlamLe
      have hR0 : (0 : ℝ) ≤ ((1 + κ) * (1 + su) ^ (ds.length + 1)) * V +
          (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * (1 + su) ^ (ds.length + 1) :=
        add_nonneg (mul_nonneg (mul_nonneg (by linarith only [hκ0]) (pow_nonneg h1su0 _)) hV0)
          (mul_nonneg (add_nonneg hlam0 (mul_nonneg (Nat.cast_nonneg (ds.length + 1)) hlamP0)) (pow_nonneg h1su0 _))
      have hmB := mul_le_mul hmA hLmLe (add_nonneg hLm0 hnp0) hR0
      simp only [List.length_cons] at hMax
      linarith only [hmB, hτLe, hMax]
    have hd1 := hds d (List.Mem.head _)
    have hStep1 := rule_avgMma_mmaStep htc hκ0 hlam0 hV0 hτ0 hLm0 heP0 heVLe hκP hAcc hd1.1 hd1.2 hMax1
    set κ1 : ℝ := (1 + κ) * (1 + su) - 1
    set lam1 : ℝ := (lam + lamP) * (1 + su)
    set τ1 : ℝ := (τ + τAdd) * (1 + su)
    set Lm1 : ℝ := Lm + (n : ℝ) * eP.hi.toField
    have hκ1_ge : κ ≤ κ1 := by
      have hm := le_mul_of_one_le_right (by linarith only [hκ0] : (0 : ℝ) ≤ 1 + κ) h1su
      dsimp only [κ1]; linarith only [hm]
    have hκ1_0 : 0 ≤ κ1 := hκ0.trans hκ1_ge
    have hlam1_0 : 0 ≤ lam1 := mul_nonneg (add_nonneg hlam0 hlamP0) h1su0
    have hτ1_0 : 0 ≤ τ1 := mul_nonneg (add_nonneg hτ0 hτAdd0) h1su0
    have hLm1_0 : 0 ≤ Lm1 := add_nonneg hLm0 hnp0
    have hκP1 : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ1 := hκP.trans hκ1_ge
    have hAcc1 : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc acc d) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          (SymTerm.app2 .mmaAcc acc d).hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc acc d) = some W ∧
          0 ≤ W ∧ W ≤ Lm1 ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
          |oH - oE| ≤ κ1 * S_m + lam1 * W + τ1 := by
      intro vE hvE
      obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ := hStep1 vE hvE
      refine ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr.trans ?_⟩
      have ht : step * pad + (2 : ℝ) ^ (-148 : ℤ) ≤ (step * pad + (2 : ℝ) ^ (-148 : ℤ)) * (1 + su) :=
        le_mul_of_one_le_right hsp0 h1su
      have hτEq : τ1 = (τ + (n : ℝ) * (eP.abs.toField * hwSzV)) * (1 + su) + (step * pad + (2 : ℝ) ^ (-148 : ℤ)) * (1 + su) := by
        dsimp only [τ1, τAdd]; ring
      have hκEq1 : κ1 = (1 + κ) * (1 + su) - 1 := rfl
      have hlamEq1 : lam1 = (lam + eV.abs.toField * (1 + eP.rel.toField)) * (1 + su) := rfl
      rw [hκEq1, hlamEq1, hτEq]
      linarith only [ht]
    have hκEq : (1 + κ1) * (1 + su) ^ ds.length = (1 + κ) * (1 + su) ^ (ds.length + 1) := by
      dsimp only [κ1]; rw [pow_succ]; ring
    have hLmEq : Lm1 + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField) =
        Lm + ((ds.length + 1 : ℕ) : ℝ) * ((n : ℝ) * eP.hi.toField) := by
      dsimp only [Lm1]; push_cast; ring
    have hlamLeNext : (lam1 + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length ≤
        (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * (1 + su) ^ (ds.length + 1) := by
      have h1 : (ds.length : ℝ) * lamP ≤ ((ds.length : ℝ) * lamP) * (1 + su) :=
        le_mul_of_one_le_right (mul_nonneg hlen0 hlamP0) h1su
      have h2 : lam1 + (ds.length : ℝ) * lamP ≤ (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * (1 + su) := by
        have hdef : lam1 = (lam + lamP) * (1 + su) := rfl
        have hcast : (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * (1 + su) =
            (lam + lamP) * (1 + su) + ((ds.length : ℝ) * lamP) * (1 + su) := by push_cast; ring
        linarith only [h1, hdef, hcast]
      rw [pow_succ]
      have h3 := mul_le_mul_of_nonneg_right h2 hPowPs0
      have hassoc : (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * (1 + su) * (1 + su) ^ ds.length =
          (lam + ((ds.length + 1 : ℕ) : ℝ) * lamP) * ((1 + su) ^ ds.length * (1 + su)) := by ring
      linarith only [h3, hassoc]
    have hτLeNext : (τ1 + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤
        (τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd) * (1 + su) ^ (ds.length + 1) := by
      have h1 : (ds.length : ℝ) * τAdd ≤ ((ds.length : ℝ) * τAdd) * (1 + su) :=
        le_mul_of_one_le_right (mul_nonneg hlen0 hτAdd0) h1su
      have h2 : τ1 + (ds.length : ℝ) * τAdd ≤ (τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd) * (1 + su) := by
        have hdef : τ1 = (τ + τAdd) * (1 + su) := rfl
        have hcast : (τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd) * (1 + su) =
            (τ + τAdd) * (1 + su) + ((ds.length : ℝ) * τAdd) * (1 + su) := by push_cast; ring
        linarith only [h1, hdef, hcast]
      rw [pow_succ]
      have h3 := mul_le_mul_of_nonneg_right h2 hPowPs0
      have hassoc : (τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd) * (1 + su) * (1 + su) ^ ds.length =
          (τ + ((ds.length + 1 : ℕ) : ℝ) * τAdd) * ((1 + su) ^ ds.length * (1 + su)) := by ring
      linarith only [h3, hassoc]
    have hMaxNext :
        (((1 + κ1) * (1 + su) ^ ds.length) * V +
            (lam1 + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length) *
            (Lm1 + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
          (τ1 + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤ FloatFormat.fp32.maxFinite := by
      rw [hκEq, hLmEq]
      simp only [List.length_cons] at hMax
      have hLmPos : (0 : ℝ) ≤ Lm + ((ds.length + 1 : ℕ) : ℝ) * ((n : ℝ) * eP.hi.toField) :=
        add_nonneg hLm0 (mul_nonneg (Nat.cast_nonneg _) hnp0)
      have hm := mul_le_mul_of_nonneg_right
        (add_le_add (le_refl (((1 + κ) * (1 + su) ^ (ds.length + 1)) * V)) hlamLeNext) hLmPos
      linarith only [hm, hτLeNext, hMax]
    intro vE hvE
    obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ :=
      ih (.app2 .mmaAcc acc d) κ1 lam1 τ1 Lm1 hκ1_0 hlam1_0 hτ1_0 hLm1_0 hκP1 hAcc1
        (fun q hq => hds q (List.Mem.tail _ hq)) hMaxNext vE hvE
    refine ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, ?_, hS0, hoS, hSV, ?_⟩
    · simp only [List.length_cons]; rw [← hLmEq]; exact hWLm
    · simp only [List.length_cons]; rw [← hκEq]
      have hm := mul_le_mul_of_nonneg_right hlamLeNext hW0
      linarith only [herr, hm, hτLeNext]

/-- Decidable check for `acc_o` rescaleMul + `m` uniform `mmaAcc` steps (`checkAvgMmaStep`). -/
def checkAvgMmaStep (ty : FTy) (mBound N_max n m : ℕ)
    (ηRes ηMRes ηStep ηMPot G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep : Dy)
    (eP eV : DyEst) : Bool :=
  let errP := (eP.rel.mul eP.size).add eP.abs
  let errV := (eV.rel.mul eV.size).add eV.abs
  let hwSzP := eP.size.add errP
  let hwSzV := eV.size.add errV
  let minE := Dy.pow2 ty.fmt.emin
  let pad := (Dy.pow2 FloatFormat.fp32.emin).max ((minE.mul (hwSzP.add hwSzV)).add (minE.mul minE))
  let u := Dy.pow2 (-23)
  let step := ((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add u)
  let su := step.add u
  let gMma := dyPowUpFuel 16 (Dy.one.add su) m
  let gTot := (Dy.one.add (Dy.pow2 (-24))).mul gMma
  let lamP := eV.abs.mul (Dy.one.add eP.rel)
  let τAdd := (((Dy.ofInt n).mul (eP.abs.mul hwSzV)).add (step.mul pad)).add (Dy.pow2 (-148))
  let κMax := (G.mul (Dy.one.add κ0)).sub Dy.one
  let lamMax := G.mul (lam0.add ((Dy.ofInt N_max).mul lamStep))
  let τMax := G.mul (τ0.add ((Dy.ofInt N_max).mul τStep))
  let LmMax := Lm0.add ((Dy.ofInt N_max).mul LmStep)
  let δsMax := ηRes.add (ηMRes.mul (Dy.ofInt (2 * mBound)))
  let κP := (eP.rel.mul (Dy.one.add eV.rel)).add eV.rel
  let lamAdd := ((Dy.ofInt m).mul lamP).mul gMma
  let τAddTot := ((Dy.pow2 (-90)).add ((Dy.ofInt m).mul τAdd)).mul gMma
  let LmAdd := (Dy.ofInt m).mul ((Dy.ofInt n).mul eP.hi)
  let maxFin :=
    ((((Dy.one.add κMax).mul (Dy.ofInt 2)).mul gTot).mul V |>.add
      (((lamMax.mul (Dy.ofInt 2)).mul gTot).add lamAdd)).mul (LmMax.add LmAdd) |>.add
    (((τMax.mul (Dy.ofInt 2)).mul gTot).add τAddTot)
  (ty == .bf16 || ty == .f16) && m < 2 ^ 16 &&
  eP.valid && eV.valid && Dy.zero.le eP.lo && eV.size.le V && κP.le κ0 &&
  ηRes.nonneg && ηMRes.nonneg && ηStep.nonneg && ηMPot.nonneg &&
  κ0.nonneg && lam0.nonneg && V.nonneg && τ0.nonneg && Lm0.nonneg &&
  lamStep.nonneg && τStep.nonneg && LmStep.nonneg && Dy.one.le G &&
  δsMax.le Dy.one &&
  ((Dy.one.add ηRes).mul gTot).le (Dy.one.add ηStep) &&
  (ηMRes.mul gTot).le ηMPot &&
  lamAdd.le lamStep && τAddTot.le τStep && LmAdd.le LmStep &&
  (((((Dy.one.add κMax).mul V).add lamMax).mul LmMax).add τMax).le (Dy.pow2 30) &&
  maxFin.le (Dy.maxFinite .fp32)

/-- Prove `acc_o` `hStep` for `mkMmaChain (mul.ftz acc rescale) ds` from one `CheckTree` boolean! -/
theorem rule_avgMma_step_mulChain {sites : List Nat} {ftz : Bool} {ty : FTy} {mBound N_max n : ℕ}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ds : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep : Dy} {eP eV : DyEst}
    {κ lam τ Lm : ℝ}
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = false)
    (hchk : checkAvgMmaStep ty mBound N_max n ds.length
      ηRes ηMRes ηStep ηMPot G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep eP eV = true)
    (hκLo : κ0.toField ≤ κ) (hκHi : κ ≤ G.toField * (1 + κ0.toField) - 1)
    (hlamLo : 0 ≤ lam) (hlamHi : lam ≤ G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField))
    (hτLo : 0 ≤ τ) (hτHi : τ ≤ G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField))
    (hLmLo : 0 ≤ Lm) (hLmHi : Lm ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField)
    (hRes : RescaleHolds sites ftz mBound ηRes ηMRes unspecified envS envHw M0 mPrev mCur sTerm)
    (hAcc : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        acc.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 acc = some W ∧
        0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
        |oH - oE| ≤ κ * S_m + lam * W + τ)
    (hds : ∀ d ∈ ds, UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d ∧ isDotCallTerm d) :
    ∀ vE' : Val ℝ, shiftVal sites unspecified envS envHw M0
        (mkMmaChain (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) ds) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ oE' oH' W' S_m' : ℝ, ∃ vH' : Val ℝ,
        (mkMmaChain (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) ds).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (oE' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (oH' : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0
          (mkMmaChain (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) ds) = some W' ∧
        0 ≤ W' ∧ W' ≤ Lm + LmStep.toField ∧ 0 ≤ S_m' ∧ |oE'| ≤ S_m' ∧ S_m' ≤ V.toField * W' ∧
        |oH' - oE'| ≤
          ((1 + κ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * S_m' +
          (lam * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + lamStep.toField) * W' +
          (τ * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + τStep.toField) := by
  simp only [checkAvgMmaStep, Bool.and_eq_true, DyEst.valid, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hmLt⟩, ⟨⟨hPRel0, hPAbs0⟩, hPLoHi⟩⟩, ⟨⟨hVRel0, hVAbs0⟩, _⟩⟩,
    hPLo0⟩, hVLe⟩, hκPC⟩, hηRes0⟩, hηM0⟩, _⟩, _⟩, hκ0_0⟩, _⟩, hV0⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    hδCapC⟩, hηStepC⟩, hηMC⟩, hlamAddC⟩, hτAddC⟩, hLmAddC⟩, hAccSmC⟩, hMaxFinC⟩ := hchk
  have hPLo0' : (0 : ℝ) ≤ eP.lo.toField := by simpa [Dy.toField_zero] using Dy.le_sound (𝕜 := ℝ) hPLo0
  have hPHi0' : (0 : ℝ) ≤ eP.hi.toField := hPLo0'.trans (Dy.le_sound (𝕜 := ℝ) hPLoHi)
  have hPRel0' : (0 : ℝ) ≤ eP.rel.toField := Dy.nonneg_sound hPRel0
  have hPAbs0' : (0 : ℝ) ≤ eP.abs.toField := Dy.nonneg_sound hPAbs0
  have hVRel0' : (0 : ℝ) ≤ eV.rel.toField := Dy.nonneg_sound hVRel0
  have hVAbs0' : (0 : ℝ) ≤ eV.abs.toField := Dy.nonneg_sound hVAbs0
  have hV0' : (0 : ℝ) ≤ V.toField := Dy.nonneg_sound hV0
  have hVLe' : (eV.size.toField : ℝ) ≤ V.toField := Dy.le_sound (𝕜 := ℝ) hVLe
  have hκ0' : (0 : ℝ) ≤ κ0.toField := Dy.nonneg_sound hκ0_0
  have hκ0 : 0 ≤ κ := hκ0'.trans hκLo
  have hηRes0' : (0 : ℝ) ≤ ηRes.toField := Dy.nonneg_sound hηRes0
  have hηM0' : (0 : ℝ) ≤ ηMRes.toField := Dy.nonneg_sound hηM0
  obtain ⟨hDelta0, hDeltaLe⟩ := hRes.deltaMaxOpt_bounds
  set δs : ℝ := ηRes.toField + ηMRes.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)
  have hδs0 : 0 ≤ δs := add_nonneg hηRes0' (mul_nonneg hηM0' hDelta0)
  have hδsCapMax : (ηRes.toField : ℝ) + ηMRes.toField * ((2 * mBound : ℕ) : ℝ) ≤ 1 := by
    have hC := Dy.le_sound (𝕜 := ℝ) hδCapC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hC
    push_cast; linarith
  have hδsCap : δs ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hDeltaLe hηM0'
    dsimp only [δs]; linarith
  have hAccSmall : ((1 + κ) * V.toField + lam) * Lm + τ ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have hC := Dy.le_sound (𝕜 := ℝ) hAccSmC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_natCast] at hC
    have hm1 : (1 + κ) * V.toField + lam ≤ (1 + (G.toField * (1 + κ0.toField) - 1)) * V.toField +
        G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hκHi]) hV0') hlamHi
    have hR0' : (0 : ℝ) ≤ (1 + (G.toField * (1 + κ0.toField) - 1)) * V.toField +
        G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) :=
      add_nonneg (mul_nonneg (by linarith only [hκ0, hκHi]) hV0') (by linarith only [hlamLo, hlamHi])
    have hm2 := mul_le_mul hm1 hLmHi hLmLo hR0'
    linarith only [hm2, hτHi, hC]
  have hMulAll := rule_avgMma_rescaleMul hnmMul hκ0 hlamLo hV0' hτLo hLmLo hRes hδsCapMax hAcc hAccSmall
  set u24 : ℝ := (2 : ℝ) ^ (-24 : ℤ)
  have h1u24 : (1 : ℝ) ≤ 1 + u24 := by dsimp only [u24]; norm_num
  set errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
  set errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
  set hwSzP : ℝ := eP.size.toField + errP
  set hwSzV : ℝ := eV.size.toField + errV
  set pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
    ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
  set u23 : ℝ := (2 : ℝ) ^ (-23 : ℤ)
  set step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u23)
  set su : ℝ := step + u23
  set lamP : ℝ := eV.abs.toField * (1 + eP.rel.toField)
  set τAdd : ℝ := (n : ℝ) * (eP.abs.toField * hwSzV) + step * pad + (2 : ℝ) ^ (-148 : ℤ)
  set suDy : Dy := (((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).add (Dy.pow2 (-23))
  set gMmaDy : Dy := dyPowUpFuel 16 (Dy.one.add suDy) ds.length
  set gTotDy : Dy := (Dy.one.add (Dy.pow2 (-24))).mul gMmaDy
  have hsuDyEq : suDy.toField = su := by
    simp only [suDy, su, step, u23, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
      Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsu0 : 0 ≤ su := by dsimp only [su, step, u23]; positivity
  have hPowMma0 : (0 : ℝ) ≤ (1 + su) ^ ds.length := pow_nonneg (by linarith only [hsu0]) _
  have hPowMmaLe : (1 + su) ^ ds.length ≤ gMmaDy.toField := by
    have h := dyPowUpFuel_sound (𝕜 := ℝ) (base := Dy.one.add suDy)
      (by rw [Dy.toField_add, Dy.toField_one, hsuDyEq]; linarith only [hsu0]) 16 ds.length hmLt
    simpa only [Dy.toField_add, Dy.toField_one, hsuDyEq] using h
  have hgMma0 : (0 : ℝ) ≤ gMmaDy.toField := hPowMma0.trans hPowMmaLe
  have hPowTot0 : (0 : ℝ) ≤ (1 + u24) * (1 + su) ^ ds.length := mul_nonneg (by linarith only [h1u24]) hPowMma0
  have hPowTotLe : (1 + u24) * (1 + su) ^ ds.length ≤ gTotDy.toField := by
    rw [show gTotDy.toField = (1 + u24) * gMmaDy.toField by
      simp only [gTotDy, u24, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_pow2]]
    exact mul_le_mul_of_nonneg_left hPowMmaLe (by linarith only [h1u24])
  have hgTot0 : (0 : ℝ) ≤ gTotDy.toField := hPowTot0.trans hPowTotLe
  have hFactorLe : (1 + δs) * ((1 + u24) * (1 + su) ^ ds.length) ≤
      1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) := by
    have hS := Dy.le_sound (𝕜 := ℝ) hηStepC
    have hM := Dy.le_sound (𝕜 := ℝ) hηMC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one] at hS hM
    have h1 := mul_le_mul_of_nonneg_left hPowTotLe (by linarith only [hδs0] : 0 ≤ 1 + δs)
    have h2 : (1 + δs) * gTotDy.toField = (1 + ηRes.toField) * gTotDy.toField +
        (ηMRes.toField * gTotDy.toField) * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) := by
      dsimp only [δs]; ring
    have h3 := mul_le_mul_of_nonneg_right hM hDelta0
    linarith only [h1, h2, h3, hS]
  set κ1 : ℝ := (1 + κ) * (1 + δs) * (1 + u24) - 1
  set lam1 : ℝ := lam * (1 + δs) * (1 + u24)
  set τ1 : ℝ := τ * (1 + δs) * (1 + u24) + (2 : ℝ) ^ (-90 : ℤ)
  have hProdGe1 : (1 : ℝ) ≤ (1 + δs) * (1 + u24) := one_le_mul_of_one_le_of_one_le (by linarith only [hδs0]) h1u24
  have hκ1_ge : κ ≤ κ1 := by
    have hm := le_mul_of_one_le_right (by linarith only [hκ0] : (0 : ℝ) ≤ 1 + κ) hProdGe1
    dsimp only [κ1]; linarith only [hm]
  have hκ1_0 : 0 ≤ κ1 := hκ0.trans hκ1_ge
  have hlam1_0 : 0 ≤ lam1 := mul_nonneg (mul_nonneg hlamLo (by linarith only [hδs0])) (by linarith only [h1u24])
  have hτ1_0 : 0 ≤ τ1 := add_nonneg (mul_nonneg (mul_nonneg hτLo (by linarith only [hδs0])) (by linarith only [h1u24])) (by positivity)
  have hκP1 : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ1 := by
    have h := Dy.le_sound (𝕜 := ℝ) hκPC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one] at h
    exact (h.trans hκLo).trans hκ1_ge
  have hMul : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = some W ∧
        0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
        |oH - oE| ≤ κ1 * S_m + lam1 * W + τ1 := by
    intro vE hvE
    obtain ⟨_, oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ := hMulAll vE hvE
    refine ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, ?_⟩
    simpa only [κ1, lam1, τ1, δs, u24, add_assoc] using herr
  have hlamAddEq : ((ds.length : ℝ) * lamP) * gMmaDy.toField =
      (((Dy.ofInt ds.length).mul (eV.abs.mul (Dy.one.add eP.rel))).mul gMmaDy).toField := by
    simp only [lamP, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
  have hτAddDyEq : ((2 : ℝ) ^ (-90 : ℤ) + (ds.length : ℝ) * τAdd) * gMmaDy.toField =
      (((Dy.pow2 (-90)).add ((Dy.ofInt ds.length).mul
        ((((Dy.ofInt n).mul (eP.abs.mul (eV.size.add ((eV.rel.mul eV.size).add eV.abs)))).add
          ((((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).mul
            ((Dy.pow2 FloatFormat.fp32.emin).max
              (((Dy.pow2 ty.fmt.emin).mul ((eP.size.add ((eP.rel.mul eP.size).add eP.abs)).add
                (eV.size.add ((eV.rel.mul eV.size).add eV.abs)))).add
                ((Dy.pow2 ty.fmt.emin).mul (Dy.pow2 ty.fmt.emin)))))).add (Dy.pow2 (-148))))).mul gMmaDy).toField := by
    simp only [τAdd, step, pad, hwSzP, hwSzV, errP, errV, u23, Dy.toField_add, Dy.toField_mul, Dy.toField_max,
      Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hκProd : (1 + κ1) * (1 + su) ^ ds.length = (1 + κ) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) := by
    dsimp only [κ1]; ring
  have hlamProd : (lam1 + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length =
      lam * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) + ((ds.length : ℝ) * lamP) * (1 + su) ^ ds.length := by
    dsimp only [lam1]; ring
  have hτProd : (τ1 + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length =
      τ * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) + ((2 : ℝ) ^ (-90 : ℤ) + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length := by
    dsimp only [τ1]; ring
  have hlamP0 : 0 ≤ lamP := mul_nonneg hVAbs0' (by linarith only [hPRel0'])
  have hSzP0 : (0 : ℝ) ≤ eP.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hSzV0 : (0 : ℝ) ≤ eV.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hτAdd0 : 0 ≤ τAdd := by
    have hp0 : 0 ≤ pad := le_max_of_le_left (by positivity)
    dsimp only [τAdd, hwSzV, errV, step, u23]; positivity
  have hMaxChain :
      (((1 + κ1) * (1 + su) ^ ds.length) * V.toField +
          (lam1 + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length) *
          (Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (τ1 + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤ FloatFormat.fp32.maxFinite := by
    have hC := Dy.le_sound (𝕜 := ℝ) hMaxFinC
    rw [Dy.maxFinite_toField] at hC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
      Int.cast_natCast, Int.cast_ofNat] at hC
    rw [hκProd, hlamProd, hτProd]
    have hFac0 : (0 : ℝ) ≤ (1 + δs) * ((1 + u24) * (1 + su) ^ ds.length) := mul_nonneg (by linarith only [hδs0]) hPowTot0
    have hFac2 : (1 + δs) * ((1 + u24) * (1 + su) ^ ds.length) ≤ 2 * gTotDy.toField :=
      mul_le_mul (by linarith only [hδsCap] : 1 + δs ≤ 2) hPowTotLe hPowTot0 (by norm_num)
    have h1 : (1 + κ) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) * V.toField ≤
        (1 + (G.toField * (1 + κ0.toField) - 1)) * 2 * gTotDy.toField * V.toField := by
      have ha := mul_le_mul (by linarith only [hκHi] : 1 + κ ≤ 1 + (G.toField * (1 + κ0.toField) - 1)) hFac2 hFac0 (by linarith only [hκ0, hκHi])
      have hb := mul_le_mul_of_nonneg_right ha hV0'
      have heq : ((1 : ℝ) + (G.toField * (1 + κ0.toField) - 1)) * (2 * gTotDy.toField) * V.toField =
          ((1 : ℝ) + (G.toField * (1 + κ0.toField) - 1)) * 2 * gTotDy.toField * V.toField := by ring
      linarith only [hb, heq]
    have h2 : lam * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) ≤
        (G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField)) * 2 * gTotDy.toField := by
      have hm := mul_le_mul hlamHi hFac2 hFac0 (by linarith only [hlamLo, hlamHi])
      have heq : (G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField)) * (2 * gTotDy.toField) =
          (G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField)) * 2 * gTotDy.toField := by ring
      linarith only [hm, heq]
    have h3 : ((ds.length : ℝ) * lamP) * (1 + su) ^ ds.length ≤ ((ds.length : ℝ) * lamP) * gMmaDy.toField :=
      mul_le_mul_of_nonneg_left hPowMmaLe (mul_nonneg (Nat.cast_nonneg _) hlamP0)
    have h4 : τ * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) ≤
        (G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField)) * 2 * gTotDy.toField := by
      have hm := mul_le_mul hτHi hFac2 hFac0 (by linarith only [hτLo, hτHi])
      have heq : (G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField)) * (2 * gTotDy.toField) =
          (G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField)) * 2 * gTotDy.toField := by ring
      linarith only [hm, heq]
    have h5 : ((2 : ℝ) ^ (-90 : ℤ) + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤
        ((2 : ℝ) ^ (-90 : ℤ) + (ds.length : ℝ) * τAdd) * gMmaDy.toField :=
      mul_le_mul_of_nonneg_left hPowMmaLe (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hτAdd0))
    have hLmPos : (0 : ℝ) ≤ Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField) :=
      add_nonneg hLmLo (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hPHi0'))
    have hR0 : (0 : ℝ) ≤ (1 + (G.toField * (1 + κ0.toField) - 1)) * 2 * gTotDy.toField * V.toField +
        ((G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField)) * 2 * gTotDy.toField +
          ((ds.length : ℝ) * lamP) * gMmaDy.toField) :=
      add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hκ0, hκHi]) (by norm_num)) hgTot0) hV0')
        (add_nonneg
          (mul_nonneg (mul_nonneg (by linarith only [hlamLo, hlamHi]) (by norm_num)) hgTot0)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlamP0) hgMma0))
    have hLhs := mul_le_mul (add_le_add h1 (add_le_add h2 h3))
      (by linarith only [hLmHi] : Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField) ≤
        (Lm0.toField + (N_max : ℝ) * LmStep.toField) + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField))
      hLmPos hR0
    rw [hlamAddEq] at hLhs; rw [hτAddDyEq] at h5
    have htot : ((1 + κ) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) * V.toField +
        (lam * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) + ((ds.length : ℝ) * lamP) * (1 + su) ^ ds.length)) *
        (Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (τ * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) + ((2 : ℝ) ^ (-90 : ℤ) + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length) ≤
        (((1 + (G.toField * (1 + κ0.toField) - 1)) * 2 * gTotDy.toField) * V.toField +
          ((G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField)) * 2 * gTotDy.toField +
            (((Dy.ofInt ds.length).mul (eV.abs.mul (Dy.one.add eP.rel))).mul gMmaDy).toField)) *
          ((Lm0.toField + (N_max : ℝ) * LmStep.toField) + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        ((G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField)) * 2 * gTotDy.toField +
          (((Dy.pow2 (-90)).add ((Dy.ofInt ds.length).mul
            ((((Dy.ofInt n).mul (eP.abs.mul (eV.size.add ((eV.rel.mul eV.size).add eV.abs)))).add
              ((((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).mul
                ((Dy.pow2 FloatFormat.fp32.emin).max
                  (((Dy.pow2 ty.fmt.emin).mul ((eP.size.add ((eP.rel.mul eP.size).add eP.abs)).add
                    (eV.size.add ((eV.rel.mul eV.size).add eV.abs)))).add
                    ((Dy.pow2 ty.fmt.emin).mul (Dy.pow2 ty.fmt.emin)))))).add (Dy.pow2 (-148))))).mul gMmaDy).toField) := by
      linarith only [hLhs, h4, h5]
    exact htot.trans (by simpa only [gTotDy, gMmaDy, suDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one,
      Dy.toField_ofInt, Dy.toField_pow2, Int.cast_natCast, Int.cast_ofNat] using hC)
  intro vE' hvE'
  obtain ⟨vBase, hvBase⟩ := shiftVal_mkMmaChain_base_some ds (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) vE' hvE'
  have hNoDrop := (hMulAll vBase hvBase).1
  obtain ⟨oE', oH', W', S_m', vH', hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ :=
    rule_avgMma_mmaChain htc hV0' hPLo0' hPHi0' hPRel0' hPAbs0' hVRel0' hVAbs0' hVLe'
      ds (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) κ1 lam1 τ1 Lm
      hκ1_0 hlam1_0 hτ1_0 hLmLo hκP1 hMul hds hMaxChain vE' hvE'
  refine ⟨hNoDrop, oE', oH', W', S_m', vH', hHw, hE, hH, hW, hW0, ?_, hS0, hoS, hSV, ?_⟩
  · have hLmC := Dy.le_sound (𝕜 := ℝ) hLmAddC
    simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] at hLmC
    linarith only [hWLm, hLmC]
  · have hlamC := Dy.le_sound (𝕜 := ℝ) hlamAddC
    have hτC := Dy.le_sound (𝕜 := ℝ) hτAddC
    rw [hκProd, hlamProd, hτProd] at herr
    have hm1 := mul_le_mul_of_nonneg_left hFactorLe (by linarith only [hκ0] : 0 ≤ 1 + κ)
    have hm2 := mul_le_mul_of_nonneg_right (by linarith only [hm1] : (1 + κ) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) - 1 ≤
        (1 + κ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) hS0
    have hm3 := mul_le_mul_of_nonneg_left hFactorLe hlamLo
    have hm4 : ((ds.length : ℝ) * lamP) * (1 + su) ^ ds.length ≤ lamStep.toField :=
      (mul_le_mul_of_nonneg_left hPowMmaLe (mul_nonneg (Nat.cast_nonneg _) hlamP0)).trans (by rw [hlamAddEq]; exact hlamC)
    have hm5 := mul_le_mul_of_nonneg_right (add_le_add hm3 hm4) hW0
    have hm6 := mul_le_mul_of_nonneg_left hFactorLe hτLo
    have hm7 : ((2 : ℝ) ^ (-90 : ℤ) + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤ τStep.toField :=
      (mul_le_mul_of_nonneg_left hPowMmaLe (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hτAdd0))).trans (by rw [hτAddDyEq]; exact hτC)
    linarith only [herr, hm2, hm5, hm6, hm7]

/-- Decidable check comparing `rule_shift_avgMmaFold` final bounds against `(κOut, lamOut, V, τOut, LmOut)`. -/
def checkAvgMmaFoldOut (N_max : ℕ) (G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep κOut lamOut τOut LmOut : Dy) : Bool :=
  let κF := (G.mul (Dy.one.add κ0)).sub Dy.one
  let lamF := G.mul (lam0.add ((Dy.ofInt N_max).mul lamStep))
  let τF := G.mul (τ0.add ((Dy.ofInt N_max).mul τStep))
  let LmF := Lm0.add ((Dy.ofInt N_max).mul LmStep)
  κOut.nonneg && lamOut.nonneg && V.nonneg && τOut.nonneg && LmOut.nonneg &&
  κF.le κOut && lamF.le lamOut && τF.le τOut && LmF.le LmOut

/-- Zero-tactic `rule_shift_avgMmaFoldCall` wrapper using `checkAvgMmaFoldOut`. -/
theorem rule_shift_avgMmaFoldCall_dy {S : KernelNumericsSummary} {N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ}
    {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm}
    {G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep κOut lamOut τOut LmOut : Dy}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hkLe : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hchk : checkAvgMmaFoldOut N_max G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep κOut lamOut τOut LmOut = true)
    (hFold : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
          0 ≤ W ∧ W ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField ∧
          0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤
            (G.toField * (1 + κ0.toField) - 1) * S_m +
            G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) * W +
            G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField)) :
    AvgHolds S.shiftSites κOut lamOut V τOut LmOut unspecified envS envHw envW0 M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
  simp only [checkAvgMmaFoldOut, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hκN, hlamN⟩, hVN⟩, hτN⟩, hLmN⟩, hκC⟩, hlamC⟩, hτC⟩, hLmC⟩ := hchk
  refine rule_shift_avgMmaFoldCall hsh hagS hagH htNoR htNe hkNoR hkNe hkLe
    ⟨hκN, hlamN, hVN, hτN, hLmN⟩ ?_ ?_ ?_ ?_ hFold
  · simpa only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hκC
  · simpa only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hlamC
  · simpa only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hτC
  · simpa only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hLmC

/-- Post-rescale weighted-MMA `acc_o` fold induction (Hopper pipelined `acc_o` folds where `f.init = .unknown`
and iteration `k = 0` selects `mmaAcc 0 d0` via a `selp` guard). Proves `AvgHolds`-style bounds for all
`1 ≤ k ≤ N_max` with `lam0 = 0, τ0 = 0, Lm0 = 0`. -/
theorem rule_shift_avgMmaFold_postRescale {S : KernelNumericsSummary} {ftz : Bool} {mBound N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hwRuns : S.DefsRunWeight unspecified envS0 envHw0 envW0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    {mHw : ℤ → ℕ → Option (Val ℝ)}
    {ηStep ηM G κ0 V lamStep τStep LmStep : Dy}
    (hPot : checkPotGain mBound N_max ηStep ηM G = true)
    (hκ0 : (0 : ℝ) ≤ κ0.toField) (hV0 : (0 : ℝ) ≤ V.toField)
    (hlamStep : (0 : ℝ) ≤ lamStep.toField) (hτStep : (0 : ℝ) ≤ τStep.toField) (hLmStep : (0 : ℝ) ≤ LmStep.toField)
    (hmOk : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vM, mHw t k = some vM → ∃ xM, FP.ofVal .fp32 vM = some xM ∧ MaxValOk ftz mBound xM)
    (hmMono : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vP vC xP xC, mHw t k = some vP → mHw t (k + 1) = some vC →
        FP.ofVal .fp32 vP = some xP → FP.ofVal .fp32 vC = some xC → xP ≤ xC)
    (hStep : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ (κ lam τ Lm : ℝ),
        κ0.toField ≤ κ → κ ≤ G.toField * (1 + κ0.toField) - 1 →
        0 ≤ lam → lam ≤ G.toField * ((N_max : ℝ) * lamStep.toField) →
        0 ≤ τ → τ ≤ G.toField * ((N_max : ℝ) * τStep.toField) →
        0 ≤ Lm → Lm ≤ (N_max : ℝ) * LmStep.toField →
        (k ≠ 0 → ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
          ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
            envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
            FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
            envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
            0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
            |oH - oE| ≤ κ * S_m + lam * W + τ) →
        ∀ vE' : Val ℝ,
          shiftVal S.shiftSites unspecified (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) M0 f.update = some vE' →
          (mHw t (k + 1) = none → ∀ vP, mHw t k = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
          ∃ oE' oH' W' S_m' : ℝ, ∃ vH' : Val ℝ,
            f.update.hwVal unspecified (envAt envHw0 f.depth t k) M0 = some vH' ∧
            FP.ofVal .fp32 vE' = some (oE' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (oH' : ExtReal ℝ) ∧
            weightSumVal S.shiftSites unspecified (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) envW0 M0 f.update = some W' ∧
            0 ≤ W' ∧ W' ≤ Lm + LmStep.toField ∧ 0 ≤ S_m' ∧ |oE'| ≤ S_m' ∧ S_m' ≤ V.toField * W' ∧
            |oH' - oE'| ≤
              ((1 + κ) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) - 1) * S_m' +
              (lam * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + lamStep.toField) * W' +
              (τ * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + τStep.toField))
    (hfDepth : f.depth = 0 := by rfl) :
    ∀ (t : ℤ) (k : ℕ), 1 ≤ k → k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
          0 ≤ W ∧ W ≤ (N_max : ℝ) * LmStep.toField ∧
          0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤
            (G.toField * (1 + κ0.toField) - 1) * S_m +
            G.toField * ((N_max : ℝ) * lamStep.toField) * W +
            G.toField * ((N_max : ℝ) * τStep.toField) := by
  have hPot' := hPot
  simp only [checkPotGain, Bool.and_eq_true, decide_eq_true_eq] at hPot'
  have hS0' : (0 : ℝ) ≤ ηStep.toField := Dy.nonneg_sound hPot'.1.1.1.2
  have hM0' : (0 : ℝ) ≤ ηM.toField := Dy.nonneg_sound hPot'.1.1.2
  have hInd : ∀ (t : ℤ) (k : ℕ), 1 ≤ k → k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
          0 ≤ W ∧ W ≤ (k : ℝ) * LmStep.toField ∧
          0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤
            (potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (1 + κ0.toField) - 1) * S_m +
            potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * ((k : ℝ) * lamStep.toField) * W +
            potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * ((k : ℝ) * τStep.toField) := by
    intro t k
    induction k with
    | zero => intro h1; omega
    | succ k ih =>
      intro _ hk hlt vE hvE
      have hkLt : k < N_max := by omega
      have hltPrev : ∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_trans hj (Nat.lt_succ_self k))
      have hleK : ∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_succ_of_le hj)
      set ΦP : ℝ := potValOpt mBound ηStep.toField ηM.toField k (mHw t k)
      set ΦC : ℝ := potValOpt mBound ηStep.toField ηM.toField (k + 1) (mHw t (k + 1))
      have hΦP1 : 1 ≤ ΦP := potValOpt_ge_one hS0' hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      have hΦC1 : 1 ≤ ΦC := potValOpt_ge_one hS0' hM0' (k + 1) (hmOk t (k + 1) hk hlt)
      have hΦPG : ΦP ≤ G.toField := potValOpt_le_G hPot (Nat.le_of_lt hkLt) (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      set κk : ℝ := ΦP * (1 + κ0.toField) - 1
      set lamk : ℝ := ΦP * ((k : ℝ) * lamStep.toField)
      set τk : ℝ := ΦP * ((k : ℝ) * τStep.toField)
      set Lmk : ℝ := (k : ℝ) * LmStep.toField
      have hkN : (k : ℝ) ≤ N_max := Nat.cast_le.mpr (Nat.le_of_lt hkLt)
      have hκkLo : κ0.toField ≤ κk := by
        dsimp only [κk]; have := mul_le_mul_of_nonneg_right hΦP1 (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith
      have hκkCap : κk ≤ G.toField * (1 + κ0.toField) - 1 := by
        dsimp only [κk]; have := mul_le_mul_of_nonneg_right hΦPG (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith
      have hlamk0 : 0 ≤ lamk := mul_nonneg (by linarith) (by positivity)
      have hlamkCap : lamk ≤ G.toField * ((N_max : ℝ) * lamStep.toField) :=
        mul_le_mul hΦPG (mul_le_mul_of_nonneg_right hkN hlamStep) (by positivity) (by linarith)
      have hτk0 : 0 ≤ τk := mul_nonneg (by linarith) (by positivity)
      have hτkCap : τk ≤ G.toField * ((N_max : ℝ) * τStep.toField) :=
        mul_le_mul hΦPG (mul_le_mul_of_nonneg_right hkN hτStep) (by positivity) (by linarith)
      have hLmk0 : 0 ≤ Lmk := by positivity
      have hLmkCap : Lmk ≤ (N_max : ℝ) * LmStep.toField := mul_le_mul_of_nonneg_right hkN hLmStep
      have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n :=
        hleK k le_rfl
      have hPrevHyp : k ≠ 0 → ∀ vE' : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE' →
          ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
            envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
            FP.ofVal .fp32 vE' = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
            envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
            0 ≤ W ∧ W ≤ Lmk ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
            |oH - oE| ≤ κk * S_m + lamk * W + τk :=
        fun hkne => ih (Nat.pos_of_ne_zero hkne) (Nat.le_of_lt hkLt) hltPrev
      have hShUpd := (hshRuns.2.2.2 f hf hth t).2 k (Nat.cast_nonneg k) hltK
      have hHwUpd := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hltK).2
      have hWUpd := (hwRuns.2.2 f hf hth t).2 k (Nat.cast_nonneg k) hltK
      simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hShUpd hHwUpd hWUpd
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hShUpd] at hvE
      obtain ⟨hNoDrop, oE', oH', W', S_m', vH', hHw', hofE', hofH', hW', hW'0, hW'Lm, hS'0, hoE'S, hS'VW, hErr'⟩ :=
        hStep t k hkLt hleK κk lamk τk Lmk hκkLo hκkCap hlamk0 hlamkCap hτk0 hτkCap hLmk0 hLmkCap hPrevHyp vE hvE
      have hStepPhi : ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤ ΦC :=
        potValOpt_step hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev) (hmOk t (k + 1) hk hlt)
          (hmMono t k hkLt hleK) hNoDrop
      refine ⟨oE', oH', W', S_m', vH',
        by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hHwUpd]; exact hHw',
        hofE', hofH',
        by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hWUpd]; exact hW',
        hW'0, by simp only [Nat.cast_succ, add_mul, one_mul]; dsimp only [Lmk] at hW'Lm; linarith,
        hS'0, hoE'S, hS'VW, ?_⟩
      have hKStep : (1 + κk) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) - 1 ≤
          ΦC * (1 + κ0.toField) - 1 := by
        have h1 : 1 + κk = ΦP * (1 + κ0.toField) := by dsimp only [κk]; ring
        rw [h1, show ΦP * (1 + κ0.toField) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) =
          (ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * (1 + κ0.toField) by ring]
        have := mul_le_mul_of_nonneg_right hStepPhi (by linarith : (0 : ℝ) ≤ 1 + κ0.toField)
        linarith
      have hLamStep : lamk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + lamStep.toField ≤
          ΦC * (((k + 1 : ℕ) : ℝ) * lamStep.toField) := by
        rw [show lamk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) =
          (ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * ((k : ℝ) * lamStep.toField) by
          dsimp only [lamk]; ring]
        have h2 := mul_le_mul_of_nonneg_right hStepPhi (by positivity : (0 : ℝ) ≤ (k : ℝ) * lamStep.toField)
        have h3 : lamStep.toField ≤ ΦC * lamStep.toField := by
          have := mul_le_mul_of_nonneg_right hΦC1 hlamStep; linarith
        simp only [Nat.cast_succ]; linarith
      have hTauStep : τk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + τStep.toField ≤
          ΦC * (((k + 1 : ℕ) : ℝ) * τStep.toField) := by
        rw [show τk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) =
          (ΦP * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * ((k : ℝ) * τStep.toField) by
          dsimp only [τk]; ring]
        have h2 := mul_le_mul_of_nonneg_right hStepPhi (by positivity : (0 : ℝ) ≤ (k : ℝ) * τStep.toField)
        have h3 : τStep.toField ≤ ΦC * τStep.toField := by
          have := mul_le_mul_of_nonneg_right hΦC1 hτStep; linarith
        simp only [Nat.cast_succ]; linarith
      have hm1 := mul_le_mul_of_nonneg_right hKStep hS'0
      have hm2 := mul_le_mul_of_nonneg_right hLamStep hW'0
      linarith
  intro t k hk1 hk hlt vE hvE
  have hΦG := potValOpt_le_G hPot hk (hmOk t k hk hlt)
  have hkN : (k : ℝ) ≤ N_max := Nat.cast_le.mpr hk
  obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoES, hSVW, hErr⟩ := hInd t k hk1 hk hlt vE hvE
  have h1 : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (1 + κ0.toField) - 1 ≤ G.toField * (1 + κ0.toField) - 1 := by
    have := mul_le_mul_of_nonneg_right hΦG (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith
  have h2 : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * ((k : ℝ) * lamStep.toField) ≤
      G.toField * ((N_max : ℝ) * lamStep.toField) :=
    mul_le_mul hΦG (mul_le_mul_of_nonneg_right hkN hlamStep) (by positivity) (by
      have := potValOpt_ge_one hS0' hM0' k (hmOk t k hk hlt); linarith)
  have h3 : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * ((k : ℝ) * τStep.toField) ≤
      G.toField * ((N_max : ℝ) * τStep.toField) :=
    mul_le_mul hΦG (mul_le_mul_of_nonneg_right hkN hτStep) (by positivity) (by
      have := potValOpt_ge_one hS0' hM0' k (hmOk t k hk hlt); linarith)
  have hLmN : (k : ℝ) * LmStep.toField ≤ (N_max : ℝ) * LmStep.toField := mul_le_mul_of_nonneg_right hkN hLmStep
  refine ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm.trans hLmN, hS0, hoES, hSVW, ?_⟩
  have hm1 := mul_le_mul_of_nonneg_right h1 hS0
  have hm2 := mul_le_mul_of_nonneg_right h2 hW0
  linarith

/-- Loop-iteration-zero guard helper: when `env (.iter d) = some (.int k)` and
`setp.ne.b32 (selp (setp.eq.b64 (.var (.iter d)) 0) 0 1) 0` evaluates to `1`, then `k ≠ 0`. -/
theorem iterZeroSelpCond_ne_zero {env : Var → Option (Val ℝ)} {M0 : Mem ℝ} {d k : ℕ}
    (hk : env (.iter d) = some (.int k))
    (h1 : (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩)
      (.app3 .selp (.app2 (.setp .eq ⟨.b, .w64⟩) (.var (.iter d)) (.const 0)) (.const 0) (.const 1))
      (.const 0)).evalVal env M0 = some (.int 1)) :
    k ≠ 0 := by
  intro hk0; subst hk0
  simp only [SymTerm.evalVal, hk, Option.bind_eq_bind, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, reduceCtorEq,
    Cmp.eval, Nat.cast_zero, decide_true, ne_eq, not_true_eq_false, decide_false,
    Option.map_some, Option.some.injEq, Val.int.injEq] at h1
  omega

/-- Decidable check for Hopper post-rescale `acc_o` step `mul(sTerm, mmaAcc^m(selp(cond, mmaAcc(acc, d0), mmaAcc(0, d0)), ds))`. -/
def checkAvgMmaPostRescaleStep (ty : FTy) (mBound N_max n m : ℕ)
    (ηRes ηMRes ηStep ηMPot G κ0 V lamStep τStep LmStep : Dy)
    (eP eV : DyEst) : Bool :=
  let errP := (eP.rel.mul eP.size).add eP.abs
  let errV := (eV.rel.mul eV.size).add eV.abs
  let hwSzP := eP.size.add errP
  let hwSzV := eV.size.add errV
  let minE := Dy.pow2 ty.fmt.emin
  let pad := (Dy.pow2 FloatFormat.fp32.emin).max ((minE.mul (hwSzP.add hwSzV)).add (minE.mul minE))
  let u := Dy.pow2 (-23)
  let step := ((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add u)
  let su := step.add u
  let gMma := dyPowUpFuel 16 (Dy.one.add su) m
  let gTot := (Dy.one.add (Dy.pow2 (-24))).mul gMma
  let lamP := eV.abs.mul (Dy.one.add eP.rel)
  let τAdd := (((Dy.ofInt n).mul (eP.abs.mul hwSzV)).add (step.mul pad)).add (Dy.pow2 (-148))
  let κMax := (G.mul (Dy.one.add κ0)).sub Dy.one
  let lamMax := G.mul ((Dy.ofInt N_max).mul lamStep)
  let τMax := G.mul ((Dy.ofInt N_max).mul τStep)
  let LmMax := (Dy.ofInt N_max).mul LmStep
  let δsMax := ηRes.add (ηMRes.mul (Dy.ofInt (2 * mBound)))
  let resMulMax := (Dy.one.add (Dy.pow2 (-24))).mul (Dy.one.add δsMax)
  let κP := (eP.rel.mul (Dy.one.add eV.rel)).add eV.rel
  let lamAdd := (((Dy.ofInt m).mul lamP).mul gMma).mul resMulMax
  let τAddTot := ((((Dy.ofInt m).mul τAdd).mul gMma).mul resMulMax).add (Dy.pow2 (-90))
  let LmAdd := (Dy.ofInt m).mul ((Dy.ofInt n).mul eP.hi)
  let preMulMax :=
    ((((Dy.one.add κMax).mul gMma).mul V).add
      ((lamMax.add ((Dy.ofInt m).mul lamP)).mul gMma)).mul (LmMax.add LmAdd) |>.add
    ((τMax.add ((Dy.ofInt m).mul τAdd)).mul gMma)
  (ty == .bf16 || ty == .f16) && 1 ≤ m && m < 2 ^ 16 &&
  eP.valid && eV.valid && Dy.zero.le eP.lo && eV.size.le V && κP.le κ0 &&
  ηRes.nonneg && ηMRes.nonneg && ηStep.nonneg && ηMPot.nonneg &&
  κ0.nonneg && V.nonneg && lamStep.nonneg && τStep.nonneg && LmStep.nonneg && Dy.one.le G &&
  δsMax.le Dy.one &&
  ((Dy.one.add ηRes).mul gTot).le (Dy.one.add ηStep) &&
  (ηMRes.mul gTot).le ηMPot &&
  lamAdd.le lamStep && τAddTot.le τStep && LmAdd.le LmStep &&
  preMulMax.le (Dy.pow2 30)

/-- Shared real-parameterized helper for `mkMmaChain (selp cond (mmaAcc acc d0) (mmaAcc 0 d0)) ds`. -/
private theorem rule_avgMma_selpInitChain {sites : List Nat} {ty : FTy} {n : ℕ}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    {cond acc d0 : SymTerm} {ds : List SymTerm}
    {eP eV : DyEst} {κ lam V τ Lm : ℝ}
    (hCondNoR : cond.noRounding = true) (hCondNe : noExactCallVars cond = true)
    (hV0 : 0 ≤ V) (heP0 : (0 : ℝ) ≤ eP.lo.toField) (hePHi0 : (0 : ℝ) ≤ eP.hi.toField)
    (hePRel0 : (0 : ℝ) ≤ eP.rel.toField) (hePAbs0 : (0 : ℝ) ≤ eP.abs.toField)
    (heVRel0 : (0 : ℝ) ≤ eV.rel.toField) (heVAbs0 : (0 : ℝ) ≤ eV.abs.toField)
    (heVLe : eV.size.toField ≤ V)
    (hκ0 : 0 ≤ κ) (hlam0 : 0 ≤ lam) (hτ0 : 0 ≤ τ) (hLm0 : 0 ≤ Lm)
    (hκP : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ)
    (hCondAcc : cond.evalVal envHw M0 = some (.int 1) →
      ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          acc.hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          weightSumVal sites unspecified envS envHw envW M0 acc = some W ∧
          0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
          |oH - oE| ≤ κ * S_m + lam * W + τ)
    (hd0 : UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d0 ∧ isDotCallTerm d0)
    (hds : ∀ d ∈ ds, UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d ∧ isDotCallTerm d)
    (hMaxFin :
      let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
      let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
      let hwSzP : ℝ := eP.size.toField + errP
      let hwSzV : ℝ := eV.size.toField + errV
      let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
        ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
      let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
      let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
      let su : ℝ := step + u
      let lamP : ℝ := eV.abs.toField * (1 + eP.rel.toField)
      let τAdd : ℝ := (n : ℝ) * (eP.abs.toField * hwSzV) + step * pad + (2 : ℝ) ^ (-148 : ℤ)
      let m : ℕ := ds.length + 1
      (((1 + κ) * (1 + su) ^ m) * V + (lam + (m : ℝ) * lamP) * (1 + su) ^ m) *
        (Lm + (m : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (τ + (m : ℝ) * τAdd) * (1 + su) ^ m ≤ FloatFormat.fp32.maxFinite) :
    let errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
    let errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
    let hwSzP : ℝ := eP.size.toField + errP
    let hwSzV : ℝ := eV.size.toField + errV
    let pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
      ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
    let u : ℝ := (2 : ℝ) ^ (-23 : ℤ)
    let step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u)
    let su : ℝ := step + u
    let lamP : ℝ := eV.abs.toField * (1 + eP.rel.toField)
    let τAdd : ℝ := (n : ℝ) * (eP.abs.toField * hwSzV) + step * pad + (2 : ℝ) ^ (-148 : ℤ)
    let m : ℕ := ds.length + 1
    let selpBase : SymTerm := .app3 .selp cond (.app2 .mmaAcc acc d0) (.app2 .mmaAcc (.const 0) d0)
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (mkMmaChain selpBase ds) = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        (mkMmaChain selpBase ds).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 (mkMmaChain selpBase ds) = some W ∧
        0 ≤ W ∧ W ≤ Lm + (m : ℝ) * ((n : ℝ) * eP.hi.toField) ∧
        0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤
          ((1 + κ) * (1 + su) ^ m - 1) * S_m +
          ((lam + (m : ℝ) * lamP) * (1 + su) ^ m) * W +
          (τ + (m : ℝ) * τAdd) * (1 + su) ^ m := by
  intro errP errV hwSzP hwSzV pad u step su lamP τAdd m selpBase
  have hSzP0 : (0 : ℝ) ≤ eP.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hSzV0 : (0 : ℝ) ≤ eV.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hhwV0 : 0 ≤ hwSzV := by dsimp only [hwSzV, errV]; positivity
  have hpad0 : 0 ≤ pad := le_max_of_le_left (by positivity)
  have hstep0 : 0 ≤ step := by dsimp only [step, u]; positivity
  have hsu0 : 0 ≤ su := by dsimp only [su, u]; linarith only [hstep0, show (0 : ℝ) ≤ (2 : ℝ) ^ (-23 : ℤ) by positivity]
  have h1su : (1 : ℝ) ≤ 1 + su := by linarith only [hsu0]
  have h1su0 : (0 : ℝ) ≤ 1 + su := by linarith only [hsu0]
  have hPowDsGe1 : (1 : ℝ) ≤ (1 + su) ^ ds.length := one_le_pow₀ h1su
  have hPowDs0 : (0 : ℝ) ≤ (1 + su) ^ ds.length := by linarith only [hPowDsGe1]
  have hlamP0 : 0 ≤ lamP := mul_nonneg heVAbs0 (by linarith only [hePRel0])
  have hsp0 : 0 ≤ step * pad + (2 : ℝ) ^ (-148 : ℤ) := add_nonneg (mul_nonneg hstep0 hpad0) (by positivity)
  have hτAdd0 : 0 ≤ τAdd :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hePAbs0 hhwV0)) (mul_nonneg hstep0 hpad0)) (by positivity)
  have hnp0 : (0 : ℝ) ≤ (n : ℝ) * eP.hi.toField := mul_nonneg (Nat.cast_nonneg n) hePHi0
  have hlen0 : (0 : ℝ) ≤ (ds.length : ℝ) := Nat.cast_nonneg ds.length
  set κ1 : ℝ := (1 + κ) * (1 + su) - 1
  set lam1 : ℝ := (lam + lamP) * (1 + su)
  set τ1 : ℝ := (τ + τAdd) * (1 + su)
  set Lm1 : ℝ := Lm + (n : ℝ) * eP.hi.toField
  have hκ1_ge : κ ≤ κ1 := by
    have := le_mul_of_one_le_right (by linarith only [hκ0] : (0 : ℝ) ≤ 1 + κ) h1su
    dsimp only [κ1]; linarith only [this]
  have hκ1_0 : 0 ≤ κ1 := hκ0.trans hκ1_ge
  have hlam1_0 : 0 ≤ lam1 := mul_nonneg (add_nonneg hlam0 hlamP0) h1su0
  have hτ1_0 : 0 ≤ τ1 := mul_nonneg (add_nonneg hτ0 hτAdd0) h1su0
  have hLm1_0 : 0 ≤ Lm1 := add_nonneg hLm0 hnp0
  have hκP1 : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ1 := hκP.trans hκ1_ge
  have hmPow : (1 + su) ^ m = (1 + su) * (1 + su) ^ ds.length := by
    dsimp only [m]; rw [pow_succ']
  have hκ2Eq : (1 + κ1) * (1 + su) ^ ds.length = (1 + κ) * (1 + su) ^ m := by
    dsimp only [κ1]; rw [hmPow]; ring
  have hlam2Le : (lam1 + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length ≤ (lam + (m : ℝ) * lamP) * (1 + su) ^ m := by
    have h1 : lam1 + (ds.length : ℝ) * lamP ≤ (lam + (m : ℝ) * lamP) * (1 + su) := by
      have hm1 : (ds.length : ℝ) * lamP ≤ ((ds.length : ℝ) * lamP) * (1 + su) :=
        le_mul_of_one_le_right (mul_nonneg hlen0 hlamP0) h1su
      dsimp only [lam1, m]; push_cast; linarith only [hm1]
    have h2 := mul_le_mul_of_nonneg_right h1 hPowDs0
    rw [hmPow]; linarith only [h2]
  have hτ2Le : (τ1 + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤ (τ + (m : ℝ) * τAdd) * (1 + su) ^ m := by
    have h1 : τ1 + (ds.length : ℝ) * τAdd ≤ (τ + (m : ℝ) * τAdd) * (1 + su) := by
      have hm1 : (ds.length : ℝ) * τAdd ≤ ((ds.length : ℝ) * τAdd) * (1 + su) :=
        le_mul_of_one_le_right (mul_nonneg hlen0 hτAdd0) h1su
      dsimp only [τ1, m]; push_cast; linarith only [hm1]
    have h2 := mul_le_mul_of_nonneg_right h1 hPowDs0
    rw [hmPow]; linarith only [h2]
  have hLm2Eq : Lm1 + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField) = Lm + (m : ℝ) * ((n : ℝ) * eP.hi.toField) := by
    dsimp only [Lm1, m]; push_cast; ring
  have hMaxDs :
      (((1 + κ1) * (1 + su) ^ ds.length) * V + (lam1 + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length) *
        (Lm1 + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (τ1 + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤ FloatFormat.fp32.maxFinite := by
    rw [hκ2Eq, hLm2Eq]
    have hLmM0 : 0 ≤ Lm + (m : ℝ) * ((n : ℝ) * eP.hi.toField) :=
      add_nonneg hLm0 (mul_nonneg (Nat.cast_nonneg _) hnp0)
    have h1 := mul_le_mul_of_nonneg_right (add_le_add_left hlam2Le (((1 + κ) * (1 + su) ^ m) * V)) hLmM0
    linarith only [h1, hτ2Le, hMaxFin]
  have hMax1 :
      ((1 + (κ + su * (1 + κ))) * V + (lam + lamP) * (1 + su)) * (Lm + (n : ℝ) * eP.hi.toField) +
        ((τ + (n : ℝ) * (eP.abs.toField * hwSzV)) * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ)) ≤
        FloatFormat.fp32.maxFinite := by
    have h1 : 1 + (κ + su * (1 + κ)) = 1 + κ1 := by dsimp only [κ1]; ring
    have h2 : (1 + κ1) * V ≤ ((1 + κ1) * (1 + su) ^ ds.length) * V :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hκ1_0]) hPowDsGe1) hV0
    have h3 : (lam + lamP) * (1 + su) ≤ (lam1 + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length := by
      have ha : lam1 ≤ lam1 + (ds.length : ℝ) * lamP := by have := mul_nonneg hlen0 hlamP0; linarith only [this]
      exact ha.trans (le_mul_of_one_le_right (add_nonneg hlam1_0 (mul_nonneg hlen0 hlamP0)) hPowDsGe1)
    have h4 : (τ + (n : ℝ) * (eP.abs.toField * hwSzV)) * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ) ≤ τ1 := by
      have hs := le_mul_of_one_le_right hsp0 h1su
      dsimp only [τ1, τAdd]; linarith only [hs]
    have h5 : τ1 ≤ (τ1 + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length := by
      have ha : τ1 ≤ τ1 + (ds.length : ℝ) * τAdd := by have := mul_nonneg hlen0 hτAdd0; linarith only [this]
      exact ha.trans (le_mul_of_one_le_right (add_nonneg hτ1_0 (mul_nonneg hlen0 hτAdd0)) hPowDsGe1)
    have h6 : Lm1 ≤ Lm1 + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField) := by
      have := mul_nonneg hlen0 hnp0; linarith only [this]
    have hR0 : 0 ≤ ((1 + κ1) * (1 + su) ^ ds.length) * V + (lam1 + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith only [hκ1_0]) hPowDs0) hV0)
        (mul_nonneg (add_nonneg hlam1_0 (mul_nonneg hlen0 hlamP0)) hPowDs0)
    rw [h1]
    have hmul := mul_le_mul (add_le_add h2 h3) h6 hLm1_0 hR0
    linarith only [hmul, h4, h5, hMaxDs]
  have hBase1 : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 selpBase = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        selpBase.hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 selpBase = some W ∧
        0 ≤ W ∧ W ≤ Lm1 ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V * W ∧
        |oH - oE| ≤ κ1 * S_m + lam1 * W + τ1 := by
    intro vE hvE
    have hCondSh : shiftVal sites unspecified envS envHw M0 cond = cond.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh hCondNoR hCondNe
    have hCondHw : cond.hwVal unspecified envHw M0 = cond.evalVal envHw M0 :=
      hwVal_eq_evalVal unspecified envHw M0 cond hCondNoR
    have hnmS : readsMath selpBase = false := rfl
    simp only [selpBase, shiftVal, readExpShift_of_readsMath_false hnmS rfl, readExpShiftChildren,
      shiftEvalVal, Option.bind_eq_bind] at hvE
    change (shiftVal sites unspecified envS envHw M0 cond).bind (fun vc =>
      if vc = .int 1 then shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc acc d0)
      else shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc (.const 0) d0)) = some vE at hvE
    rw [Option.bind_eq_some_iff] at hvE
    obtain ⟨vc, hvcS, hvBr⟩ := hvE
    have hvcEv : cond.evalVal envHw M0 = some vc := by rwa [hCondSh] at hvcS
    have hτStepLe : (τ + (n : ℝ) * (eP.abs.toField * hwSzV)) * (1 + su) + step * pad + (2 : ℝ) ^ (-148 : ℤ) ≤ τ1 := by
      have hs := le_mul_of_one_le_right hsp0 h1su
      dsimp only [τ1, τAdd]; linarith only [hs]
    by_cases hvc1 : vc = .int 1
    · subst hvc1
      simp only [↓reduceIte] at hvBr
      obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ :=
        rule_avgMma_mmaStep htc hκ0 hlam0 hV0 hτ0 hLm0 heP0 heVLe hκP (hCondAcc hvcEv) hd0.1 hd0.2 hMax1 vE hvBr
      refine ⟨oE, oH, W, S_m, vH, ?_, hE, hH, ?_, hW0, hWLm, hS0, hoS, hSV, by linarith only [herr, hτStepLe]⟩
      · simp only [selpBase, SymTerm.hwVal, hCondHw, hvcEv, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]; exact hHw
      · simp only [selpBase, weightSumVal, hvcS, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]; exact hW
    · simp only [hvc1, ↓reduceIte] at hvBr
      obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ :=
        rule_avgMma_mmaZeroStep htc hκ0 hlam0 hV0 hτ0 hLm0 heP0 heVLe hκP hd0.1 hd0.2 hMax1 vE hvBr
      refine ⟨oE, oH, W, S_m, vH, ?_, hE, hH, ?_, hW0, hWLm, hS0, hoS, hSV, by linarith only [herr, hτStepLe]⟩
      · simp only [selpBase, SymTerm.hwVal, hCondHw, hvcEv, hvc1, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]; exact hHw
      · simp only [selpBase, weightSumVal, hvcS, hvc1, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]; exact hW
  intro vE hvE
  obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ :=
    rule_avgMma_mmaChain htc hV0 heP0 hePHi0 hePRel0 hePAbs0 heVRel0 heVAbs0 heVLe
      ds selpBase κ1 lam1 τ1 Lm1 hκ1_0 hlam1_0 hτ1_0 hLm1_0 hκP1 hBase1 hds hMaxDs vE hvE
  refine ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, by rwa [← hLm2Eq], hS0, hoS, hSV, ?_⟩
  rw [hκ2Eq] at herr
  have hmLam := mul_le_mul_of_nonneg_right hlam2Le hW0
  linarith only [herr, hmLam, hτ2Le]

/-- Prove Hopper post-rescale `acc_o` fold `hStep` for
`mul.ftz(sTerm, mkMmaChain (selp cond (mmaAcc acc d0) (mmaAcc 0 d0)) ds)` from one `CheckTree` boolean! -/
theorem rule_avgMma_step_postRescaleChain {sites : List Nat} {ftz : Bool} {ty : FTy} {mBound N_max n : ℕ}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    {mPrev mCur cond acc d0 sTerm : SymTerm} {ds : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G κ0 V lamStep τStep LmStep : Dy} {eP eV : DyEst}
    {κ lam τ Lm : ℝ}
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm
      (mkMmaChain (.app3 .selp cond (.app2 .mmaAcc acc d0) (.app2 .mmaAcc (.const 0) d0)) ds)) = false)
    (hsWNone : weightSumVal sites unspecified envS envHw envW M0 sTerm = none)
    (hCondNoR : cond.noRounding = true) (hCondNe : noExactCallVars cond = true)
    (hchk : checkAvgMmaPostRescaleStep ty mBound N_max n (ds.length + 1)
      ηRes ηMRes ηStep ηMPot G κ0 V lamStep τStep LmStep eP eV = true)
    (hκLo : κ0.toField ≤ κ) (hκHi : κ ≤ G.toField * (1 + κ0.toField) - 1)
    (hlamLo : 0 ≤ lam) (hlamHi : lam ≤ G.toField * ((N_max : ℝ) * lamStep.toField))
    (hτLo : 0 ≤ τ) (hτHi : τ ≤ G.toField * ((N_max : ℝ) * τStep.toField))
    (hLmLo : 0 ≤ Lm) (hLmHi : Lm ≤ (N_max : ℝ) * LmStep.toField)
    (hRes : RescaleHolds sites ftz mBound ηRes ηMRes unspecified envS envHw M0 mPrev mCur sTerm)
    (hCondAcc : cond.evalVal envHw M0 = some (.int 1) →
      ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 acc = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          acc.hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          weightSumVal sites unspecified envS envHw envW M0 acc = some W ∧
          0 ≤ W ∧ W ≤ Lm ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤ κ * S_m + lam * W + τ)
    (hd0 : UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d0 ∧ isDotCallTerm d0)
    (hds : ∀ d ∈ ds, UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d ∧ isDotCallTerm d) :
    let chainTerm : SymTerm :=
      mkMmaChain (.app3 .selp cond (.app2 .mmaAcc acc d0) (.app2 .mmaAcc (.const 0) d0)) ds
    ∀ vE' : Val ℝ, shiftVal sites unspecified envS envHw M0
        (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm chainTerm) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ oE' oH' W' S_m' : ℝ, ∃ vH' : Val ℝ,
        (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) sTerm chainTerm).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (oE' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (oH' : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0
          (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm chainTerm) = some W' ∧
        0 ≤ W' ∧ W' ≤ Lm + LmStep.toField ∧ 0 ≤ S_m' ∧ |oE'| ≤ S_m' ∧ S_m' ≤ V.toField * W' ∧
        |oH' - oE'| ≤
          ((1 + κ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * S_m' +
          (lam * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + lamStep.toField) * W' +
          (τ * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + τStep.toField) := by
  intro chainTerm
  set m : ℕ := ds.length + 1
  simp only [checkAvgMmaPostRescaleStep, Bool.and_eq_true, DyEst.valid, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hmLt⟩, ⟨⟨hPRel0, hPAbs0⟩, hPLoHi⟩⟩, ⟨⟨hVRel0, hVAbs0⟩, _⟩⟩,
    hPLo0⟩, hVLe⟩, hκPC⟩, hηRes0⟩, hηM0⟩, _⟩, _⟩, hκ0_0⟩, hV0⟩, _⟩, _⟩, _⟩, _⟩,
    hδCapC⟩, hηStepC⟩, hηMC⟩, hlamAddC⟩, hτAddC⟩, hLmAddC⟩, hPreMulC⟩ := hchk
  have hPLo0' : (0 : ℝ) ≤ eP.lo.toField := by simpa [Dy.toField_zero] using Dy.le_sound (𝕜 := ℝ) hPLo0
  have hPHi0' : (0 : ℝ) ≤ eP.hi.toField := hPLo0'.trans (Dy.le_sound (𝕜 := ℝ) hPLoHi)
  have hPRel0' : (0 : ℝ) ≤ eP.rel.toField := Dy.nonneg_sound hPRel0
  have hPAbs0' : (0 : ℝ) ≤ eP.abs.toField := Dy.nonneg_sound hPAbs0
  have hVRel0' : (0 : ℝ) ≤ eV.rel.toField := Dy.nonneg_sound hVRel0
  have hVAbs0' : (0 : ℝ) ≤ eV.abs.toField := Dy.nonneg_sound hVAbs0
  have hV0' : (0 : ℝ) ≤ V.toField := Dy.nonneg_sound hV0
  have hVLe' : (eV.size.toField : ℝ) ≤ V.toField := Dy.le_sound (𝕜 := ℝ) hVLe
  have hκ0' : (0 : ℝ) ≤ κ0.toField := Dy.nonneg_sound hκ0_0
  have hκ0 : 0 ≤ κ := hκ0'.trans hκLo
  have hκP : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κ := by
    have h := Dy.le_sound (𝕜 := ℝ) hκPC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one] at h
    exact h.trans hκLo
  have hηRes0' : (0 : ℝ) ≤ ηRes.toField := Dy.nonneg_sound hηRes0
  have hηM0' : (0 : ℝ) ≤ ηMRes.toField := Dy.nonneg_sound hηM0
  obtain ⟨hDelta0, hDeltaLe⟩ := hRes.deltaMaxOpt_bounds
  set δs : ℝ := ηRes.toField + ηMRes.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)
  set δsMax : ℝ := ηRes.toField + ηMRes.toField * ((2 * mBound : ℕ) : ℝ)
  have hδs0 : 0 ≤ δs := add_nonneg hηRes0' (mul_nonneg hηM0' hDelta0)
  have hδsLeMax : δs ≤ δsMax := by
    have := mul_le_mul_of_nonneg_left hDeltaLe hηM0'
    dsimp only [δs, δsMax]; linarith only [this]
  have hδsCapMax : δsMax ≤ 1 := by
    have hC := Dy.le_sound (𝕜 := ℝ) hδCapC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hC
    dsimp only [δsMax]; push_cast; linarith only [hC]
  set u24 : ℝ := (2 : ℝ) ^ (-24 : ℤ)
  have h1u24 : (1 : ℝ) ≤ 1 + u24 := by dsimp only [u24]; norm_num
  set errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
  set errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
  set hwSzP : ℝ := eP.size.toField + errP
  set hwSzV : ℝ := eV.size.toField + errV
  set pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
    ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
  set u23 : ℝ := (2 : ℝ) ^ (-23 : ℤ)
  set step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u23)
  set su : ℝ := step + u23
  set lamP : ℝ := eV.abs.toField * (1 + eP.rel.toField)
  set τAdd : ℝ := (n : ℝ) * (eP.abs.toField * hwSzV) + step * pad + (2 : ℝ) ^ (-148 : ℤ)
  set suDy : Dy := (((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).add (Dy.pow2 (-23))
  set gMmaDy : Dy := dyPowUpFuel 16 (Dy.one.add suDy) m
  set gTotDy : Dy := (Dy.one.add (Dy.pow2 (-24))).mul gMmaDy
  have hsuDyEq : suDy.toField = su := by
    simp only [suDy, su, step, u23, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
      Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsu0 : 0 ≤ su := by dsimp only [su, step, u23]; positivity
  have hPowMma0 : (0 : ℝ) ≤ (1 + su) ^ m := pow_nonneg (by linarith only [hsu0]) _
  have hPowMmaLe : (1 + su) ^ m ≤ gMmaDy.toField := by
    have h := dyPowUpFuel_sound (𝕜 := ℝ) (base := Dy.one.add suDy)
      (by rw [Dy.toField_add, Dy.toField_one, hsuDyEq]; linarith only [hsu0]) 16 m hmLt
    simpa only [Dy.toField_add, Dy.toField_one, hsuDyEq] using h
  have hgMma0 : (0 : ℝ) ≤ gMmaDy.toField := hPowMma0.trans hPowMmaLe
  have hPowTotLe : (1 + u24) * (1 + su) ^ m ≤ gTotDy.toField := by
    rw [show gTotDy.toField = (1 + u24) * gMmaDy.toField by
      simp only [gTotDy, u24, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_pow2]]
    exact mul_le_mul_of_nonneg_left hPowMmaLe (by linarith only [h1u24])
  have hSzP0 : (0 : ℝ) ≤ eP.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hSzV0 : (0 : ℝ) ≤ eV.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hlamP0 : 0 ≤ lamP := mul_nonneg hVAbs0' (by linarith only [hPRel0'])
  have hτAdd0 : 0 ≤ τAdd := by
    have hp0 : 0 ≤ pad := le_max_of_le_left (by positivity)
    dsimp only [τAdd, hwSzV, errV, step, u23]; positivity
  have hPreMulSmall :
      (((1 + κ) * (1 + su) ^ m) * V.toField + (lam + (m : ℝ) * lamP) * (1 + su) ^ m) *
        (Lm + (m : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (τ + (m : ℝ) * τAdd) * (1 + su) ^ m ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have hC := Dy.le_sound (𝕜 := ℝ) hPreMulC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_max, Dy.toField_one,
      Dy.toField_ofInt, Dy.toField_pow2, Int.cast_add, Int.cast_natCast, Int.cast_one] at hC
    have h1 : ((1 + κ) * (1 + su) ^ m) * V.toField ≤ ((1 + (G.toField * (1 + κ0.toField) - 1)) * gMmaDy.toField) * V.toField :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith only [hκHi]) hPowMmaLe hPowMma0 (by linarith only [hκ0, hκHi])) hV0'
    have h2 : (lam + (m : ℝ) * lamP) * (1 + su) ^ m ≤
        (G.toField * ((N_max : ℝ) * lamStep.toField) + (m : ℝ) * lamP) * gMmaDy.toField :=
      mul_le_mul (by linarith only [hlamHi]) hPowMmaLe hPowMma0
        (add_nonneg (by linarith only [hlamLo, hlamHi]) (mul_nonneg (Nat.cast_nonneg _) hlamP0))
    have h3 : (τ + (m : ℝ) * τAdd) * (1 + su) ^ m ≤
        (G.toField * ((N_max : ℝ) * τStep.toField) + (m : ℝ) * τAdd) * gMmaDy.toField :=
      mul_le_mul (by linarith only [hτHi]) hPowMmaLe hPowMma0
        (add_nonneg (by linarith only [hτLo, hτHi]) (mul_nonneg (Nat.cast_nonneg _) hτAdd0))
    have hLmM0 : 0 ≤ Lm + (m : ℝ) * ((n : ℝ) * eP.hi.toField) :=
      add_nonneg hLmLo (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hPHi0'))
    have hR0 : 0 ≤ ((1 + (G.toField * (1 + κ0.toField) - 1)) * gMmaDy.toField) * V.toField +
        (G.toField * ((N_max : ℝ) * lamStep.toField) + (m : ℝ) * lamP) * gMmaDy.toField :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith only [hκ0, hκHi]) hgMma0) hV0')
        (mul_nonneg (add_nonneg (by linarith only [hlamLo, hlamHi]) (mul_nonneg (Nat.cast_nonneg _) hlamP0)) hgMma0)
    have h4 := mul_le_mul (add_le_add h1 h2) (by linarith only [hLmHi] : Lm + (m : ℝ) * ((n : ℝ) * eP.hi.toField) ≤
      (N_max : ℝ) * LmStep.toField + (m : ℝ) * ((n : ℝ) * eP.hi.toField)) hLmM0 hR0
    have hEqC : (((1 + (G.toField * (1 + κ0.toField) - 1)) * gMmaDy.toField) * V.toField +
        (G.toField * ((N_max : ℝ) * lamStep.toField) + (m : ℝ) * lamP) * gMmaDy.toField) *
        ((N_max : ℝ) * LmStep.toField + (m : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (G.toField * ((N_max : ℝ) * τStep.toField) + (m : ℝ) * τAdd) * gMmaDy.toField ≤ (2 : ℝ) ^ (30 : ℤ) := by
      simpa only [gMmaDy, suDy, lamP, τAdd, step, pad, hwSzP, hwSzV, errP, errV, u23,
        Dy.toField_add, Dy.toField_mul, Dy.toField_max, Dy.toField_one, Dy.toField_ofInt,
        Dy.toField_pow2, Int.cast_add, Int.cast_natCast, Int.cast_one] using hC
    linarith only [h4, h3, hEqC]
  have h2p30LeMax : ((2 : ℝ) ^ (30 : ℤ)) ≤ FloatFormat.fp32.maxFinite := by
    rw [← Dy.maxFinite_toField (𝕜 := ℝ) .fp32]
    have h := Dy.le_sound (𝕜 := ℝ) (show (Dy.pow2 30).le (Dy.maxFinite .fp32) = true by decide)
    simpa only [Dy.toField_pow2] using h
  have hChain := rule_avgMma_selpInitChain htc hsh hCondNoR hCondNe hV0' hPLo0' hPHi0' hPRel0' hPAbs0'
    hVRel0' hVAbs0' hVLe' hκ0 hlamLo hτLo hLmLo hκP hCondAcc hd0 hds (hPreMulSmall.trans h2p30LeMax)
  set κ2 : ℝ := (1 + κ) * (1 + su) ^ m - 1
  set lam2 : ℝ := (lam + (m : ℝ) * lamP) * (1 + su) ^ m
  set τ2 : ℝ := (τ + (m : ℝ) * τAdd) * (1 + su) ^ m
  set Lm2 : ℝ := Lm + (m : ℝ) * ((n : ℝ) * eP.hi.toField)
  have hκ2_0 : 0 ≤ κ2 := by
    have h1 := one_le_pow₀ (by linarith only [hsu0] : (1 : ℝ) ≤ 1 + su) (n := m)
    have h2 := le_mul_of_one_le_right (by linarith only [hκ0] : (0 : ℝ) ≤ 1 + κ) h1
    dsimp only [κ2]; linarith only [h2, hκ0]
  have hlam2_0 : 0 ≤ lam2 := mul_nonneg (add_nonneg hlamLo (mul_nonneg (Nat.cast_nonneg _) hlamP0)) hPowMma0
  have hτ2_0 : 0 ≤ τ2 := mul_nonneg (add_nonneg hτLo (mul_nonneg (Nat.cast_nonneg _) hτAdd0)) hPowMma0
  have hLm2_0 : 0 ≤ Lm2 := add_nonneg hLmLo (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hPHi0'))
  have hAccSmall2 : ((1 + κ2) * V.toField + lam2) * Lm2 + τ2 ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have : 1 + κ2 = (1 + κ) * (1 + su) ^ m := by dsimp only [κ2]; ring
    rw [this]; exact hPreMulSmall
  have hMulAll := rule_avgMma_rescaleMul_comm hnmMul hsWNone hκ2_0 hlam2_0 hV0' hτ2_0 hLm2_0 hRes hδsCapMax hChain hAccSmall2
  have hFactorLe : (1 + δs) * ((1 + u24) * (1 + su) ^ m) ≤
      1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) := by
    have hS := Dy.le_sound (𝕜 := ℝ) hηStepC
    have hM := Dy.le_sound (𝕜 := ℝ) hηMC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one] at hS hM
    have h1 := mul_le_mul_of_nonneg_left hPowTotLe (by linarith only [hδs0] : 0 ≤ 1 + δs)
    have h2 : (1 + δs) * gTotDy.toField = (1 + ηRes.toField) * gTotDy.toField +
        (ηMRes.toField * gTotDy.toField) * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) := by
      dsimp only [δs]; ring
    have h3 := mul_le_mul_of_nonneg_right hM hDelta0
    linarith only [h1, h2, h3, hS]
  have hResMulLe : (1 + δs) * (1 + u24) ≤ (1 + u24) * (1 + δsMax) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [hδsLeMax]) (by linarith only [h1u24])
  have hlamAddLe : ((m : ℝ) * lamP) * (1 + su) ^ m * (1 + δs) * (1 + u24) ≤ lamStep.toField := by
    have hC := Dy.le_sound (𝕜 := ℝ) hlamAddC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hC
    have h1 : ((m : ℝ) * lamP) * (1 + su) ^ m ≤ ((m : ℝ) * lamP) * gMmaDy.toField :=
      mul_le_mul_of_nonneg_left hPowMmaLe (mul_nonneg (Nat.cast_nonneg _) hlamP0)
    have h2 : ((m : ℝ) * lamP) * (1 + su) ^ m * ((1 + δs) * (1 + u24)) ≤
        (((m : ℝ) * lamP) * gMmaDy.toField) * ((1 + u24) * (1 + δsMax)) :=
      mul_le_mul h1 hResMulLe (mul_nonneg (by linarith only [hδs0]) (by linarith only [h1u24]))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlamP0) hgMma0)
    have h3 : (((m : ℝ) * lamP) * gMmaDy.toField) * ((1 + u24) * (1 + δsMax)) ≤ lamStep.toField := by
      simpa only [gMmaDy, suDy, lamP, u24, δsMax, Dy.toField_add, Dy.toField_mul, Dy.toField_one,
        Dy.toField_ofInt, Dy.toField_pow2, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_mul, Nat.cast_ofNat] using hC
    linarith only [h2, h3]
  have hτAddLe : ((m : ℝ) * τAdd) * (1 + su) ^ m * (1 + δs) * (1 + u24) + (2 : ℝ) ^ (-90 : ℤ) ≤ τStep.toField := by
    have hC := Dy.le_sound (𝕜 := ℝ) hτAddC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_max, Dy.toField_one, Dy.toField_ofInt,
      Dy.toField_pow2, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one] at hC
    have h1 : ((m : ℝ) * τAdd) * (1 + su) ^ m ≤ ((m : ℝ) * τAdd) * gMmaDy.toField :=
      mul_le_mul_of_nonneg_left hPowMmaLe (mul_nonneg (Nat.cast_nonneg _) hτAdd0)
    have h2 : ((m : ℝ) * τAdd) * (1 + su) ^ m * ((1 + δs) * (1 + u24)) ≤
        (((m : ℝ) * τAdd) * gMmaDy.toField) * ((1 + u24) * (1 + δsMax)) :=
      mul_le_mul h1 hResMulLe (mul_nonneg (by linarith only [hδs0]) (by linarith only [h1u24]))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hτAdd0) hgMma0)
    have h3 : (((m : ℝ) * τAdd) * gMmaDy.toField) * ((1 + u24) * (1 + δsMax)) + (2 : ℝ) ^ (-90 : ℤ) ≤ τStep.toField := by
      simpa only [gMmaDy, suDy, τAdd, step, pad, hwSzP, hwSzV, errP, errV, u23, u24, δsMax,
        Dy.toField_add, Dy.toField_mul, Dy.toField_max, Dy.toField_one, Dy.toField_ofInt,
        Dy.toField_pow2, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one,
        Nat.cast_mul, Nat.cast_ofNat] using hC
    linarith only [h2, h3]
  intro vE' hvE'
  obtain ⟨hNoDrop, oE', oH', W', S_m', vH', hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ := hMulAll vE' hvE'
  refine ⟨hNoDrop, oE', oH', W', S_m', vH', hHw, hE, hH, hW, hW0, ?_, hS0, hoS, hSV, ?_⟩
  · have hLmC := Dy.le_sound (𝕜 := ℝ) hLmAddC
    simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] at hLmC
    dsimp only [Lm2] at hWLm; linarith only [hWLm, hLmC]
  · have hκEq : (1 + κ2) * (1 + δs) * (1 + u24) = (1 + κ) * ((1 + δs) * ((1 + u24) * (1 + su) ^ m)) := by
      dsimp only [κ2]; ring
    have hlamEq : lam2 * (1 + δs) * (1 + u24) =
        lam * ((1 + δs) * ((1 + u24) * (1 + su) ^ m)) + ((m : ℝ) * lamP) * (1 + su) ^ m * (1 + δs) * (1 + u24) := by
      dsimp only [lam2]; ring
    have hτEq : τ2 * (1 + δs) * (1 + u24) + (2 : ℝ) ^ (-90 : ℤ) =
        τ * ((1 + δs) * ((1 + u24) * (1 + su) ^ m)) + (((m : ℝ) * τAdd) * (1 + su) ^ m * (1 + δs) * (1 + u24) + (2 : ℝ) ^ (-90 : ℤ)) := by
      dsimp only [τ2]; ring
    have herr' : |oH' - oE'| ≤ ((1 + κ2) * (1 + δs) * (1 + u24) - 1) * S_m' +
        (lam2 * (1 + δs) * (1 + u24)) * W' + (τ2 * (1 + δs) * (1 + u24) + (2 : ℝ) ^ (-90 : ℤ)) := by
      simpa only [δs, u24, add_assoc] using herr
    rw [hκEq, hlamEq, hτEq] at herr'
    have hm1 := mul_le_mul_of_nonneg_left hFactorLe (by linarith only [hκ0] : 0 ≤ 1 + κ)
    have hm2 := mul_le_mul_of_nonneg_right (by linarith only [hm1] :
      (1 + κ) * ((1 + δs) * ((1 + u24) * (1 + su) ^ m)) - 1 ≤
      (1 + κ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) hS0
    have hm3 := mul_le_mul_of_nonneg_left hFactorLe hlamLo
    have hm4 := mul_le_mul_of_nonneg_right (add_le_add hm3 hlamAddLe) hW0
    have hm5 := mul_le_mul_of_nonneg_left hFactorLe hτLo
    linarith only [herr', hm2, hm4, hm5, hτAddLe]

/-- Decidable check for Hopper epilogue post-loop guarded `acc_o` MMA chain (`ASSUMED 1582..1645`). -/
def checkAvgMmaPostLoopGuard (ty : FTy) (N_max n m : ℕ)
    (G κ0 V lamStep τStep LmStep κOut lamOut τOut LmOut : Dy) (eP eV : DyEst) : Bool :=
  let errP := (eP.rel.mul eP.size).add eP.abs
  let errV := (eV.rel.mul eV.size).add eV.abs
  let hwSzP := eP.size.add errP
  let hwSzV := eV.size.add errV
  let minE := Dy.pow2 ty.fmt.emin
  let pad := (Dy.pow2 FloatFormat.fp32.emin).max ((minE.mul (hwSzP.add hwSzV)).add (minE.mul minE))
  let u := Dy.pow2 (-23)
  let step := ((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add u)
  let su := step.add u
  let gMma := dyPowUpFuel 16 (Dy.one.add su) m
  let lamP := eV.abs.mul (Dy.one.add eP.rel)
  let τAdd := (((Dy.ofInt n).mul (eP.abs.mul hwSzV)).add (step.mul pad)).add (Dy.pow2 (-148))
  let κF := (G.mul (Dy.one.add κ0)).sub Dy.one
  let lamF := G.mul ((Dy.ofInt N_max).mul lamStep)
  let τF := G.mul ((Dy.ofInt N_max).mul τStep)
  let LmF := (Dy.ofInt N_max).mul LmStep
  let κP := (eP.rel.mul (Dy.one.add eV.rel)).add eV.rel
  let κFin := ((Dy.one.add κF).mul gMma).sub Dy.one
  let lamFin := (lamF.add ((Dy.ofInt m).mul lamP)).mul gMma
  let τFin := (τF.add ((Dy.ofInt m).mul τAdd)).mul gMma
  let LmFin := LmF.add ((Dy.ofInt m).mul ((Dy.ofInt n).mul eP.hi))
  let maxFin := (((Dy.one.add κFin).mul V).add lamFin).mul LmFin |>.add τFin
  (ty == .bf16 || ty == .f16) && 1 ≤ m && m < 2 ^ 16 &&
  eP.valid && eV.valid && Dy.zero.le eP.lo && eV.size.le V && κP.le κF &&
  Dy.one.le G && κ0.nonneg && V.nonneg && lamStep.nonneg && τStep.nonneg && LmStep.nonneg &&
  κOut.nonneg && lamOut.nonneg && τOut.nonneg && LmOut.nonneg &&
  κFin.le κOut && lamFin.le lamOut && τFin.le τOut && LmFin.le LmOut &&
  maxFin.le (Dy.maxFinite .fp32)

/-- Hopper epilogue post-loop `acc_o` guard rule (`ASSUMED 1582..1645`): combines
`rule_shift_avgMmaFold_postRescale` (`1 ≤ k ≤ N_max`) with `rule_evalVal_cdivGuard_implies_pos`
on the `cdiv - 1 < 1` guard to produce `AvgHolds` for the epilogue MMA chain. -/
theorem rule_shift_avgMma_postLoopGuard {S : KernelNumericsSummary} {ty : FTy} {N_max n : ℕ}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg a1 c1 a2 c2 x1 x2 d0 : SymTerm} {kPow : Nat} {ds : List SymTerm}
    {deadInit? : Option SymTerm}
    {G κ0 V lamStep τStep LmStep κOut lamOut τOut LmOut : Dy} {eP eV : DyEst}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hm1 : cdivPow2Match a1 c1 = some (x1, kPow))
    (hm2 : cdivPow2Match a2 c2 = some (x2, kPow))
    (hxEq : symTermEq x1 x2 = true)
    (hpX : isPureIntW S .w32 x1 = true)
    (hrx : decide (1 ≤ (evalIntIvBase S .w32 true x1).1 ∧ (evalIntIvBase S .w32 true x1).2 < 2 ^ 31) = true)
    (hkNoR : (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .sub ⟨.s, .w64⟩) (.const 18446744073709551615)
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app1 (.iun .neg ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a1 c1))
            (.const 1))))
      (.const 1)).noRounding = true)
    (hkNe : noExactCallVars (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .sub ⟨.s, .w64⟩) (.const 18446744073709551615)
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app1 (.iun .neg ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a1 c1))
            (.const 1))))
      (.const 1)) = true)
    (hCondNoR : (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩)
      (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a2 c2) (.const 4294967295))
        (.const 1)) (.const 0) (.const 1)) (.const 0)).noRounding = true)
    (hCondNe : noExactCallVars (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩)
      (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a2 c2) (.const 4294967295))
        (.const 1)) (.const 0) (.const 1)) (.const 0)) = true)
    (hkLe : ∀ kv : ℤ, (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .sub ⟨.s, .w64⟩) (.const 18446744073709551615)
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app1 (.iun .neg ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a1 c1))
            (.const 1))))
      (.const 1)).evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hchk : checkAvgMmaPostLoopGuard ty N_max n (ds.length + 1)
      G κ0 V lamStep τStep LmStep κOut lamOut τOut LmOut eP eV = true)
    (hFold : ∀ (t : ℤ) (k : ℕ), 1 ≤ k → k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some W ∧
          0 ≤ W ∧ W ≤ (N_max : ℝ) * LmStep.toField ∧
          0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤
            (G.toField * (1 + κ0.toField) - 1) * S_m +
            G.toField * ((N_max : ℝ) * lamStep.toField) * W +
            G.toField * ((N_max : ℝ) * τStep.toField))
    (hd0 : UniformDotBoundsHolds S.shiftSites ty n eP eV unspecified envS envHw envW0 M0 d0 ∧ isDotCallTerm d0)
    (hds : ∀ d ∈ ds, UniformDotBoundsHolds S.shiftSites ty n eP eV unspecified envS envHw envW0 M0 d ∧ isDotCallTerm d) :
    let kArg : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .sub ⟨.s, .w64⟩) (.const 18446744073709551615)
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app1 (.iun .neg ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a1 c1))
            (.const 1))))
      (.const 1)
    let innerCond : SymTerm := .app2 (.setp .lt ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a2 c2) (.const 4294967295))
      (.const 1)
    let outerCond : SymTerm := .app2 (.setp .ne ⟨.b, .w32⟩)
      (.app3 .selp innerCond (.const 0) (.const 1)) (.const 0)
    let carTerm : SymTerm := .app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg
    let accTerm : SymTerm := match deadInit? with
      | none => carTerm
      | some d => .app3 .selp innerCond d carTerm
    AvgHolds S.shiftSites κOut lamOut V τOut LmOut unspecified envS envHw envW0 M0
      (mkMmaChain (.app3 .selp outerCond
        (.app2 .mmaAcc accTerm d0)
        (.app2 .mmaAcc (.const 0) d0)) ds) := by
  intro kArg innerCond outerCond carTerm accTerm
  set m : ℕ := ds.length + 1
  simp only [checkAvgMmaPostLoopGuard, Bool.and_eq_true, DyEst.valid, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hmLt⟩, ⟨⟨hPRel0, hPAbs0⟩, hPLoHi⟩⟩, ⟨⟨hVRel0, hVAbs0⟩, _⟩⟩,
    hPLo0⟩, hVLe⟩, hκPC⟩, hG1⟩, hκ0_0⟩, hV0⟩, hlamS0⟩, hτS0⟩, hLmS0⟩,
    hκON⟩, hlamON⟩, hτON⟩, hLmON⟩, hκFinC⟩, hlamFinC⟩, hτFinC⟩, hLmFinC⟩, hMaxFinC⟩ := hchk
  have hPLo0' : (0 : ℝ) ≤ eP.lo.toField := by simpa [Dy.toField_zero] using Dy.le_sound (𝕜 := ℝ) hPLo0
  have hPHi0' : (0 : ℝ) ≤ eP.hi.toField := hPLo0'.trans (Dy.le_sound (𝕜 := ℝ) hPLoHi)
  have hPRel0' : (0 : ℝ) ≤ eP.rel.toField := Dy.nonneg_sound hPRel0
  have hPAbs0' : (0 : ℝ) ≤ eP.abs.toField := Dy.nonneg_sound hPAbs0
  have hVRel0' : (0 : ℝ) ≤ eV.rel.toField := Dy.nonneg_sound hVRel0
  have hVAbs0' : (0 : ℝ) ≤ eV.abs.toField := Dy.nonneg_sound hVAbs0
  have hV0' : (0 : ℝ) ≤ V.toField := Dy.nonneg_sound hV0
  have hVLe' : (eV.size.toField : ℝ) ≤ V.toField := Dy.le_sound (𝕜 := ℝ) hVLe
  have hG1' : (1 : ℝ) ≤ G.toField := by simpa [Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hG1
  have hκ0' : (0 : ℝ) ≤ κ0.toField := Dy.nonneg_sound hκ0_0
  have hlamS0' : (0 : ℝ) ≤ lamStep.toField := Dy.nonneg_sound hlamS0
  have hτS0' : (0 : ℝ) ≤ τStep.toField := Dy.nonneg_sound hτS0
  have hLmS0' : (0 : ℝ) ≤ LmStep.toField := Dy.nonneg_sound hLmS0
  set κF : ℝ := G.toField * (1 + κ0.toField) - 1
  set lamF : ℝ := G.toField * ((N_max : ℝ) * lamStep.toField)
  set τF : ℝ := G.toField * ((N_max : ℝ) * τStep.toField)
  set LmF : ℝ := (N_max : ℝ) * LmStep.toField
  have hκF0 : 0 ≤ κF := by
    have := mul_le_mul_of_nonneg_right hG1' (by linarith only [hκ0'] : (0 : ℝ) ≤ 1 + κ0.toField)
    dsimp only [κF]; linarith only [this, hκ0']
  have hlamF0 : 0 ≤ lamF := mul_nonneg (by linarith only [hG1']) (mul_nonneg (Nat.cast_nonneg _) hlamS0')
  have hτF0 : 0 ≤ τF := mul_nonneg (by linarith only [hG1']) (mul_nonneg (Nat.cast_nonneg _) hτS0')
  have hLmF0 : 0 ≤ LmF := mul_nonneg (Nat.cast_nonneg _) hLmS0'
  have hκP : eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField ≤ κF := by
    have h := Dy.le_sound (𝕜 := ℝ) hκPC
    simpa only [κF, Dy.toField_sub, Dy.toField_add, Dy.toField_mul, Dy.toField_one] using h
  set errP : ℝ := eP.rel.toField * eP.size.toField + eP.abs.toField
  set errV : ℝ := eV.rel.toField * eV.size.toField + eV.abs.toField
  set hwSzP : ℝ := eP.size.toField + errP
  set hwSzV : ℝ := eV.size.toField + errV
  set pad : ℝ := max ((2 : ℝ) ^ FloatFormat.fp32.emin)
    ((2 : ℝ) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : ℝ) ^ ty.fmt.emin * (2 : ℝ) ^ ty.fmt.emin)
  set u23 : ℝ := (2 : ℝ) ^ (-23 : ℤ)
  set step : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ (-25 : ℤ) * (1 + u23)
  set su : ℝ := step + u23
  set lamP : ℝ := eV.abs.toField * (1 + eP.rel.toField)
  set τAdd : ℝ := (n : ℝ) * (eP.abs.toField * hwSzV) + step * pad + (2 : ℝ) ^ (-148 : ℤ)
  set suDy : Dy := (((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).add (Dy.pow2 (-23))
  set gMmaDy : Dy := dyPowUpFuel 16 (Dy.one.add suDy) m
  have hsuDyEq : suDy.toField = su := by
    simp only [suDy, su, step, u23, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
      Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsu0 : 0 ≤ su := by dsimp only [su, step, u23]; positivity
  have hPowMma0 : (0 : ℝ) ≤ (1 + su) ^ m := pow_nonneg (by linarith only [hsu0]) _
  have hPowMmaLe : (1 + su) ^ m ≤ gMmaDy.toField := by
    have h := dyPowUpFuel_sound (𝕜 := ℝ) (base := Dy.one.add suDy)
      (by rw [Dy.toField_add, Dy.toField_one, hsuDyEq]; linarith only [hsu0]) 16 m hmLt
    simpa only [Dy.toField_add, Dy.toField_one, hsuDyEq] using h
  have hSzP0 : (0 : ℝ) ≤ eP.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hSzV0 : (0 : ℝ) ≤ eV.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hlamP0 : 0 ≤ lamP := mul_nonneg hVAbs0' (by linarith only [hPRel0'])
  have hτAdd0 : 0 ≤ τAdd := by
    have hp0 : 0 ≤ pad := le_max_of_le_left (by positivity)
    dsimp only [τAdd, hwSzV, errV, step, u23]; positivity
  have hκFinLe : (1 + κF) * (1 + su) ^ m - 1 ≤ κOut.toField := by
    have hC := Dy.le_sound (𝕜 := ℝ) hκFinC
    have hm1 := mul_le_mul_of_nonneg_left hPowMmaLe (by linarith only [hκF0] : (0 : ℝ) ≤ 1 + κF)
    have hEq : ((1 + κF) * gMmaDy.toField - 1) ≤ κOut.toField := by
      simpa only [κF, gMmaDy, suDy, Dy.toField_sub, Dy.toField_add, Dy.toField_mul, Dy.toField_one] using hC
    linarith only [hm1, hEq]
  have hlamFinLe : (lamF + (m : ℝ) * lamP) * (1 + su) ^ m ≤ lamOut.toField := by
    have hC := Dy.le_sound (𝕜 := ℝ) hlamFinC
    have hm1 := mul_le_mul_of_nonneg_left hPowMmaLe (add_nonneg hlamF0 (mul_nonneg (Nat.cast_nonneg m) hlamP0))
    have hEq : (lamF + (m : ℝ) * lamP) * gMmaDy.toField ≤ lamOut.toField := by
      simpa only [lamF, gMmaDy, suDy, lamP, Dy.toField_add, Dy.toField_mul, Dy.toField_one,
        Dy.toField_ofInt, Int.cast_natCast] using hC
    exact hm1.trans hEq
  have hτFinLe : (τF + (m : ℝ) * τAdd) * (1 + su) ^ m ≤ τOut.toField := by
    have hC := Dy.le_sound (𝕜 := ℝ) hτFinC
    have hm1 := mul_le_mul_of_nonneg_left hPowMmaLe (add_nonneg hτF0 (mul_nonneg (Nat.cast_nonneg m) hτAdd0))
    have hEq : (τF + (m : ℝ) * τAdd) * gMmaDy.toField ≤ τOut.toField := by
      simpa only [τF, gMmaDy, suDy, τAdd, step, pad, hwSzP, hwSzV, errP, errV, u23,
        Dy.toField_add, Dy.toField_mul, Dy.toField_max, Dy.toField_one, Dy.toField_ofInt,
        Dy.toField_pow2, Int.cast_add, Int.cast_natCast, Int.cast_one] using hC
    exact hm1.trans hEq
  have hLmFinLe : LmF + (m : ℝ) * ((n : ℝ) * eP.hi.toField) ≤ LmOut.toField := by
    have hC := Dy.le_sound (𝕜 := ℝ) hLmFinC
    simpa only [LmF, Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] using hC
  have hMaxFin :
      (((1 + κF) * (1 + su) ^ m) * V.toField + (lamF + (m : ℝ) * lamP) * (1 + su) ^ m) *
        (LmF + (m : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (τF + (m : ℝ) * τAdd) * (1 + su) ^ m ≤ FloatFormat.fp32.maxFinite := by
    have hC := Dy.le_sound (𝕜 := ℝ) hMaxFinC
    rw [Dy.maxFinite_toField] at hC
    have h1 : (1 + κF) * (1 + su) ^ m * V.toField ≤ (1 + ((1 + κF) * gMmaDy.toField - 1)) * V.toField := by
      have hm1 := mul_le_mul_of_nonneg_left hPowMmaLe (by linarith only [hκF0] : (0 : ℝ) ≤ 1 + κF)
      have := mul_le_mul_of_nonneg_right (by linarith only [hm1] : (1 + κF) * (1 + su) ^ m ≤ 1 + ((1 + κF) * gMmaDy.toField - 1)) hV0'
      exact this
    have h2 : (lamF + (m : ℝ) * lamP) * (1 + su) ^ m ≤ (lamF + (m : ℝ) * lamP) * gMmaDy.toField :=
      mul_le_mul_of_nonneg_left hPowMmaLe (add_nonneg hlamF0 (mul_nonneg (Nat.cast_nonneg m) hlamP0))
    have h3 : (τF + (m : ℝ) * τAdd) * (1 + su) ^ m ≤ (τF + (m : ℝ) * τAdd) * gMmaDy.toField :=
      mul_le_mul_of_nonneg_left hPowMmaLe (add_nonneg hτF0 (mul_nonneg (Nat.cast_nonneg m) hτAdd0))
    have hLmM0 : 0 ≤ LmF + (m : ℝ) * ((n : ℝ) * eP.hi.toField) :=
      add_nonneg hLmF0 (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (Nat.cast_nonneg n) hPHi0'))
    have h4 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hLmM0
    have hEqC : ((1 + ((1 + κF) * gMmaDy.toField - 1)) * V.toField + (lamF + (m : ℝ) * lamP) * gMmaDy.toField) *
        (LmF + (m : ℝ) * ((n : ℝ) * eP.hi.toField)) + (τF + (m : ℝ) * τAdd) * gMmaDy.toField ≤
        FloatFormat.fp32.maxFinite := by
      simpa only [κF, lamF, τF, LmF, gMmaDy, suDy, lamP, τAdd, step, pad, hwSzP, hwSzV, errP, errV, u23,
        Dy.toField_sub, Dy.toField_add, Dy.toField_mul, Dy.toField_max, Dy.toField_one,
        Dy.toField_ofInt, Dy.toField_pow2, Int.cast_add, Int.cast_natCast, Int.cast_one] using hC
    linarith only [h4, h3, hEqC]
  have hCondAcc : outerCond.evalVal envHw M0 = some (.int 1) →
      ∀ vE : Val ℝ, shiftVal S.shiftSites unspecified envS envHw M0 accTerm = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          accTerm.hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          weightSumVal S.shiftSites unspecified envS envHw envW0 M0 accTerm = some W ∧
          0 ≤ W ∧ W ≤ LmF ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤ κF * S_m + lamF * W + τF := by
    intro hOC vE hvE
    -- Extract `innerCond.evalVal envHw M0 = some (.int 0)` from `outerCond = some (.int 1)`
    have hInner0 : innerCond.evalVal envHw M0 = some (.int 0) := by
      rw [SymTerm.evalVal] at hOC
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hOC
      obtain ⟨vSel, hvSel, v0, hv0, hne⟩ := hOC
      simp only [SymTerm.evalVal, Option.some.injEq] at hv0; subst hv0
      rw [SymTerm.evalVal] at hvSel
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvSel
      obtain ⟨vIn, hvIn, hbr⟩ := hvSel
      -- `vIn` is the result of `setp .lt (add s32 _ _) 1`, so `va` and `vb` are both `.int`!
      have hvIn01 : vIn = .int 0 ∨ vIn = .int 1 := by
        rw [SymTerm.evalVal] at hvIn
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvIn
        obtain ⟨va, hva, vb, hvb, hlt⟩ := hvIn
        simp only [SymTerm.evalVal, Option.some.injEq] at hvb; subst hvb
        rw [SymTerm.evalVal] at hva
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hva
        obtain ⟨_, _, _, _, hadd⟩ := hva
        obtain ⟨za, rfl, _, _⟩ := fn2_ibin_arith_evalVal_int (by decide) hadd
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
          Option.some.injEq] at hlt
        split_ifs at hlt <;> [exact Or.inr hlt.symm; exact Or.inl hlt.symm]
      rcases hvIn01 with rfl | rfl
      · exact hvIn
      · simp only [↓reduceIte, SymTerm.evalVal, Option.some.injEq] at hbr; subst hbr
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
          reduceCtorEq, Cmp.eval, ne_eq, not_true_eq_false, decide_false, Option.map_some,
          Option.some.injEq, Val.int.injEq] at hne
        omega
    have hInnerNoR : innerCond.noRounding = true := by
      have h := hCondNoR
      simp only [innerCond, SymTerm.noRounding, Fn2.rounds, Fn3.rounds, Bool.not_false, Bool.true_and,
        Bool.and_true, Bool.and_eq_true] at h ⊢
      exact h
    have hInnerNe : noExactCallVars innerCond = true := by
      have h := hCondNe
      simp only [innerCond, noExactCallVars, Bool.and_true, Bool.and_eq_true] at h ⊢
      exact h
    have hInShift : shiftVal S.shiftSites unspecified envS envHw M0 innerCond = some (.int 0) := by
      rw [shiftVal_of_noRounding hsh hInnerNoR hInnerNe]; exact hInner0
    have hInHw : innerCond.hwVal unspecified envHw M0 = some (.int 0) := by
      rw [hwVal_eq_evalVal _ _ _ _ hInnerNoR]; exact hInner0
    have hvECar : shiftVal S.shiftSites unspecified envS envHw M0 carTerm = some vE := by
      cases deadInit? with
      | none => exact hvE
      | some d =>
        dsimp only [accTerm] at hvE
        obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvE
        rw [hInShift, Option.some.injEq] at hcv; subst hcv
        simpa only [Val.int.injEq, zero_ne_one, ↓reduceIte] using hbr
    obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvECar
    have hkNoR' : kArg.noRounding = true := hkNoR
    have hkNe' : noExactCallVars kArg = true := hkNe
    rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
    rw [shiftVal_of_noRounding hsh hkNoR' hkNe'] at hvk
    cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
    rename_i tv kv
    simp only [Fn2.evalVal] at hf
    rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kv) rfl] at hf
    obtain ⟨hkv0, hkvN, hltTrips⟩ := hkLe kv hvk
    have hkv1 : 1 ≤ kv := rule_evalVal_cdivGuard_implies_pos hparams hint hagH hm1 hm2 hxEq hpX hrx hInner0 hvk
    set kNat : ℕ := kv.toNat
    have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
    have hk1Nat : 1 ≤ kNat := by omega
    have hkLeN : kNat ≤ N_max := by omega
    rw [← hkEq] at hf
    obtain ⟨oE, oH, W, S_m, vH, hHw0, hE, hH, hW0, hWnn, hWLm, hSnn, hoS, hSV, hErr⟩ :=
      hFold tv kNat hk1Nat hkLeN (fun j hj => hltTrips tv hvt j (by omega)) vE hf
    have hHwCar : carTerm.hwVal unspecified envHw M0 = some vH := by
      simp only [carTerm, SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt, hwVal_eq_evalVal _ _ _ _ hkNoR', hvk,
        Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval]
      rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kNat) rfl]
      exact hHw0
    have hWCar : weightSumVal S.shiftSites unspecified envS envHw envW0 M0 carTerm = some W := by
      have htS : shiftVal S.shiftSites unspecified envS envHw M0 tArg = some (.int tv) := by
        rw [shiftVal_of_noRounding hsh htNoR htNe]; exact hvt
      have hkS : shiftVal S.shiftSites unspecified envS envHw M0 kArg = some (.int kv) := by
        rw [shiftVal_of_noRounding hsh hkNoR hkNe]; exact hvk
      simp only [carTerm, weightSumVal, htS, hkS, Option.bind_eq_bind, Option.bind_some, ← hkEq, hW0]
    have hHw : accTerm.hwVal unspecified envHw M0 = some vH := by
      cases deadInit? with
      | none => exact hHwCar
      | some d =>
        simp only [accTerm, SymTerm.hwVal, hInHw, Option.bind_eq_bind, Option.bind_some,
          Val.int.injEq, zero_ne_one, ↓reduceIte]
        exact hHwCar
    have hW : weightSumVal S.shiftSites unspecified envS envHw envW0 M0 accTerm = some W := by
      cases deadInit? with
      | none => exact hWCar
      | some d =>
        simp only [accTerm, weightSumVal, hInShift, Option.bind_eq_bind, Option.bind_some,
          Val.int.injEq, zero_ne_one, ↓reduceIte]
        exact hWCar
    exact ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hWnn, hWLm, hSnn, hoS, hSV, hErr⟩
  refine ⟨Dy.nonneg_sound hκON, Dy.nonneg_sound hlamON, hV0', Dy.nonneg_sound hτON, Dy.nonneg_sound hLmON,
    fun vE hvE => ?_⟩
  obtain ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm, hS0, hoS, hSV, herr⟩ :=
    rule_avgMma_selpInitChain htc hsh hCondNoR hCondNe hV0' hPLo0' hPHi0' hPRel0' hPAbs0'
      hVRel0' hVAbs0' hVLe' hκF0 hlamF0 hτF0 hLmF0 hκP hCondAcc hd0 hds hMaxFin vE hvE
  refine ⟨oE, oH, W, S_m, vH, hHw, hE, hH, hW, hW0, hWLm.trans hLmFinLe, hS0, hoS, hSV, ?_⟩
  have hm1 := mul_le_mul_of_nonneg_right hκFinLe hS0
  have hm2 := mul_le_mul_of_nonneg_right hlamFinLe hW0
  linarith only [herr, hm1, hm2, hτFinLe]

/-- Convenience wrapper for `rule_shift_writeFamilyCall` when `tArg = .var .tid` under `ThreadIn S.ntid envHw`. -/
theorem rule_shift_writeFamilyCall_tid {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    (hntid : 0 < S.ntid)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {kArg iArg : SymTerm}
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {est : WriteDyEst}
    (hbody : ∀ tv kv : ℤ, 0 ≤ tv → tv < (S.ntid : ℤ) → ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftWriteHolds S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 est d.body) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est
      (.app3 (.familyReadOf d.group d.site d.part) (.var .tid) kArg iArg) := by
  refine rule_shift_writeFamilyCall hruns hshRuns hagS hagH hsh hd rfl rfl hkNoR hkNe hiNoR hiNe hiLen
    (tLo := 0) (tHi := (S.ntid : ℤ) - 1) (by omega) ?_ (fun tv kv h1 h2 isv his => hbody tv kv h1 (by omega) isv his)
  intro tv htv
  obtain ⟨t, htEq, ht0, ht1⟩ := hth
  simp only [SymTerm.evalVal, htEq, Option.some.injEq, Val.int.injEq] at htv
  omega

private theorem bitsOf_ity_read_of_lt (ty : ITy) {m : ℤ} (hm0 : 0 ≤ m) (hm1 : m < 2 ^ ty.width.bits) :
    bitsOf ty.width (ty.read m) = m.toNat := by
  have hmod : ty.read m % 2 ^ ty.width.bits = m := by
    unfold ITy.read
    split_ifs
    · unfold toSigned
      split_ifs
      · rw [Int.sub_emod_right, Int.emod_eq_of_lt hm0 hm1]
      · exact Int.emod_eq_of_lt hm0 hm1
    · exact Int.emod_eq_of_lt hm0 hm1
  simp [bitsOf, hmod]

private theorem regWidth_bits_eq {F : Spec.Numerics.FloatFormat} {g : Width}
    (hF : F.regWidth? = some g) :
    FloatBits.width F = g.bits ∧ F.ebits + F.mbits = g.bits - 1 := by
  unfold Spec.Numerics.FloatFormat.regWidth? at hF
  have hlt : 1 + F.ebits + F.mbits = g.bits := by
    split at hF <;> simp only [Option.some.injEq, reduceCtorEq] at hF <;> subst hF <;> simpa [Width.bits]
  exact ⟨hlt, by omega⟩

private theorem toBits_bounds {F : Spec.Numerics.FloatFormat} {g : Width}
    (hF : F.regWidth? = some g) {x : ExtReal ℝ} {z : ℤ}
    (h : FP.toBits F x = some z) : 0 ≤ z ∧ z < 2 ^ g.bits := by
  obtain ⟨hw, _⟩ := regWidth_bits_eq hF
  unfold FP.toBits at h
  rcases x with _ | (_ | y)
  · split_ifs at h with hi
    simp only [Option.some.injEq] at h; subst h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    unfold FP.negInf
    have hpow : (2 ^ F.ebits - 1) * 2 ^ F.mbits < 2 ^ (F.ebits + F.mbits) := by
      rw [pow_add]
      have hpos : 0 < 2 ^ F.ebits := Nat.pos_of_ne_zero (by positivity)
      have hmpos : 0 < 2 ^ F.mbits := Nat.pos_of_ne_zero (by positivity)
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hpos Nat.zero_lt_one) hmpos
    have h2 : 2 ^ (F.ebits + F.mbits) + (2 ^ F.ebits - 1) * 2 ^ F.mbits < 2 ^ g.bits := by
      have hgb : 2 ^ g.bits = 2 * 2 ^ (F.ebits + F.mbits) := by
        rw [← hw, FloatBits.width, show 1 + F.ebits + F.mbits = (F.ebits + F.mbits) + 1 by omega, pow_succ, mul_comm]
      omega
    exact_mod_cast h2
  · split_ifs at h with hi
    simp only [Option.some.injEq] at h; subst h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    unfold FP.posInf
    have hpow : (2 ^ F.ebits - 1) * 2 ^ F.mbits < 2 ^ (F.ebits + F.mbits) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) Nat.zero_lt_one) (by positivity)
    have hgb : 2 ^ (F.ebits + F.mbits) < 2 ^ g.bits :=
      Nat.pow_lt_pow_right (by omega) (by rw [← hw, FloatBits.width]; omega)
    exact_mod_cast lt_trans hpow hgb
  · dsimp only at h
    split_ifs at h with hd
    simp only [Option.some.injEq] at h; subst h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    exact_mod_cast lt_of_lt_of_eq (FloatBits.encode F y).isLt (congrArg (2 ^ ·) hw)

private theorem toBits_abs_lt_signMask {F : Spec.Numerics.FloatFormat} {g : Width}
    (hF : F.regWidth? = some g) {x y : ExtReal ℝ} {z : ℤ}
    (habs : FP.un .abs x = some y) (h : FP.toBits F y = some z) :
    0 ≤ z ∧ z < signMask g := by
  obtain ⟨_, hemb⟩ := regWidth_bits_eq hF
  have hsm : (signMask g : ℤ) = (2 ^ (F.ebits + F.mbits) : ℕ) := by
    simp only [signMask, hemb]; norm_cast
  unfold FP.un at habs
  rcases x with _ | (_ | r)
  · simp only [Option.some.injEq] at habs; subst habs
    unfold FP.toBits at h
    split_ifs at h with hi
    simp only [Option.some.injEq] at h; subst h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    rw [hsm]; unfold FP.posInf
    have hpow : (2 ^ F.ebits - 1) * 2 ^ F.mbits < 2 ^ (F.ebits + F.mbits) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) Nat.zero_lt_one) (by positivity)
    exact_mod_cast hpow
  · simp only [Option.some.injEq] at habs; subst habs
    unfold FP.toBits at h
    split_ifs at h with hi
    simp only [Option.some.injEq] at h; subst h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    rw [hsm]; unfold FP.posInf
    have hpow : (2 ^ F.ebits - 1) * 2 ^ F.mbits < 2 ^ (F.ebits + F.mbits) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) Nat.zero_lt_one) (by positivity)
    exact_mod_cast hpow
  · simp only [Option.some.injEq] at habs; subst habs
    unfold FP.toBits at h
    dsimp only at h
    split_ifs at h with hd
    simp only [Option.some.injEq] at h; subst h
    refine ⟨Int.natCast_nonneg _, ?_⟩
    rw [hsm]
    set c := FloatBits.encode F |r|
    by_cases hr0 : |r| = 0
    · have hc0 : c.toNat = 0 := by
        have hlt0 : (0 : ℝ) < (2 : ℝ) ^ F.emin := zpow_pos (by norm_num) _
        have henc : FloatBits.encode F (0 : ℝ) = BitVec.ofNat _ 0 := by
          simp [FloatBits.encode, hlt0]
        simp [c, hr0, henc]
      rw [hc0]; exact_mod_cast Nat.pos_of_ne_zero (by positivity : 2 ^ (F.ebits + F.mbits) ≠ 0)
    · have hrPos : (0 : ℝ) < |r| := lt_of_le_of_ne (abs_nonneg r) (Ne.symm hr0)
      by_contra hge
      have hgeN : 2 ^ (F.ebits + F.mbits) ≤ c.toNat := by exact_mod_cast not_lt.mp hge
      have hlt2 : c.toNat < 2 * 2 ^ (F.ebits + F.mbits) := by
        have hlt : c.toNat < 2 ^ (1 + F.ebits + F.mbits) := c.isLt
        rw [show 1 + F.ebits + F.mbits = (F.ebits + F.mbits) + 1 by omega, pow_succ, mul_comm] at hlt
        exact hlt
      have hdiv : c.toNat / 2 ^ (F.mbits + F.ebits) = 1 := by
        rw [Nat.add_comm F.mbits F.ebits]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      unfold FloatBits.decode at hd
      simp only [hdiv, decide_true, ↓reduceIte] at hd
      split_ifs at hd with hnf he0
      · simp only [Option.some.injEq] at hd
        have hle0 : (-1 : ℝ) * (c.toNat % 2 ^ F.mbits : ℕ) * (2 : ℝ) ^ (F.emin - F.mbits) ≤ 0 := by
          have h1 : (0 : ℝ) ≤ (c.toNat % 2 ^ F.mbits : ℕ) := Nat.cast_nonneg _
          have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (F.emin - F.mbits) := by positivity
          nlinarith
        linarith
      · simp only [Option.some.injEq] at hd
        have hle0 : (-1 : ℝ) * ((2 : ℝ) ^ F.mbits + (c.toNat % 2 ^ F.mbits : ℕ)) *
            (2 : ℝ) ^ (((c.toNat / 2 ^ F.mbits % 2 ^ F.ebits : ℕ) : ℤ) - F.bias - F.mbits) ≤ 0 := by
          have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ F.mbits + (c.toNat % 2 ^ F.mbits : ℕ) := by positivity
          have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (((c.toNat / 2 ^ F.mbits % 2 ^ F.ebits : ℕ) : ℤ) - F.bias - F.mbits) := by positivity
          nlinarith
        linarith

private theorem laneLogic_and_bits_le {g : Width} {a r : Val ℝ} {m z : ℤ}
    (hm0 : 0 ≤ m) (hm1 : m < 2 ^ g.bits)
    (h : laneLogic .and g a (.int m) = some r) (hb : r.bits? g = some z) :
    0 ≤ z % 2 ^ g.bits ∧ z % 2 ^ g.bits ≤ m := by
  cases a with
  | int x =>
    simp only [laneLogic, IBin.eval, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [Val.bits?, Option.some.injEq] at hb; subst hb
    have hbm : bitsOf g m = m.toNat := by simp [bitsOf, Int.emod_eq_of_lt hm0 hm1]
    have hle : (bitsOf g x &&& bitsOf g m) ≤ m.toNat := by rw [hbm]; exact Nat.and_le_right
    have hlt : ((bitsOf g x &&& bitsOf g m : ℕ) : ℤ) < 2 ^ g.bits := by omega
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
    omega
  | num f x =>
    simp only [laneLogic, floatMask, Int.emod_eq_of_lt hm0 hm1] at h
    by_cases h1 : m = 2 ^ g.bits - 1
    · simp only [if_pos h1, Option.some.injEq] at h; subst h
      simp only [Val.bits?] at hb
      split_ifs at hb with hfg
      have ⟨hz0, hz1⟩ := toBits_bounds hfg hb
      rw [Int.emod_eq_of_lt hz0 hz1]; omega
    · rw [if_neg h1] at h
      by_cases h2 : m = 0
      · simp only [if_pos h2, Option.some.injEq] at h; subst h
        simp only [Val.bits?, Option.some.injEq] at hb; subst hb
        simp [h2]
      · rw [if_neg h2] at h
        by_cases h3 : m = signMask g
        · simp only [if_pos h3, Option.some.injEq] at h; subst h
          simp only [Val.bits?, Option.some.injEq] at hb; subst hb
          have hs0 : (0 : ℤ) ≤ signMask g := by unfold signMask; positivity
          have hs1 : signMask g < 2 ^ g.bits := by
            unfold signMask; cases g <;> norm_num [Width.bits]
          split_ifs
          · rw [Int.emod_eq_of_lt hs0 hs1]; omega
          · simp; omega
        · rw [if_neg h3] at h
          by_cases h4 : m = signMask g - 1
          · simp only [if_pos h4, Option.map_eq_some_iff] at h
            obtain ⟨y, hy, rfl⟩ := h
            simp only [Val.bits?] at hb
            split_ifs at hb with hfg
            have ⟨hz0, hz1⟩ := toBits_abs_lt_signMask hfg hy hb
            have hs1 : signMask g < 2 ^ g.bits := by
              unfold signMask; cases g <;> norm_num [Width.bits]
            rw [Int.emod_eq_of_lt hz0 (lt_trans hz1 hs1)]; omega
          · rw [if_neg h4] at h
            by_cases h5 : m % 2 ^ f.mbits = 0
            · simp only [if_pos h5, Option.map_eq_some_iff] at h
              obtain ⟨y, _, rfl⟩ := h
              simp only [Val.bits?, Option.some.injEq] at hb; subst hb
              have hle : (signExpBits f y &&& m.toNat) ≤ m.toNat := Nat.and_le_right
              have hlt : ((signExpBits f y &&& m.toNat : ℕ) : ℤ) < 2 ^ g.bits := by omega
              rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]; omega
            · simp only [if_neg h5] at h; cases h
  | pair _ _ => simp [laneLogic] at h

private theorem laneLogic_and_int_le {g : Width} {a : Val ℝ} {m z : ℤ}
    (hm0 : 0 ≤ m) (hm1 : m < 2 ^ g.bits)
    (h : laneLogic .and g a (.int m) = some (.int z)) : 0 ≤ z ∧ z ≤ m := by
  have hb := laneLogic_and_bits_le hm0 hm1 h rfl
  have hzLt : 0 ≤ z ∧ z < 2 ^ g.bits := by
    cases a with
    | int x =>
      simp only [laneLogic, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h; subst h
      have hpos : (0 : ℤ) < 2 ^ g.bits := by positivity
      exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    | num f x =>
      simp only [laneLogic, floatMask, Int.emod_eq_of_lt hm0 hm1] at h
      by_cases h1 : m = 2 ^ g.bits - 1
      · simp [h1] at h
      · rw [if_neg h1] at h
        by_cases h2 : m = 0
        · simp only [if_pos h2, Option.some.injEq, Val.int.injEq] at h; subst h; exact ⟨le_rfl, by positivity⟩
        · rw [if_neg h2] at h
          by_cases h3 : m = signMask g
          · simp only [if_pos h3, Option.some.injEq, Val.int.injEq] at h; subst h
            have hs0 : (0 : ℤ) ≤ signMask g := by unfold signMask; positivity
            have hs1 : signMask g < 2 ^ g.bits := by unfold signMask; cases g <;> norm_num [Width.bits]
            split_ifs <;> omega
          · rw [if_neg h3] at h
            by_cases h4 : m = signMask g - 1
            · simp only [if_pos h4, Option.map_eq_some_iff] at h; obtain ⟨_, _, hc⟩ := h; cases hc
            · rw [if_neg h4] at h
              by_cases h5 : m % 2 ^ f.mbits = 0
              · simp only [if_pos h5, Option.map_eq_some_iff] at h
                obtain ⟨y, _, hy⟩ := h; injection hy with hy; subst hy
                have hle : (signExpBits f y &&& m.toNat) ≤ m.toNat := Nat.and_le_right
                omega
              · simp only [if_neg h5] at h; cases h
    | pair _ _ => simp [laneLogic] at h
  rwa [Int.emod_eq_of_lt hzLt.1 hzLt.2] at hb

private theorem list_mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ys.length = xs.length ∧ ∀ (i : ℕ) (hi : i < xs.length) (hi' : i < ys.length), f xs[i] = some ys[i]
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ hi _ => by cases hi⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨hlen, hget⟩ := list_mapM_getElem hys'
    refine ⟨by simp [hlen], fun i hi hi' => ?_⟩
    cases i with
    | zero => simpa using hy
    | succ k => simpa using hget k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem ofLanes_nil_none {g : Width} :
    ∀ (fuel : ℕ) (w : Width), Val.ofLanes (𝕜 := ℝ) g fuel w [] = none
  | 0, _ => rfl
  | fuel + 1, w => by
    simp only [Val.ofLanes, List.length_nil, Nat.zero_div, List.take_nil, List.drop_nil, bind, Option.bind_eq_bind]
    cases w.half? with
    | none => rfl
    | some hwd => simp [ofLanes_nil_none fuel hwd]

private theorem ofLanes_int_le {g : Width} :
    ∀ (fuel : ℕ) (w : Width) (rs : List (Val ℝ)) (m z : ℤ),
      0 ≤ m → m < 2 ^ w.bits →
      rs.length = w.bits / g.bits →
      (∀ (i : ℕ) (hi : i < rs.length) (zi : ℤ), rs[i] = .int zi →
        0 ≤ zi ∧ zi ≤ m / 2 ^ (i * g.bits) % 2 ^ g.bits) →
      Val.ofLanes g fuel w rs = some (.int z) →
      0 ≤ z ∧ z ≤ m
  | fuel, w, [v], m, z, hm0, hm1, hlen, hbd, h => by
    simp only [Val.ofLanes] at h
    split_ifs at h with hwg
    · subst hwg; simp only [Option.some.injEq] at h; subst h
      have h0 := hbd 0 (by simp) z rfl
      simp only [zero_mul, pow_zero, Int.ediv_one, Int.emod_eq_of_lt hm0 hm1] at h0
      exact h0
  | 0, w, [], _, _, _, _, _, _, h => by simp [Val.ofLanes] at h
  | 0, w, _ :: _ :: _, _, _, _, _, _, _, h => by simp [Val.ofLanes] at h
  | fuel + 1, w, [], _, _, _, _, _, _, h => by rw [ofLanes_nil_none] at h; cases h
  | fuel + 1, w, a :: b :: rest, m, z, hm0, hm1, hlen, hbd, h => by
    simp only [Val.ofLanes, bind, Option.bind_eq_some_iff] at h
    obtain ⟨hwd, hh, vlo, hlo, vhi, hhi, hrest⟩ := h
    have hwBits : w.bits = 2 * hwd.bits := by
      cases w <;> cases hwd <;> simp [Width.half?, Width.bits] at hh ⊢
    have hdiv2 : (w.bits / g.bits) / 2 = hwd.bits / g.bits ∧
        (w.bits / g.bits) - (w.bits / g.bits) / 2 = hwd.bits / g.bits ∧
        (hwd.bits / g.bits) * g.bits = hwd.bits := by
      cases w <;> cases hwd <;> cases g <;> simp [Width.half?, Width.bits] at hh hlen ⊢ <;> omega
    set rs := a :: b :: rest
    set n := rs.length / 2
    have hn : n = hwd.bits / g.bits := by rw [show n = rs.length / 2 from rfl, hlen]; exact hdiv2.1
    cases vlo with
    | int zlo =>
      cases vhi with
      | int zhi =>
        simp only [pure, Option.pure_def, Option.some.injEq, Val.int.injEq] at hrest; subst hrest
        have hpowH : (0 : ℤ) < 2 ^ hwd.bits := by positivity
        have hloM0 : 0 ≤ m % 2 ^ hwd.bits := Int.emod_nonneg _ hpowH.ne'
        have hloM1 : m % 2 ^ hwd.bits < 2 ^ hwd.bits := Int.emod_lt_of_pos _ hpowH
        have hhiM0 : 0 ≤ m / 2 ^ hwd.bits := Int.ediv_nonneg hm0 hpowH.le
        have hhiM1 : m / 2 ^ hwd.bits < 2 ^ hwd.bits := by
          rw [Int.ediv_lt_iff_lt_mul hpowH]
          have hsq : (2 : ℤ) ^ hwd.bits * 2 ^ hwd.bits = 2 ^ w.bits := by
            rw [← pow_add, ← two_mul, ← hwBits]
          omega
        have hTakeLen : (rs.take n).length = hwd.bits / g.bits := by
          rw [List.length_take, hn, hlen]; omega
        have hDropLen : (rs.drop n).length = hwd.bits / g.bits := by
          rw [List.length_drop, hn, hlen]; omega
        have hloB := ofLanes_int_le fuel hwd (rs.take n) (m % 2 ^ hwd.bits) zlo hloM0 hloM1 hTakeLen
          (fun i hi zi hzi => by
            have hiRs : i < rs.length := by omega
            have hget : rs[i] = .int zi := by simpa [List.getElem_take] using hzi
            have hb := hbd i hiRs zi hget
            have hmodEq : (m % 2 ^ hwd.bits) / 2 ^ (i * g.bits) % 2 ^ g.bits =
                m / 2 ^ (i * g.bits) % 2 ^ g.bits := by
              have hle : i * g.bits + g.bits ≤ hwd.bits := by
                have hiN : i + 1 ≤ hwd.bits / g.bits := by omega
                have := Nat.mul_le_mul_right g.bits hiN
                rw [Nat.add_mul, Nat.one_mul, hdiv2.2.2] at this; exact this
              set k := hwd.bits - (i * g.bits + g.bits)
              have hsplit : (2 : ℤ) ^ hwd.bits = (2 ^ (i * g.bits) * 2 ^ g.bits) * 2 ^ k := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              have hq : m = (m / 2 ^ hwd.bits) * 2 ^ hwd.bits + m % 2 ^ hwd.bits := by
                have := Int.emod_add_mul_ediv m (2 ^ hwd.bits); linarith
              have h1 : m / 2 ^ (i * g.bits) =
                  (m / 2 ^ hwd.bits) * (2 ^ g.bits * 2 ^ k) + (m % 2 ^ hwd.bits) / 2 ^ (i * g.bits) := by
                conv_lhs => rw [hq]
                have hr : (m / 2 ^ hwd.bits) * 2 ^ hwd.bits + m % 2 ^ hwd.bits =
                    m % 2 ^ hwd.bits + ((m / 2 ^ hwd.bits) * (2 ^ g.bits * 2 ^ k)) * 2 ^ (i * g.bits) := by
                  rw [hsplit]; ring
                rw [hr, Int.add_mul_ediv_right _ _ (by positivity)]; ring
              rw [h1, show (m / 2 ^ hwd.bits) * (2 ^ g.bits * 2 ^ k) =
                  ((m / 2 ^ hwd.bits) * 2 ^ k) * 2 ^ g.bits by ring, Int.mul_add_emod_self_right]
            rw [hmodEq]; exact hb) hlo
        have hhiB := ofLanes_int_le fuel hwd (rs.drop n) (m / 2 ^ hwd.bits) zhi hhiM0 hhiM1 hDropLen
          (fun j hj zi hzi => by
            have hjRs : n + j < rs.length := by omega
            have hget : rs[n + j] = .int zi := by simpa [List.getElem_drop] using hzi
            have hb := hbd (n + j) hjRs zi hget
            have hdivEq : (m / 2 ^ hwd.bits) / 2 ^ (j * g.bits) = m / 2 ^ ((n + j) * g.bits) := by
              rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]
              congr 2; rw [Nat.add_mul, hn, hdiv2.2.2]
            rw [hdivEq]; exact hb) hhi
        rw [Int.emod_eq_of_lt hloB.1 (lt_of_le_of_lt hloB.2 hloM1),
            Int.emod_eq_of_lt hhiB.1 (lt_of_le_of_lt hhiB.2 hhiM1)]
        have hmDecomp : m % 2 ^ hwd.bits + m / 2 ^ hwd.bits * 2 ^ hwd.bits = m := by
          have := Int.emod_add_mul_ediv m (2 ^ hwd.bits); linarith
        constructor
        · have : 0 ≤ zhi * 2 ^ hwd.bits := mul_nonneg hhiB.1 hpowH.le; omega
        · have : zhi * 2 ^ hwd.bits ≤ (m / 2 ^ hwd.bits) * 2 ^ hwd.bits :=
            mul_le_mul_of_nonneg_right hhiB.2 hpowH.le
          omega
      | _ => simp [pure] at hrest
    | _ => simp [pure] at hrest

private theorem evalVal_ibin_and_const_bound_fwd {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {ty : ITy} {tInner : SymTerm} {m tv : ℤ}
    (hm0 : 0 ≤ m) (hmW : m < 2 ^ ty.width.bits)
    (htv : (SymTerm.app2 (.ibin .and ty) tInner (.const m)).evalVal env M0 = some (.int tv)) :
    0 ≤ tv ∧ tv ≤ m := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at htv
  obtain ⟨va, _, vc, hvc, hf⟩ := htv
  simp only [Option.some.injEq] at hvc; subst hvc
  have hAndRes : ∀ (x : ℤ),
      ((bitsOf ty.width (ty.read x) &&& bitsOf ty.width (ty.read m) : ℕ) : ℤ) % 2 ^ ty.width.bits = tv →
      0 ≤ tv ∧ tv ≤ m := by
    intro x heq; subst heq
    rw [bitsOf_ity_read_of_lt ty hm0 hmW]
    have hle : (bitsOf ty.width (ty.read x) &&& m.toNat) ≤ m.toNat := Nat.and_le_right
    have hlt : ((bitsOf ty.width (ty.read x) &&& m.toNat : ℕ) : ℤ) < 2 ^ ty.width.bits := by omega
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
    omega
  have hScratch : ∀ (u : Val ℝ),
      Scratch.run (.ibin .and ty (⟨0⟩ : Reg (.bits ty.width)) (Scratch.r 1) (Scratch.r 2)) (.bits ty.width) 0 [u, .int m] = some (.int tv) →
      0 ≤ tv ∧ tv ≤ m := by
    intro u hs
    simp only [Scratch.run, exec, show (IBin.and ≠ IBin.or) by decide, ↓reduceIte] at hs
    set th : Thread ℝ := Scratch.thread [u, .int m]
    have hCore : ∀ (a b : Val ℝ), b = .int m →
        ∀ (th' : Thread ℝ) (sh' : CTAShared ℝ),
        withIntOr th (Scratch.r 1 : Operand (.bits ty.width))
          (withSome (laneBin .and ty.width a b) "integer operand holds a float without exact bits"
            fun r => .next (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)
          (fun x => withIntOr th (Scratch.r 2 : Operand (.bits ty.width))
            (withSome (laneBin .and ty.width a b) "integer operand holds a float without exact bits"
              fun r => .next (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)
            (fun y => withSome (IBin.and.eval ty (ty.read x) (ty.read y)) "integer division by zero or overflow"
              fun r => .next (th.setInt (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)) = .next th' sh' →
        th'.regs.get (⟨0⟩ : Reg (.bits ty.width)) = .int tv →
        0 ≤ tv ∧ tv ≤ m := by
      intro a b hb th' sh' h hget; subst hb
      have heval2 : th.eval (Scratch.r 2 : Operand (.bits ty.width)) = .int m := by
        cases ty.width <;> rfl
      have hLane : ∀ (r : Val ℝ), laneBin .and ty.width a (.int m) = some r →
          (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next.regs.get (⟨0⟩ : Reg (.bits ty.width)) = .int tv →
          0 ≤ tv ∧ tv ≤ m := by
        intro r hlb hgetL
        have hrEq : r = .int tv := by
          have : (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next.regs.get (⟨0⟩ : Reg (.bits ty.width)) = r := by
            cases ty.width <;> simp [Thread.set, Thread.next, RegFile.set, RegFile.get, upd]
          rw [this] at hgetL; exact hgetL
        subst hrEq
        simp only [laneBin, bind, Option.bind_eq_some_iff] at hlb
        obtain ⟨g, _, ls, hls, ms, hms, rs, hrs, hof⟩ := hlb
        obtain ⟨hrsLen, hrsGet⟩ := list_mapM_getElem hrs
        have hmsSpec : ms.length = ty.width.bits / g.bits ∧
            ∀ (i : ℕ) (hi : i < ms.length), ms[i] = .int (m / 2 ^ (i * g.bits) % 2 ^ g.bits) := by
          by_cases hwg : ty.width = g
          · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hms; subst hms
            refine ⟨by simp; cases ty.width <;> decide, fun i hi => ?_⟩
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp [Int.emod_eq_of_lt hm0 hmW]
          · simp only [Val.lanes, hwg, ↓reduceIte] at hms
            by_cases hle : g.bits ≤ ty.width.bits
            · simp only [hle, ↓reduceIte, Option.some.injEq] at hms; subst hms
              exact ⟨by simp, fun i hi => by simp⟩
            · simp [hle] at hms
        have hlsLen : ls.length = ty.width.bits / g.bits := by
          have haux : ∀ (w : Width) (v : Val ℝ) (l : List (Val ℝ)),
              v.lanes g w = some l → l.length = w.bits / g.bits := by
            intro w v
            induction v generalizing w with
            | int _ =>
              intro l hl; by_cases hwg : w = g
              · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl; simp; cases w <;> decide
              · simp only [Val.lanes, hwg, ↓reduceIte] at hl
                by_cases hle : g.bits ≤ w.bits
                · simp only [hle, ↓reduceIte, Option.some.injEq] at hl; subst hl; simp
                · simp [hle] at hl
            | num _ _ =>
              intro l hl; by_cases hwg : w = g
              · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl; simp; cases w <;> decide
              · simp [Val.lanes, hwg] at hl
            | pair lo hi ih1 ih2 =>
              intro l hl; by_cases hwg : w = g
              · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl; simp; cases w <;> decide
              · simp only [Val.lanes, hwg, ↓reduceIte, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl
                obtain ⟨hwd, hh, l1, hl1, l2, hl2, rfl⟩ := hl
                rw [List.length_append, ih1 _ _ hl1, ih2 _ _ hl2]
                cases w <;> cases hwd <;> cases g <;> simp [Width.half?, Width.bits] at hh hwg ⊢
          exact haux ty.width a ls hls
        have hzipLen : (ls.zip ms).length = ty.width.bits / g.bits := by
          rw [List.length_zip, hlsLen, hmsSpec.1, min_self]
        refine ofLanes_int_le 4 ty.width rs m tv hm0 hmW (hrsLen.trans hzipLen) (fun i hi zi hzi => ?_) hof
        have hiZ : i < (ls.zip ms).length := by omega
        have hiM : i < ms.length := by omega
        have hg := hrsGet i hiZ hi
        rw [hzi] at hg
        simp only [List.getElem_zip, hmsSpec.2 i hiM] at hg
        have hgPos : (0 : ℤ) < 2 ^ g.bits := by positivity
        exact laneLogic_and_int_le (Int.emod_nonneg _ hgPos.ne') (Int.emod_lt_of_pos _ hgPos) hg
      simp only [withIntOr, withSome] at h
      cases hav : (th.eval (Scratch.r 1 : Operand (.bits ty.width))).bits? ty.width with
      | none =>
        rw [hav] at h; dsimp only at h
        cases hlb : laneBin .and ty.width a (.int m) with
        | none => rw [hlb] at h; cases h
        | some r =>
          rw [hlb] at h; injection h with hth _; subst hth
          exact hLane r hlb hget
      | some xa =>
        rw [hav, heval2] at h; dsimp only [Val.bits?, IBin.eval] at h
        injection h with hth _; subst hth
        have hset : (th.setInt (⟨0⟩ : Reg (.bits ty.width))
            (bitsOf ty.width (ty.read xa) &&& bitsOf ty.width (ty.read m) : ℕ)).next.regs.get
            (⟨0⟩ : Reg (.bits ty.width)) =
            .int (((bitsOf ty.width (ty.read xa) &&& bitsOf ty.width (ty.read m) : ℕ) : ℤ) % 2 ^ ty.width.bits) := by
          cases ty.width <;> simp [Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get, upd]
        rw [hset, Val.int.injEq] at hget
        exact hAndRes xa hget
    have heval2 : th.eval (Scratch.r 2 : Operand (.bits ty.width)) = .int m := by
      cases ty.width <;> rfl
    cases h1 : th.eval (Scratch.r 1 : Operand (.bits ty.width)) <;>
      · rw [h1, heval2] at hs; dsimp only at hs
        split at hs
        · simp only [Option.some.injEq] at hs
          exact hCore _ _ rfl _ _ ‹_› hs
        · cases hs
  cases va with
  | int x =>
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
      Option.map_some, Option.some.injEq, Val.int.injEq] at hf
    exact hAndRes x hf
  | num f x => exact hScratch _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)
  | pair l h => exact hScratch _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)

/-- Convenience wrapper for `rule_shift_writeFamilyCall` when `tArg = and(tInner, m)` with
`0 ≤ m < S.ntid` and `m < 2^ty.width.bits` (e.g. swizzled cross-thread smem read `FAM(0,2557,0)`). -/
theorem rule_shift_writeFamilyCall_andMask {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {ty : ITy} {tInner kArg iArg : SymTerm} {m : ℤ}
    (hm0 : 0 ≤ m) (hmLt : m < (S.ntid : ℤ)) (hmW : m < 2 ^ ty.width.bits)
    (htNoR : tInner.noRounding = true) (htNe : noExactCallVars tInner = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {est : WriteDyEst}
    (hbody : ∀ tv kv : ℤ, 0 ≤ tv → tv < (S.ntid : ℤ) → ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftWriteHolds S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 est d.body) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est
      (.app3 (.familyReadOf d.group d.site d.part) (.app2 (.ibin .and ty) tInner (.const m)) kArg iArg) := by
  have htArgNoR : (SymTerm.app2 (.ibin .and ty) tInner (.const m)).noRounding = true := by
    simp [SymTerm.noRounding, Fn2.rounds, htNoR]
  have htArgNe : noExactCallVars (.app2 (.ibin .and ty) tInner (.const m)) = true := by
    simp [noExactCallVars, htNe]
  refine rule_shift_writeFamilyCall hruns hshRuns hagS hagH hsh hd htArgNoR htArgNe hkNoR hkNe hiNoR hiNe hiLen
    (tLo := 0) (tHi := (S.ntid : ℤ) - 1) (by omega) ?_ (fun tv kv h1 h2 isv his => hbody tv kv h1 (by omega) isv his)
  intro tv htv
  have hb := evalVal_ibin_and_const_bound_fwd hm0 hmW htv
  omega

private theorem ofLanes_bits_le {g : Width} :
    ∀ (fuel : ℕ) (w : Width) (rs : List (Val ℝ)) (m z : ℤ) (v : Val ℝ),
      0 ≤ m → m < 2 ^ w.bits →
      rs.length = w.bits / g.bits →
      (∀ (i : ℕ) (hi : i < rs.length) (zi : ℤ), rs[i].bits? g = some zi →
        0 ≤ zi % 2 ^ g.bits ∧ zi % 2 ^ g.bits ≤ m / 2 ^ (i * g.bits) % 2 ^ g.bits) →
      Val.ofLanes g fuel w rs = some v →
      v.bits? w = some z →
      0 ≤ z % 2 ^ w.bits ∧ z % 2 ^ w.bits ≤ m
  | fuel, w, [v0], m, z, v, hm0, hm1, hlen, hbd, h, hb => by
    simp only [Val.ofLanes] at h
    split_ifs at h with hwg
    · subst hwg; simp only [Option.some.injEq] at h; subst h
      have h0 := hbd 0 (by simp) z hb
      simp only [zero_mul, pow_zero, Int.ediv_one, Int.emod_eq_of_lt hm0 hm1] at h0
      exact h0
  | 0, w, [], _, _, _, _, _, _, _, h, _ => by simp [Val.ofLanes] at h
  | 0, w, _ :: _ :: _, _, _, _, _, _, _, _, h, _ => by simp [Val.ofLanes] at h
  | fuel + 1, w, [], _, _, _, _, _, _, _, h, _ => by rw [ofLanes_nil_none] at h; cases h
  | fuel + 1, w, a :: b :: rest, m, z, v, hm0, hm1, hlen, hbd, h, hb => by
    simp only [Val.ofLanes, bind, Option.bind_eq_some_iff] at h
    obtain ⟨hwd, hh, vlo, hlo, vhi, hhi, hrest⟩ := h
    have hwBits : w.bits = 2 * hwd.bits := by
      cases w <;> cases hwd <;> simp [Width.half?, Width.bits] at hh ⊢
    have hdiv2 : (w.bits / g.bits) / 2 = hwd.bits / g.bits ∧
        (w.bits / g.bits) - (w.bits / g.bits) / 2 = hwd.bits / g.bits ∧
        (hwd.bits / g.bits) * g.bits = hwd.bits := by
      cases w <;> cases hwd <;> cases g <;> simp [Width.half?, Width.bits] at hh hlen ⊢ <;> omega
    set rs := a :: b :: rest
    set n := rs.length / 2
    have hn : n = hwd.bits / g.bits := by rw [show n = rs.length / 2 from rfl, hlen]; exact hdiv2.1
    have hpowH : (0 : ℤ) < 2 ^ hwd.bits := by positivity
    have hloM0 : 0 ≤ m % 2 ^ hwd.bits := Int.emod_nonneg _ hpowH.ne'
    have hloM1 : m % 2 ^ hwd.bits < 2 ^ hwd.bits := Int.emod_lt_of_pos _ hpowH
    have hhiM0 : 0 ≤ m / 2 ^ hwd.bits := Int.ediv_nonneg hm0 hpowH.le
    have hhiM1 : m / 2 ^ hwd.bits < 2 ^ hwd.bits := by
      rw [Int.ediv_lt_iff_lt_mul hpowH]
      have hsq : (2 : ℤ) ^ hwd.bits * 2 ^ hwd.bits = 2 ^ w.bits := by
        rw [← pow_add, ← two_mul, ← hwBits]
      omega
    have hTakeLen : (rs.take n).length = hwd.bits / g.bits := by
      rw [List.length_take, hn, hlen]; omega
    have hDropLen : (rs.drop n).length = hwd.bits / g.bits := by
      rw [List.length_drop, hn, hlen]; omega
    have hCombine : ∀ zlo zhi : ℤ, vlo.bits? hwd = some zlo → vhi.bits? hwd = some zhi →
        z = zlo % 2 ^ hwd.bits + zhi % 2 ^ hwd.bits * 2 ^ hwd.bits →
        0 ≤ z % 2 ^ w.bits ∧ z % 2 ^ w.bits ≤ m := by
      intro zlo zhi hblo hbhi hzEq
      have hloB := ofLanes_bits_le fuel hwd (rs.take n) (m % 2 ^ hwd.bits) zlo vlo hloM0 hloM1 hTakeLen
        (fun i hi zi hzi => by
          have hiRs : i < rs.length := by omega
          have hget : rs[i].bits? g = some zi := by simpa [List.getElem_take] using hzi
          have hbdI := hbd i hiRs zi hget
          have hmodEq : (m % 2 ^ hwd.bits) / 2 ^ (i * g.bits) % 2 ^ g.bits =
              m / 2 ^ (i * g.bits) % 2 ^ g.bits := by
            have hle : i * g.bits + g.bits ≤ hwd.bits := by
              have hiN : i + 1 ≤ hwd.bits / g.bits := by omega
              have := Nat.mul_le_mul_right g.bits hiN
              rw [Nat.add_mul, Nat.one_mul, hdiv2.2.2] at this; exact this
            set k := hwd.bits - (i * g.bits + g.bits)
            have hsplit : (2 : ℤ) ^ hwd.bits = (2 ^ (i * g.bits) * 2 ^ g.bits) * 2 ^ k := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hq : m = (m / 2 ^ hwd.bits) * 2 ^ hwd.bits + m % 2 ^ hwd.bits := by
              have := Int.emod_add_mul_ediv m (2 ^ hwd.bits); linarith
            have h1 : m / 2 ^ (i * g.bits) =
                (m / 2 ^ hwd.bits) * (2 ^ g.bits * 2 ^ k) + (m % 2 ^ hwd.bits) / 2 ^ (i * g.bits) := by
              conv_lhs => rw [hq]
              have hr : (m / 2 ^ hwd.bits) * 2 ^ hwd.bits + m % 2 ^ hwd.bits =
                  m % 2 ^ hwd.bits + ((m / 2 ^ hwd.bits) * (2 ^ g.bits * 2 ^ k)) * 2 ^ (i * g.bits) := by
                rw [hsplit]; ring
              rw [hr, Int.add_mul_ediv_right _ _ (by positivity)]; ring
            rw [h1, show (m / 2 ^ hwd.bits) * (2 ^ g.bits * 2 ^ k) =
                ((m / 2 ^ hwd.bits) * 2 ^ k) * 2 ^ g.bits by ring, Int.mul_add_emod_self_right]
          rw [hmodEq]; exact hbdI) hlo hblo
      have hhiB := ofLanes_bits_le fuel hwd (rs.drop n) (m / 2 ^ hwd.bits) zhi vhi hhiM0 hhiM1 hDropLen
        (fun j hj zi hzi => by
          have hjRs : n + j < rs.length := by omega
          have hget : rs[n + j].bits? g = some zi := by simpa [List.getElem_drop] using hzi
          have hbdJ := hbd (n + j) hjRs zi hget
          have hdivEq : (m / 2 ^ hwd.bits) / 2 ^ (j * g.bits) = m / 2 ^ ((n + j) * g.bits) := by
            rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]
            congr 2; rw [Nat.add_mul, hn, hdiv2.2.2]
          rw [hdivEq]; exact hbdJ) hhi hbhi
      have hmDecomp : m % 2 ^ hwd.bits + m / 2 ^ hwd.bits * 2 ^ hwd.bits = m := by
        have := Int.emod_add_mul_ediv m (2 ^ hwd.bits); linarith
      have hz0 : 0 ≤ z := by
        rw [hzEq]; have : 0 ≤ zhi % 2 ^ hwd.bits * 2 ^ hwd.bits := mul_nonneg hhiB.1 hpowH.le; omega
      have hzm : z ≤ m := by
        rw [hzEq]
        have : zhi % 2 ^ hwd.bits * 2 ^ hwd.bits ≤ (m / 2 ^ hwd.bits) * 2 ^ hwd.bits :=
          mul_le_mul_of_nonneg_right hhiB.2 hpowH.le
        omega
      rw [Int.emod_eq_of_lt hz0 (lt_of_le_of_lt hzm hm1)]
      exact ⟨hz0, hzm⟩
    have hPairCase : v = .pair vlo vhi → 0 ≤ z % 2 ^ w.bits ∧ z % 2 ^ w.bits ≤ m := by
      intro hvEq; subst hvEq
      simp only [Val.bits?, hh, bind, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        pure, Option.pure_def, Option.some.injEq] at hb
      obtain ⟨zlo, hblo, zhi, hbhi, rfl⟩ := hb
      exact hCombine zlo zhi hblo hbhi rfl
    cases vlo with
    | int zlo =>
      cases vhi with
      | int zhi =>
        simp only [pure, Option.pure_def, Option.some.injEq] at hrest; subst hrest
        simp only [Val.bits?, Option.some.injEq] at hb; subst hb
        exact hCombine zlo zhi rfl rfl rfl
      | num _ _ => simp only [pure, Option.pure_def, Option.some.injEq] at hrest; exact hPairCase hrest.symm
      | pair _ _ => simp only [pure, Option.pure_def, Option.some.injEq] at hrest; exact hPairCase hrest.symm
    | num _ _ => simp only [pure, Option.pure_def, Option.some.injEq] at hrest; exact hPairCase hrest.symm
    | pair _ _ => simp only [pure, Option.pure_def, Option.some.injEq] at hrest; exact hPairCase hrest.symm

private theorem evalVal_ibin_and_const_bits_bound_fwd {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {ty : ITy} {tInner : SymTerm} {m z : ℤ} {v : Val ℝ}
    (hm0 : 0 ≤ m) (hmW : m < 2 ^ ty.width.bits)
    (htv : (SymTerm.app2 (.ibin .and ty) tInner (.const m)).evalVal env M0 = some v)
    (hb : v.bits? ty.width = some z) :
    0 ≤ z % 2 ^ ty.width.bits ∧ z % 2 ^ ty.width.bits ≤ m := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at htv
  obtain ⟨va, _, vc, hvc, hf⟩ := htv
  simp only [Option.some.injEq] at hvc; subst hvc
  have hAndRes : ∀ (x : ℤ),
      ((bitsOf ty.width (ty.read x) &&& bitsOf ty.width (ty.read m) : ℕ) : ℤ) % 2 ^ ty.width.bits = z →
      0 ≤ z % 2 ^ ty.width.bits ∧ z % 2 ^ ty.width.bits ≤ m := by
    intro x heq; subst heq
    rw [bitsOf_ity_read_of_lt ty hm0 hmW]
    have hle : (bitsOf ty.width (ty.read x) &&& m.toNat) ≤ m.toNat := Nat.and_le_right
    have hlt : ((bitsOf ty.width (ty.read x) &&& m.toNat : ℕ) : ℤ) < 2 ^ ty.width.bits := by omega
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
    omega
  have hScratch : ∀ (u : Val ℝ),
      Scratch.run (.ibin .and ty (⟨0⟩ : Reg (.bits ty.width)) (Scratch.r 1) (Scratch.r 2)) (.bits ty.width) 0 [u, .int m] = some v →
      0 ≤ z % 2 ^ ty.width.bits ∧ z % 2 ^ ty.width.bits ≤ m := by
    intro u hs
    simp only [Scratch.run, exec, show (IBin.and ≠ IBin.or) by decide, ↓reduceIte] at hs
    set th : Thread ℝ := Scratch.thread [u, .int m]
    have hCore : ∀ (a b : Val ℝ), b = .int m →
        ∀ (th' : Thread ℝ) (sh' : CTAShared ℝ),
        withIntOr th (Scratch.r 1 : Operand (.bits ty.width))
          (withSome (laneBin .and ty.width a b) "integer operand holds a float without exact bits"
            fun r => .next (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)
          (fun x => withIntOr th (Scratch.r 2 : Operand (.bits ty.width))
            (withSome (laneBin .and ty.width a b) "integer operand holds a float without exact bits"
              fun r => .next (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)
            (fun y => withSome (IBin.and.eval ty (ty.read x) (ty.read y)) "integer division by zero or overflow"
              fun r => .next (th.setInt (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)) = .next th' sh' →
        th'.regs.get (⟨0⟩ : Reg (.bits ty.width)) = v →
        0 ≤ z % 2 ^ ty.width.bits ∧ z % 2 ^ ty.width.bits ≤ m := by
      intro a b hbm th' sh' h hget; subst hbm
      have heval2 : th.eval (Scratch.r 2 : Operand (.bits ty.width)) = .int m := by
        cases ty.width <;> rfl
      have hLane : ∀ (r : Val ℝ), laneBin .and ty.width a (.int m) = some r →
          (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next.regs.get (⟨0⟩ : Reg (.bits ty.width)) = v →
          0 ≤ z % 2 ^ ty.width.bits ∧ z % 2 ^ ty.width.bits ≤ m := by
        intro r hlb hgetL
        have hrEq : r = v := by
          have : (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next.regs.get (⟨0⟩ : Reg (.bits ty.width)) = r := by
            cases ty.width <;> simp [Thread.set, Thread.next, RegFile.set, RegFile.get, upd]
          rw [this] at hgetL; exact hgetL
        subst hrEq
        simp only [laneBin, bind, Option.bind_eq_some_iff] at hlb
        obtain ⟨g, _, ls, hls, ms, hms, rs, hrs, hof⟩ := hlb
        obtain ⟨hrsLen, hrsGet⟩ := list_mapM_getElem hrs
        have hmsSpec : ms.length = ty.width.bits / g.bits ∧
            ∀ (i : ℕ) (hi : i < ms.length), ms[i] = .int (m / 2 ^ (i * g.bits) % 2 ^ g.bits) := by
          by_cases hwg : ty.width = g
          · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hms; subst hms
            refine ⟨by simp; cases ty.width <;> decide, fun i hi => ?_⟩
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp [Int.emod_eq_of_lt hm0 hmW]
          · simp only [Val.lanes, hwg, ↓reduceIte] at hms
            by_cases hle : g.bits ≤ ty.width.bits
            · simp only [hle, ↓reduceIte, Option.some.injEq] at hms; subst hms
              exact ⟨by simp, fun i hi => by simp⟩
            · simp [hle] at hms
        have hlsLen : ls.length = ty.width.bits / g.bits := by
          have haux : ∀ (w : Width) (u' : Val ℝ) (l : List (Val ℝ)),
              u'.lanes g w = some l → l.length = w.bits / g.bits := by
            intro w u'
            induction u' generalizing w with
            | int _ =>
              intro l hl; by_cases hwg : w = g
              · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl; simp; cases w <;> decide
              · simp only [Val.lanes, hwg, ↓reduceIte] at hl
                by_cases hle : g.bits ≤ w.bits
                · simp only [hle, ↓reduceIte, Option.some.injEq] at hl; subst hl; simp
                · simp [hle] at hl
            | num _ _ =>
              intro l hl; by_cases hwg : w = g
              · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl; simp; cases w <;> decide
              · simp [Val.lanes, hwg] at hl
            | pair lo hi ih1 ih2 =>
              intro l hl; by_cases hwg : w = g
              · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl; simp; cases w <;> decide
              · simp only [Val.lanes, hwg, ↓reduceIte, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl
                obtain ⟨hwd, hh, l1, hl1, l2, hl2, rfl⟩ := hl
                rw [List.length_append, ih1 _ _ hl1, ih2 _ _ hl2]
                cases w <;> cases hwd <;> cases g <;> simp [Width.half?, Width.bits] at hh hwg ⊢
          exact haux ty.width a ls hls
        have hzipLen : (ls.zip ms).length = ty.width.bits / g.bits := by
          rw [List.length_zip, hlsLen, hmsSpec.1, min_self]
        refine ofLanes_bits_le 4 ty.width rs m z r hm0 hmW (hrsLen.trans hzipLen) (fun i hi zi hzi => ?_) hof hb
        have hiZ : i < (ls.zip ms).length := by omega
        have hiM : i < ms.length := by omega
        have hg := hrsGet i hiZ hi
        simp only [List.getElem_zip, hmsSpec.2 i hiM] at hg
        have hgPos : (0 : ℤ) < 2 ^ g.bits := by positivity
        exact laneLogic_and_bits_le (Int.emod_nonneg _ hgPos.ne') (Int.emod_lt_of_pos _ hgPos) hg hzi
      simp only [withIntOr, withSome] at h
      cases hav : (th.eval (Scratch.r 1 : Operand (.bits ty.width))).bits? ty.width with
      | none =>
        rw [hav] at h; dsimp only at h
        cases hlb : laneBin .and ty.width a (.int m) with
        | none => rw [hlb] at h; cases h
        | some r =>
          rw [hlb] at h; injection h with hth _; subst hth
          exact hLane r hlb hget
      | some xa =>
        rw [hav, heval2] at h; dsimp only [Val.bits?, IBin.eval] at h
        injection h with hth _; subst hth
        have hset : (th.setInt (⟨0⟩ : Reg (.bits ty.width))
            (bitsOf ty.width (ty.read xa) &&& bitsOf ty.width (ty.read m) : ℕ)).next.regs.get
            (⟨0⟩ : Reg (.bits ty.width)) =
            .int (((bitsOf ty.width (ty.read xa) &&& bitsOf ty.width (ty.read m) : ℕ) : ℤ) % 2 ^ ty.width.bits) := by
          cases ty.width <;> simp [Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get, upd]
        rw [hset] at hget; subst hget
        simp only [Val.bits?, Option.some.injEq] at hb
        exact hAndRes xa hb
    have heval2 : th.eval (Scratch.r 2 : Operand (.bits ty.width)) = .int m := by
      cases ty.width <;> rfl
    cases h1 : th.eval (Scratch.r 1 : Operand (.bits ty.width)) <;>
      · rw [h1, heval2] at hs; dsimp only at hs
        split at hs
        · simp only [Option.some.injEq] at hs
          exact hCore _ _ rfl _ _ ‹_› hs
        · cases hs
  cases va with
  | int x =>
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
      Option.map_some, Option.some.injEq] at hf
    subst hf; simp only [Val.bits?, Option.some.injEq] at hb
    exact hAndRes x hb
  | num f x => exact hScratch _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)
  | pair l h => exact hScratch _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)

private theorem laneBin_add_none_left (w : Width) (u : Val ℝ) (base : ℤ) :
    laneBin .add w u (.int base) = none := by
  unfold laneBin
  simp only [bind, Option.bind_eq_bind]
  cases hlw : laneWidth? u (.int base) with
  | none => rfl
  | some g =>
    simp only [Option.bind_some]
    cases hlu : u.lanes g w with
    | none => rfl
    | some ls =>
      simp only [Option.bind_some]
      cases hlv : (Val.int base : Val ℝ).lanes g w with
      | none => rfl
      | some ms =>
        simp only [Option.bind_some]
        have huFw : u.floatWidth? = some g := by
          unfold laneWidth? at hlw; cases h : u.floatWidth? <;> simp [h, Val.floatWidth?] at hlw ⊢; exact hlw
        have haux : ∀ (w' : Width) (v' : Val ℝ) (l : List (Val ℝ)),
            v'.lanes g w' = some l →
            l.length = w'.bits / g.bits ∧ (v'.floatWidth?.isSome = true → ∃ x ∈ l, ∀ z : ℤ, x ≠ .int z) := by
          intro w' v'
          induction v' generalizing w' with
          | int _ =>
            intro l hl; by_cases hwg : w' = g
            · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl
              exact ⟨by simp; cases w' <;> decide, by simp [Val.floatWidth?]⟩
            · simp only [Val.lanes, hwg, ↓reduceIte] at hl
              split_ifs at hl with hle
              simp only [Option.some.injEq] at hl; subst hl
              exact ⟨by simp, by simp [Val.floatWidth?]⟩
          | num _ _ =>
            intro l hl; by_cases hwg : w' = g
            · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl
              exact ⟨by simp; cases w' <;> decide, fun _ => ⟨_, List.mem_singleton_self _, fun _ h => by cases h⟩⟩
            · simp [Val.lanes, hwg] at hl
          | pair lo hi ih1 ih2 =>
            intro l hl; by_cases hwg : w' = g
            · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at hl; subst hl
              exact ⟨by simp; cases w' <;> decide, fun _ => ⟨_, List.mem_singleton_self _, fun _ h => by cases h⟩⟩
            · simp only [Val.lanes, hwg, ↓reduceIte, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl
              obtain ⟨hwd, hh, l1, hl1, l2, hl2, rfl⟩ := hl
              obtain ⟨hlen1, hni1⟩ := ih1 _ _ hl1
              obtain ⟨hlen2, hni2⟩ := ih2 _ _ hl2
              have hdiv : hwd.bits / g.bits + hwd.bits / g.bits = w'.bits / g.bits := by
                cases w' <;> cases hwd <;> cases g <;> simp [Width.half?, Width.bits] at hh hwg ⊢
              refine ⟨by rw [List.length_append, hlen1, hlen2, hdiv], fun hf => ?_⟩
              simp only [Val.floatWidth?] at hf
              cases hfl : lo.floatWidth? with
              | some _ => obtain ⟨x, hx, hne⟩ := hni1 (by simp [hfl]); exact ⟨x, List.mem_append_left l2 hx, hne⟩
              | none =>
                rw [hfl] at hf
                cases hfr : hi.floatWidth? with
                | none => simp [hfr] at hf
                | some _ => obtain ⟨x, hx, hne⟩ := hni2 (by simp [hfr]); exact ⟨x, List.mem_append_right l1 hx, hne⟩
        obtain ⟨hlenL, hniL⟩ := haux w u ls hlu
        obtain ⟨hlenM, _⟩ := haux w (.int base) ms hlv
        obtain ⟨x, hx, hne⟩ := hniL (by simp [huFw])
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hiZ : i < (ls.zip ms).length := by rw [List.length_zip, hlenL, hlenM, min_self, ← hlenL]; exact hi
        have hnone : laneLogic .add g (ls.zip ms)[i].1 (ls.zip ms)[i].2 = none := by
          simp only [List.getElem_zip]
          cases hli : ls[i] with
          | int z => exact (hne z hli).elim
          | num f r => cases ms[i]'(by omega) <;> rfl
          | pair _ _ => cases ms[i]'(by omega) <;> rfl
        have hmap : ∀ {xs : List (Val ℝ × Val ℝ)} {p}, p ∈ xs → laneLogic .add g p.1 p.2 = none →
            xs.mapM (fun q => laneLogic .add g q.1 q.2) = none := by
          intro xs; induction xs with
          | nil => intro _ hp; cases hp
          | cons a as ih =>
            intro p hp hna
            simp only [List.mapM_cons, bind, Option.bind_eq_bind]
            rcases List.mem_cons.mp hp with rfl | hm
            · rw [hna]; rfl
            · cases laneLogic .add g a.1 a.2 with
              | none => rfl
              | some _ => simp only [Option.bind_some]; rw [ih hm hna]; rfl
        rw [hmap (List.getElem_mem hiZ) hnone]; rfl

/-- Convenience wrapper for `rule_shift_writeFamilyCall` when `tArg = add(and(tInner, m), base)` with
`0 ≤ m`, `0 ≤ base`, `m + base < S.ntid`, `m < 2^tyM.width.bits`, `m + base < 2^tyA.width.bits`,
`tyM.width = tyA.width`, and unsigned/bit `tyA` (e.g. Hopper TMA epilogue smem read `FAM(g,1679,0)` with warpgroup base offset). -/
theorem rule_shift_writeFamilyCall_andMaskAdd {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tyA tyM : ITy} {tInner kArg iArg : SymTerm} {m base : ℤ}
    (hAUnsigned : tyA.basic ≠ .s)
    (hm0 : 0 ≤ m) (hbase0 : 0 ≤ base) (hsumLt : m + base < (S.ntid : ℤ))
    (hmW : m < 2 ^ tyM.width.bits) (hsumW : m + base < 2 ^ tyA.width.bits)
    (htNoR : tInner.noRounding = true) (htNe : noExactCallVars tInner = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {est : WriteDyEst}
    (hbody : ∀ tv kv : ℤ, 0 ≤ tv → tv < (S.ntid : ℤ) → ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftWriteHolds S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 est d.body)
    (hWEq : tyM.width = tyA.width := by rfl) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est
      (.app3 (.familyReadOf d.group d.site d.part)
        (.app2 (.ibin .add tyA) (.app2 (.ibin .and tyM) tInner (.const m)) (.const base))
        kArg iArg) := by
  have htArgNoR : (SymTerm.app2 (.ibin .add tyA) (.app2 (.ibin .and tyM) tInner (.const m)) (.const base)).noRounding = true := by
    simp [SymTerm.noRounding, Fn2.rounds, htNoR]
  have htArgNe : noExactCallVars (.app2 (.ibin .add tyA) (.app2 (.ibin .and tyM) tInner (.const m)) (.const base)) = true := by
    simp [noExactCallVars, htNe]
  refine rule_shift_writeFamilyCall hruns hshRuns hagS hagH hsh hd htArgNoR htArgNe hkNoR hkNe hiNoR hiNe hiLen
    (tLo := 0) (tHi := (S.ntid : ℤ) - 1) (by omega) ?_ (fun tv kv h1 h2 isv his => hbody tv kv h1 (by omega) isv his)
  intro tv htv
  rw [SymTerm.evalVal] at htv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at htv
  obtain ⟨va, hva, vb, hvb, hf⟩ := htv
  simp only [SymTerm.evalVal, Option.some.injEq] at hvb; subst hvb
  have hreadA : ∀ x : ℤ, tyA.read x = x := fun x => by simp [ITy.read, hAUnsigned]
  have hFromBits : ∀ xa : ℤ, va.bits? tyA.width = some xa →
      (xa + base) % 2 ^ tyA.width.bits = tv → 0 ≤ tv ∧ tv ≤ (S.ntid : ℤ) - 1 := by
    intro xa hba heq
    have hxb := evalVal_ibin_and_const_bits_bound_fwd hm0 hmW hva (hWEq.symm ▸ hba)
    rw [hWEq] at hxb
    have hmod : (xa + base) % 2 ^ tyA.width.bits = xa % 2 ^ tyA.width.bits + base := by
      rw [Int.add_emod, Int.emod_eq_of_lt hbase0 (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod] at heq; omega
  have hScratch : ∀ (va' : Val ℝ),
      (∀ xa, va'.bits? tyA.width = some xa → (xa + base) % 2 ^ tyA.width.bits = tv → 0 ≤ tv ∧ tv ≤ (S.ntid : ℤ) - 1) →
      Scratch.run (.ibin .add tyA (⟨0⟩ : Reg (.bits tyA.width)) (Scratch.r 1) (Scratch.r 2))
        (.bits tyA.width) 0 [va', .int base] = some (.int tv) → 0 ≤ tv ∧ tv ≤ (S.ntid : ℤ) - 1 := by
    intro va' hFB hs
    simp only [Scratch.run, exec, show (IBin.add ≠ IBin.or) by decide, ↓reduceIte] at hs
    set th : Thread ℝ := Scratch.thread [va', .int base]
    have heval1 : th.eval (Scratch.r 1 : Operand (.bits tyA.width)) = va' := by cases tyA.width <;> rfl
    have heval2 : th.eval (Scratch.r 2 : Operand (.bits tyA.width)) = .int base := by cases tyA.width <;> rfl
    simp only [withIntOr, withSome, IBin.eval] at hs
    rw [heval1, heval2, laneBin_add_none_left] at hs
    have hFinish : ∀ xa, va'.bits? tyA.width = some xa →
        (match Outcome.next (th.setInt (⟨0⟩ : Reg (.bits tyA.width)) (tyA.read xa + tyA.read base)).next Scratch.shared with
          | Outcome.next th' _ => some (th'.regs.get (⟨0⟩ : Reg (.bits tyA.width)))
          | _ => none) = some (.int tv) → 0 ≤ tv ∧ tv ≤ (S.ntid : ℤ) - 1 := by
      intro xa hba hs'
      rw [hreadA, hreadA] at hs'
      have hset : (th.setInt (⟨0⟩ : Reg (.bits tyA.width)) (xa + base)).next.regs.get
          (⟨0⟩ : Reg (.bits tyA.width)) = .int ((xa + base) % 2 ^ tyA.width.bits) := by
        cases tyA.width <;> simp [Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get, upd]
      simp only [Option.some.injEq, hset, Val.int.injEq] at hs'
      exact hFB xa hba hs'
    cases va' with
    | int za =>
      dsimp only [Val.bits?] at hs
      exact hFinish za rfl hs
    | num F x =>
      cases hba : (Val.num F x).bits? tyA.width with
      | none => dsimp only at hs; rw [hba] at hs; cases hs
      | some xa => dsimp only at hs; rw [hba] at hs; dsimp only [Val.bits?] at hs; exact hFinish xa hba hs
    | pair a b =>
      cases hba : (Val.pair a b).bits? tyA.width with
      | none => dsimp only at hs; rw [hba] at hs; cases hs
      | some xa => dsimp only at hs; rw [hba] at hs; dsimp only [Val.bits?] at hs; exact hFinish xa hba hs
  cases va with
  | int za =>
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
      Option.map_some, Option.some.injEq, Val.int.injEq] at hf
    rw [hreadA, hreadA] at hf
    exact hFromBits za rfl hf
  | num _ _ => exact hScratch _ hFromBits (by simpa [Fn2.evalVal, Fn2.instr] using hf)
  | pair _ _ => exact hScratch _ hFromBits (by simpa [Fn2.evalVal, Fn2.instr] using hf)

end StepCombinators

/-- O(log N) binary-index lookup into a `CheckTree` using raw `Nat.mod`/`Nat.div` (zero typeclass overhead,
zero implicit subtree copying in downstream proof terms). -/
def CheckTree.get : CheckTree → Nat → Bool
  | .leaf b, _ => b
  | .node l r, n =>
    match Nat.mod n 2 with
    | 0 => l.get (Nat.div n 2)
    | _ => r.get (Nat.div n 2)

/-- Every binary index `n` of a verified `CheckTree` evaluates to `true` unconditionally. -/
theorem CheckTree.get_of_allTrue : ∀ {t : CheckTree}, t.allTrue = true → ∀ n : Nat, t.get n = true
  | .leaf _, h, _ => h
  | .node l r, h, n => by
    simp only [CheckTree.allTrue, Bool.and_eq_true] at h
    unfold CheckTree.get
    split
    · exact CheckTree.get_of_allTrue h.1 _
    · exact CheckTree.get_of_allTrue h.2 _

private theorem lookup_zip_eq_none {α β : Type*} [BEq α] (a : α) :
    ∀ (l1 : List α) (l2 : List β), l1.all (fun x => !(a == x)) = true → (l1.zip l2).lookup a = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, _ :: ys, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.zip_cons_cons, List.lookup_cons, h.1]
    exact lookup_zip_eq_none a xs ys h.2

/-- Reading `.iter d` from `envAtIndices` yields `some (.int kv)` whenever `.iter d` is not
shadowed by any family-index variable in `idxs` (discharged by `by decide` in O(1), independent of `isv`). -/
theorem envAtIndices_iter_eq {𝕜 : Type} [Field 𝕜] {env : Var → Option (Val 𝕜)}
    {d : ℕ} {tv kv : ℤ} {idxs : List Var} {isv : List ℤ}
    (hnot : idxs.all (fun v => !((Var.iter d) == v)) = true) :
    envAtIndices env d tv kv idxs isv (.iter d) = some (.int kv) := by
  simp only [envAtIndices, lookup_zip_eq_none (.iter d) idxs isv hnot, envAt, reduceCtorEq, ↓reduceIte]

/-- Reading `.tid` from `envAtIndices` yields `some (.int tv)` whenever `.tid` is not
shadowed by any family-index variable in `idxs` (discharged by `by decide` in O(1), independent of `isv`). -/
theorem envAtIndices_tid_eq {𝕜 : Type} [Field 𝕜] {env : Var → Option (Val 𝕜)}
    {d : ℕ} {tv kv : ℤ} {idxs : List Var} {isv : List ℤ}
    (hnot : idxs.all (fun v => !(Var.tid == v)) = true) :
    envAtIndices env d tv kv idxs isv .tid = some (.int tv) := by
  simp only [envAtIndices, lookup_zip_eq_none .tid idxs isv hnot, envAt, ↓reduceIte]

/-- Drop `32 * k` elements from a list in `k` structural steps (100% kernel `rfl`-reducible; keeps
kernel recursion depth ≤ `i / 32 + 32` for large definition lists). -/
def drop32N {α : Type _} : Nat → List α → List α
  | 0, xs => xs
  | k + 1, _::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::xs =>
    drop32N k xs
  | _ + 1, _ => []

theorem mem_of_drop32N {α : Type _} : ∀ (k : Nat) {l : List α} {a : α}, a ∈ drop32N k l → a ∈ l
  | 0, _, _, h => h
  | k + 1, l, a, h => by
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp only [drop32N, List.not_mem_nil] at h
    have hr := mem_of_drop32N k h
    repeat (first | exact hr | apply List.Mem.tail)

/-- Stride-32 list element lookup so membership proofs for lists with >500 items (e.g. `wgDefs`)
stay far below Lean's default `maxRecDepth` (depth ≤ `i / 32 + 32`) and reduce 32× faster by `rfl`. -/
def getElemFast {α : Type _} (l : List α) (i : Nat) : Option α :=
  (drop32N (i / 32) l)[i % 32]?

theorem mem_of_idxFast {α : Type _} {l : List α} {a : α} (i : Nat) (h : getElemFast l i = some a) :
    a ∈ l :=
  mem_of_drop32N (i / 32) (List.mem_of_getElem? h)

/-- At any shift assert site `s ∈ sites`, `shiftVal` equals `hwVal` (matches named `t_*` / `fold_*.init`
/ `fold_*.update` by definitional equality with zero `simp` overhead). -/
theorem shiftVal_eq_hwVal_of_assumed {sites : List Nat} {s : Nat} (hs : sites.contains s = true)
    (unspecified : Unspecified ℝ) (envS envHw : Var → Option (Val ℝ)) (M : Mem ℝ) (a : SymTerm) :
    shiftVal sites unspecified envS envHw M (.app1 (.assumed s) a) =
      (SymTerm.app1 (.assumed s) a).hwVal unspecified envHw M := by
  simp only [shiftVal, readExpShift_assumed_mem hs, shiftEvalVal, hs, ↓reduceIte,
    SymTerm.hwVal, Option.bind_eq_bind, Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal]
  cases a.hwVal unspecified envHw M <;> rfl

/-- Evaluating a carried loop variable in hardware mode under `envAt envHw0 d t k`. -/
theorem hwVal_carried_envAt (unspecified : Unspecified ℝ)
    (envHw0 : Var → Option (Val ℝ)) (M0 : Mem ℝ) (site g r d : ℕ) (t k : ℤ) :
    (SymTerm.app2 (.carried site g r) (.var .tid) (.var (.iter d))).hwVal unspecified (envAt envHw0 d t k) M0 =
      envHw0 (.carriedHwAt site g r t k) := by
  simp only [SymTerm.hwVal, envAt, Option.bind_eq_bind, Option.bind_some,
    Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond, reduceCtorEq, ↓reduceIte]
  cases envHw0 (.carriedHwAt site g r t k) <;> rfl

/-- Evaluating a carried loop variable in shift mode under `envAt envS0 d t k`. -/
theorem shiftVal_carried_envAt (sites : List Nat) (unspecified : Unspecified ℝ)
    (envS0 envHw0 : Var → Option (Val ℝ)) (M0 : Mem ℝ) (site g r d : ℕ) (t k : ℤ) :
    shiftVal sites unspecified (envAt envS0 d t k) (envAt envHw0 d t k) M0
      (.app2 (.carried site g r) (.var .tid) (.var (.iter d))) =
      envS0 (.carriedAt site g r t k) := by
  simp only [shiftVal, readExpShift, shiftEvalVal, envAt, Option.bind_eq_bind, Option.bind_some,
    Fn2.evalVal, reduceCtorEq, ↓reduceIte]

/-- Evaluating a carried loop variable's weight sum under `envAt`. -/
theorem weightSumVal_carried_envAt (sites : List Nat) (unspecified : Unspecified ℝ)
    (envS0 envHw0 : Var → Option (Val ℝ)) (envW0 : Var → Option ℝ) (M0 : Mem ℝ) (site g r d : ℕ) (t k : ℤ) :
    weightSumVal sites unspecified (envAt envS0 d t k) (envAt envHw0 d t k) envW0 M0
      (.app2 (.carried site g r) (.var .tid) (.var (.iter d))) =
      envW0 (.carriedAt site g r t k) := by
  simp only [weightSumVal, shiftVal, readExpShift, shiftEvalVal, envAt, Option.bind_eq_bind,
    Option.bind_some, reduceCtorEq, ↓reduceIte]

/-- Hardware lane bound for `.const 0` as a packed 32-bit `f16x2` or `bf16x2` zero word. -/
theorem rule_hw_lane_constZero {B : Dy} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {ty : FTy}
    (hty : ty = .f16x2 ∨ ty = .bf16x2) (hB : B.nonneg = true) :
    HwLaneBoundHolds B unspecified envHw M0 ty (.const 0) := by
  refine ⟨Dy.nonneg_sound hB, fun vH hv hi => ?_⟩
  simp only [SymTerm.hwVal, Option.some.injEq] at hv; subst hv
  rcases hty with rfl | rfl
  · have hdec0 : FP.ofVal (𝕜 := ℝ) .fp16 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
      have h := decodeDy_sound (𝕜 := ℝ) (F := .fp16) (z := 0) (d := ⟨0, -24⟩) (by decide)
      simpa [Dy.toField] using h
    exact ⟨0, by cases hi <;> simpa [FP.elem, Val.half, Width.bits, FTy.fmt] using hdec0,
      by simpa using Dy.nonneg_sound (𝕜 := ℝ) hB⟩
  · have hdec0 : FP.ofVal (𝕜 := ℝ) .bf16 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
      have h := decodeDy_sound (𝕜 := ℝ) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
      simpa [Dy.toField] using h
    exact ⟨0, by cases hi <;> simpa [FP.elem, Val.half, Width.bits, FTy.fmt] using hdec0,
      by simpa using Dy.nonneg_sound (𝕜 := ℝ) hB⟩

/-- Hardware lane bound for calling a packed 32-bit `familyDef` (`HwLaneBoundHolds`). -/
theorem rule_hw_familyLaneCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {ty : FTy} {B : Dy} {tArg kArg iArg : SymTerm}
    (hB0 : (0 : ℝ) ≤ B.toField)
    (hiLen : idxTermLen iArg = some d.indices.length)
    (hbody : ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      HwLaneBoundHolds B unspecified (envAtIndices env0 d.depth t k d.indices is) M0 ty d.body) :
    HwLaneBoundHolds B unspecified envHw M0 ty (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  refine ⟨hB0, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => simp [ht, hk] at hv
    | some vk =>
      cases hi : iArg.indexInts envHw with
      | none => simp [ht, hk, hi] at hv
      | some isv =>
        simp only [ht, hk, hi, Option.bind_some] at hv
        cases vt <;> cases vk <;> try (simp at hv)
        rename_i tv kv
        have hlen : isv.length = d.indices.length := indexInts_length_of_idxTermLen hiLen hi
        rw [hag (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2] at hv
        exact (hbody tv kv isv hlen).2 vH hv

/-- Shift-reading packed lane bound for `.const 0` (`f16x2` or `bf16x2`) with `0 ∈ [lo, hi]`. -/
theorem rule_shift_lane_constZero {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {ty : FTy} {lo hi : Dy}
    (hty : ty = .f16x2 ∨ ty = .bf16x2)
    (h0 : (lo.le Dy.zero && Dy.zero.le hi) = true) :
    ShiftLaneHolds sites (⟨Dy.zero, Dy.zero, lo, hi⟩, ⟨Dy.zero, Dy.zero, lo, hi⟩)
      unspecified envS envHw M0 ty (.const 0) := by
  simp only [Bool.and_eq_true] at h0
  refine ⟨fun hi' => by cases hi' <;> simp [LaneDyEst.lane], fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
  refine ⟨.int 0, rfl, fun hi' => ?_⟩
  have hlo : (lo.toField : ℝ) ≤ 0 := by simpa using Dy.le_sound (𝕜 := ℝ) h0.1
  have hhi : (0 : ℝ) ≤ hi.toField := by simpa using Dy.le_sound (𝕜 := ℝ) h0.2
  rcases hty with rfl | rfl
  · have hdec0 : FP.ofVal (𝕜 := ℝ) .fp16 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
      have h := decodeDy_sound (𝕜 := ℝ) (F := .fp16) (z := 0) (d := ⟨0, -24⟩) (by decide)
      simpa [Dy.toField] using h
    have hElem : FP.elem .f16x2 hi' (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
      cases hi' <;> simpa [FP.elem, Val.half, Width.bits, FTy.fmt] using hdec0
    exact ⟨0, 0, hElem, hElem, by cases hi' <;> simpa [LaneDyEst.lane] using hlo,
      by cases hi' <;> simpa [LaneDyEst.lane] using hhi, by cases hi' <;> simp [LaneDyEst.lane]⟩
  · have hdec0 : FP.ofVal (𝕜 := ℝ) .bf16 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
      have h := decodeDy_sound (𝕜 := ℝ) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
      simpa [Dy.toField] using h
    have hElem : FP.elem .bf16x2 hi' (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
      cases hi' <;> simpa [FP.elem, Val.half, Width.bits, FTy.fmt] using hdec0
    exact ⟨0, 0, hElem, hElem, by cases hi' <;> simpa [LaneDyEst.lane] using hlo,
      by cases hi' <;> simpa [LaneDyEst.lane] using hhi, by cases hi' <;> simp [LaneDyEst.lane]⟩

/-- Non-recursive packed lane fold rule (e.g. Hopper pipelined `P` `cvtPack.bf16x2` folds):
proves `ShiftLaneHolds`-style bounds at every iteration `k` from `hInit` (at `k = 0`) and
`hUpd` (at `k' + 1`, with `k' < trips`). -/
theorem rule_shift_lane_nonRecFold {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    {ty : FTy} {lanes : LaneDyEst}
    (hInit : ∀ t : ℤ, ShiftLaneHolds S.shiftSites lanes unspecified
      (envAt envS0 f.depth t 0) (envAt envHw0 f.depth t 0) M0 ty f.init)
    (hUpd : ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ShiftLaneHolds S.shiftSites lanes unspecified
        (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) M0 ty f.update)
    (hfDepth : f.depth = 0 := by rfl) :
    ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ vH : Val ℝ, envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          ∀ hi : Bool, ∃ xE xH : ℝ,
            FP.elem ty hi vE = some (xE : ExtReal ℝ) ∧
            FP.elem ty hi vH = some (xH : ExtReal ℝ) ∧
            (lanes.lane hi).lo.toField ≤ xE ∧ xE ≤ (lanes.lane hi).hi.toField ∧
            |xH - xE| ≤ (lanes.lane hi).rel.toField * |xE| + (lanes.lane hi).abs.toField := by
  intro t k hlt vE hvE
  cases k with
  | zero =>
    have hS0 := (hshRuns.2.2.2 f hf hth t).1
    have hH0 := (hruns.2.2.1 f hf hth t).2.1
    simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hS0 hH0
    simp only [Nat.cast_zero] at hvE ⊢
    rw [hS0] at hvE
    obtain ⟨vH, hHw, hL⟩ := (hInit t).2 vE hvE
    exact ⟨vH, by rw [hH0]; exact hHw, hL⟩
  | succ k' =>
    have hltK := hlt k' (Nat.lt_succ_self k')
    have hShUpd := (hshRuns.2.2.2 f hf hth t).2 k' (Nat.cast_nonneg k') hltK
    have hHwUpd := ((hruns.2.2.1 f hf hth t).2.2 k' (Nat.cast_nonneg k') hltK).2
    simp only [show ∀ (e : Var → Option (Val ℝ)) (m : ℤ), foldKey e f.depth m = m from fun _ _ => by rw [hfDepth]; rfl] at hShUpd hHwUpd
    rw [show ((k' + 1 : ℕ) : ℤ) = (k' : ℤ) + 1 by push_cast; ring, hShUpd] at hvE
    obtain ⟨vH, hHw, hL⟩ := (hUpd t k' (fun j hj => hlt j (Nat.lt_succ_of_le hj))).2 vE hvE
    exact ⟨vH, by rw [show ((k' + 1 : ℕ) : ℤ) = (k' : ℤ) + 1 by push_cast; ring, hHwUpd]; exact hHw, hL⟩

/-- Call wrapper for `rule_shift_lane_nonRecFold` producing `ShiftLaneHolds` on
`.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg`. -/
theorem rule_shift_lane_nonRecFoldCall {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm} {ty : FTy} {lanes : LaneDyEst}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hkNonneg : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hValid : (lanes.1.rel.nonneg && lanes.1.abs.nonneg && lanes.2.rel.nonneg && lanes.2.abs.nonneg) = true)
    (hFold : ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t k) = some vE →
        ∃ vH : Val ℝ, envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t k) = some vH ∧
          ∀ hi : Bool, ∃ xE xH : ℝ,
            FP.elem ty hi vE = some (xE : ExtReal ℝ) ∧
            FP.elem ty hi vH = some (xH : ExtReal ℝ) ∧
            (lanes.lane hi).lo.toField ≤ xE ∧ xE ≤ (lanes.lane hi).hi.toField ∧
            |xH - xE| ≤ (lanes.lane hi).rel.toField * |xE| + (lanes.lane hi).abs.toField) :
    ShiftLaneHolds S.shiftSites lanes unspecified envS envHw M0 ty
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
  simp only [Bool.and_eq_true] at hValid
  refine ⟨fun hi => by
      cases hi
      · exact ⟨Dy.nonneg_sound hValid.1.1.1, Dy.nonneg_sound hValid.1.1.2⟩
      · exact ⟨Dy.nonneg_sound hValid.1.2, Dy.nonneg_sound hValid.2⟩,
    fun vE hvE => ?_⟩
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkNoR hkNe] at hvk
  cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
  rename_i tv kv
  simp only [Fn2.evalVal] at hf
  rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kv) rfl] at hf
  obtain ⟨hkv0, hltTrips⟩ := hkNonneg kv hvk
  set kNat : ℕ := kv.toNat
  have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
  rw [← hkEq] at hf
  obtain ⟨vH, hHw0, hL⟩ := hFold tv kNat (fun j hj => hltTrips tv hvt j (by omega)) vE hf
  have hHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg).hwVal unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt, hwVal_eq_evalVal _ _ _ _ hkNoR, hvk,
      Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kNat) rfl]
    exact hHw0
  exact ⟨vH, hHw, hL⟩

/-- Shift-reading packed lane bound for calling a `familyDef` (`ShiftLaneHolds`). -/
theorem rule_shift_familyLaneCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htSe : ShiftExact tArg) (hkSe : ShiftExact kArg) (hiSe : ShiftExact iArg)
    (hiLen : idxListLen iArg = some d.indices.length)
    {ty : FTy} {lanes : LaneDyEst}
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftLaneHolds S.shiftSites lanes unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 ty d.body) :
    ShiftLaneHolds S.shiftSites lanes unspecified envS envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have h0 := hbody 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  refine ⟨h0.1, fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
  have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh htSe.1 htSe.2
  have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh hkSe.1 hkSe.2
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiSe.1] at hv
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hv
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hv
        cases vt <;> try (simp at hv)
        cases vk <;> try (simp at hv)
        rename_i tv kv
        have hlen : isv.length = d.indices.length := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiSe.2]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
            hshRuns.2.1 d hd tv kv isv hlen] at hv
        obtain ⟨vH, hhw, hLanes⟩ := (hbody tv kv isv hlen).2 vE hv
        have hHwCall : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal
            unspecified envHw M0 = some vH := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htSe.1, htE,
            hwVal_eq_evalVal _ _ _ _ hkSe.1, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl,
              (hruns.2.1 d hd tv kv isv hlen).2, hhw]
        exact ⟨vH, hHwCall, hLanes⟩

/-- Shift-reading packed write bound for `.const 0` (`f16x2` or `bf16x2`) with zero error & magnitude. -/
theorem rule_shift_writePair_constZero {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {ty : FTy}
    (hty : ty = .f16x2 ∨ ty = .bf16x2) :
    ShiftWriteHolds sites unspecified envS envHw M0
      (.pair ty (⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩)
        (some (⟨Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero⟩))) (.const 0) := by
  refine ⟨rule_shift_lane_constZero hty (by decide), by simp, by simp, by simp, by simp, by simp, by simp, fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
  refine ⟨.int 0, rfl, ?_⟩
  have hElem : ∀ hi : Bool, FP.elem ty hi (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := fun hi => by
    rcases hty with rfl | rfl
    · have hdec0 : FP.ofVal (𝕜 := ℝ) .fp16 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
        have h := decodeDy_sound (𝕜 := ℝ) (F := .fp16) (z := 0) (d := ⟨0, -24⟩) (by decide)
        simpa [Dy.toField] using h
      cases hi <;> simpa [FP.elem, Val.half, Width.bits, FTy.fmt] using hdec0
    · have hdec0 : FP.ofVal (𝕜 := ℝ) .bf16 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
        have h := decodeDy_sound (𝕜 := ℝ) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
        simpa [Dy.toField] using h
      cases hi <;> simpa [FP.elem, Val.half, Width.bits, FTy.fmt] using hdec0
  exact ⟨⟨0, 0, 0, hElem false, hElem false, by simp, by simp, by simp⟩,
         ⟨0, 0, 0, hElem true, hElem true, by simp, by simp, by simp⟩⟩

/-- Shift-reading packed write bound for calling any `familyDef` whose body satisfies `ShiftWriteHolds`
unconditionally for all thread/iteration/index valuations (arbitrary `ShiftExact` `tArg`). -/
theorem rule_shift_writePair_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htSe : ShiftExact tArg) (hkSe : ShiftExact kArg) (hiSe : ShiftExact iArg)
    (hiLen : idxListLen iArg = some d.indices.length)
    {ty : FTy} {lanes : LaneDyEst} {m? : Option (MagDyEst × MagDyEst)}
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftWriteHolds S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 (.pair ty lanes m?) d.body) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 (.pair ty lanes m?)
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  refine ⟨rule_shift_familyLaneCall hruns hshRuns hagS hagH hsh hd htSe hkSe hiSe hiLen
    (fun tv kv isv his => (hbody tv kv isv his).1), ?_⟩
  cases m? with
  | none => trivial
  | some p =>
    obtain ⟨ml, mh⟩ := p
    have h0 := (hbody 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)).2
    refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, fun vE hv => ?_⟩
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
    have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh htSe.1 htSe.2
    have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh hkSe.1 hkSe.2
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiSe.1] at hv
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hv
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hv
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [htE, hkE, hiE] at hv
        | some isv =>
          simp only [htE, hkE, hiE, Option.bind_some] at hv
          cases vt <;> try (simp at hv)
          cases vk <;> try (simp at hv)
          rename_i tv kv
          have hlen : isv.length = d.indices.length := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiSe.2]
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
              hshRuns.2.1 d hd tv kv isv hlen] at hv
          obtain ⟨vH, hhw, hL, hH⟩ := (hbody tv kv isv hlen).2.2.2.2.2.2.2 vE hv
          have hHwCall : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal
              unspecified envHw M0 = some vH := by
            simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htSe.1, htE,
              hwVal_eq_evalVal _ _ _ _ hkSe.1, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
            rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl,
                (hruns.2.1 d hd tv kv isv hlen).2, hhw]
          exact ⟨vH, hHwCall, hL, hH⟩

/-- Shift-reading packed write bound for calling a zero-filled (`body = .const 0`) `familyDef`
with arbitrary `ShiftExact` thread/iteration/index arguments. -/
theorem rule_shift_writePair_familyConstZero {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) (hbody0 : d.body = .const 0)
    {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2)
    {tArg kArg iArg : SymTerm}
    (htSe : ShiftExact tArg) (hkSe : ShiftExact kArg) (hiSe : ShiftExact iArg)
    (hiLen : idxListLen iArg = some d.indices.length) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0
      (.pair ty (⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩)
        (some (⟨Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero⟩)))
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) :=
  rule_shift_writePair_familyCall hruns hshRuns hagS hagH hsh hd htSe hkSe hiSe hiLen
    (fun _ _ _ _ => by rw [hbody0]; exact rule_shift_writePair_constZero hty)

/-! ## `.reduce .msum` Uniform TensorCore Dot-Product Rules (O(1) Bound per Dot Family) -/

namespace FwdMsum

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Transparent substitution of `.bound k ↦ .const c` using `mk1`/`mk2`/`mk3`. -/
def substBound (k : Nat) (c : ℤ) : SymTerm → SymTerm
  | .var v => if v == .bound k then .const c else .var v
  | .app1 f a => SymTerm.mk1 f (substBound k c a)
  | .app2 f a b => SymTerm.mk2 f (substBound k c a) (substBound k c b)
  | .app3 f a b d => SymTerm.mk3 f (substBound k c a) (substBound k c b) (substBound k c d)
  | t => t

/-- Pure integer index term over `allowed` variables (no data ops, `cutValue`, `pbin`, `reduce`, `unknown`). -/
def isPureIntOver (allowed : List Var) : SymTerm → Bool
  | .const _ => true
  | .var v => allowed.contains v
  | .unknown => false
  | .app1 f a => !f.isData && isPureIntOver allowed a
  | .app2 (.cutValue _ _) _ _ => false
  | .app2 (.pbin _) _ _ => false
  | .app2 f a b => !f.isData && isPureIntOver allowed a && isPureIntOver allowed b
  | .app3 (.reduce _ _) _ _ _ => false
  | .app3 f a b c => !f.isData && isPureIntOver allowed a && isPureIntOver allowed b && isPureIntOver allowed c

/-- `idxCons`-terminated list of `isPureIntOver allowed` terms. -/
def isPureIntIdxList (allowed : List Var) : SymTerm → Bool
  | .const 0 => true
  | .app2 .idxCons x rest => isPureIntOver allowed x && isPureIntIdxList allowed rest
  | _ => false

private theorem fn2_rounds_of_not_isData {f : Fn2} (h : f.isData = false) : f.rounds = false := by
  cases f <;> simp [Fn2.isData, Fn2.rounds] at h ⊢

private theorem fn3_rounds_of_not_isData {f : Fn3} (h : f.isData = false) : f.rounds = false := by
  cases f <;> simp [Fn3.isData, Fn3.rounds] at h ⊢

private theorem isPureIntOver_app2 {allowed : List Var} {f : Fn2} {a b : SymTerm}
    (h : isPureIntOver allowed (.app2 f a b) = true) :
    f.isData = false ∧ (∀ s w, f ≠ .cutValue s w) ∧ (∀ op, f ≠ .pbin op) ∧
    isPureIntOver allowed a = true ∧ isPureIntOver allowed b = true := by
  cases f <;> simp [isPureIntOver] at h ⊢
  all_goals exact ⟨h.1.1, h.1.2, h.2⟩

private theorem isPureIntOver_app3 {allowed : List Var} {f : Fn3} {a b c : SymTerm}
    (h : isPureIntOver allowed (.app3 f a b c) = true) :
    f.isData = false ∧ (∀ op k, f ≠ .reduce op k) ∧
    isPureIntOver allowed a = true ∧ isPureIntOver allowed b = true ∧ isPureIntOver allowed c = true := by
  cases f <;> simp [isPureIntOver] at h ⊢
  all_goals exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem isPureIntOver_noRounding {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntOver allowed t = true → t.noRounding = true
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, h => by simp [isPureIntOver] at h
  | .app1 f a, h => by
    simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnr : f.rounds = false := by cases f <;> simp [Fn1.isData, Fn1.rounds] at h ⊢
    simp [SymTerm.noRounding, hnr, isPureIntOver_noRounding h.2]
  | .app2 f a b, h => by
    obtain ⟨hd, _, _, ha, hb⟩ := isPureIntOver_app2 h
    simp [SymTerm.noRounding, fn2_rounds_of_not_isData hd, isPureIntOver_noRounding ha, isPureIntOver_noRounding hb]
  | .app3 f a b c, h => by
    obtain ⟨hd, _, ha, hb, hc⟩ := isPureIntOver_app3 h
    simp [SymTerm.noRounding, fn3_rounds_of_not_isData hd, isPureIntOver_noRounding ha,
      isPureIntOver_noRounding hb, isPureIntOver_noRounding hc]

private def intEnvAllowed (allowed : List Var) (env : Var → Option (Val 𝕜)) : Var → Option ℤ :=
  fun v => if allowed.contains v then
    match v with
    | .initCell _ _ => none
    | _ => match env v with | some (.int z) => some z | _ => none
  else none

private theorem intEnvAllowed_of_mem {allowed : List Var} {env : Var → Option (Val 𝕜)} {v : Var}
    (hm : allowed.contains v = true) (hnc : ∀ a w, v ≠ .initCell a w) :
    intEnvAllowed allowed env v = match env v with | some (.int z) => some z | _ => none := by
  unfold intEnvAllowed; simp only [hm, ↓reduceIte]

private theorem evalVal_eq_map_eval_of_pureIntOver {allowed : List Var}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, ∀ val, env v = some val → ∃ z : ℤ, val = .int z) :
    ∀ {t : SymTerm}, isPureIntOver allowed t = true →
      t.evalVal env M0 = (t.eval (intEnvAllowed allowed env)).map .int
  | .const c, _ => rfl
  | .var v, h => by
    have hm : allowed.contains v = true := h
    have hv : v ∈ allowed := List.contains_iff_mem.mp hm
    have hnc := hNoCell v hv
    cases hz : env v with
    | none =>
      have hEnv : intEnvAllowed allowed env v = none := by rw [intEnvAllowed_of_mem hm hnc, hz]
      simp [SymTerm.evalVal, SymTerm.eval, hz, hEnv]
    | some val =>
      obtain ⟨z, rfl⟩ := hInt v hv val hz
      have hEnv : intEnvAllowed allowed env v = some z := by rw [intEnvAllowed_of_mem hm hnc, hz]
      simp [SymTerm.evalVal, SymTerm.eval, hz, hEnv]
  | .unknown, h => by simp [isPureIntOver] at h
  | .app1 f a, h => by
    simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt h.2
    simp only [SymTerm.evalVal, SymTerm.eval, Option.bind_eq_bind, iha]
    cases ha : a.eval (intEnvAllowed allowed env) with
    | none => rfl
    | some za =>
      simp only [Option.map_some, Option.bind_some]
      rw [Fn1.evalIn_of_not_isData (intEnvAllowed allowed env) (by simp [h.1]), Fn1.evalVal_int h.1]
  | .app2 f a b, h => by
    obtain ⟨hd, hcut, _, ha0, hb0⟩ := isPureIntOver_app2 h
    have iha := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt ha0
    have ihb := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt hb0
    simp only [SymTerm.evalVal, SymTerm.eval, Option.bind_eq_bind, iha, ihb]
    cases ha : a.eval (intEnvAllowed allowed env) with
    | none => rfl
    | some za =>
      cases hb : b.eval (intEnvAllowed allowed env) with
      | none => rfl
      | some zb =>
        simp only [Option.map_some, Option.bind_some]
        exact Fn2.evalVal_int hd hcut env M0 za zb
  | .app3 f a b c, h => by
    obtain ⟨hd, hred, ha0, hb0, hc0⟩ := isPureIntOver_app3 h
    have iha := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt ha0
    have ihb := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt hb0
    have ihc := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt hc0
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.evalVal, SymTerm.eval, Option.bind_eq_bind, iha]
      cases ha : a.eval (intEnvAllowed allowed env) with
      | none => rfl
      | some za =>
        simp only [Option.map_some, Option.bind_some, Val.int.injEq]
        split_ifs <;> [exact ihb; exact ihc]
    · have hfSpec : ∀ x y z, (SymTerm.app3 f x y z).evalVal env M0 =
          (x.evalVal env M0).bind fun vx => (y.evalVal env M0).bind fun vy =>
            (z.evalVal env M0).bind fun vz => f.evalVal vx vy vz := by
        cases f <;> try (exact absurd rfl hselp) <;> try (exact absurd rfl (hred _ _))
        all_goals (try simp [Fn3.isData] at hd; done)
        all_goals (intro _ _ _; rfl)
      have hfEval : ∀ x y z, (SymTerm.app3 f x y z).eval (intEnvAllowed allowed env) =
          (x.eval (intEnvAllowed allowed env)).bind fun vx => (y.eval (intEnvAllowed allowed env)).bind fun vy =>
            (z.eval (intEnvAllowed allowed env)).bind fun vz => f.eval vx vy vz := by
        cases f <;> try (exact absurd rfl hselp) <;> try (exact absurd rfl (hred _ _))
        all_goals (intro _ _ _; rfl)
      rw [hfSpec, hfEval, iha, ihb, ihc]
      cases ha : a.eval (intEnvAllowed allowed env) with
      | none => rfl
      | some za =>
        cases hb : b.eval (intEnvAllowed allowed env) with
        | none => rfl
        | some zb =>
          cases hc : c.eval (intEnvAllowed allowed env) with
          | none => rfl
          | some zc =>
            simp only [Option.map_some, Option.bind_some]
            exact Fn3.evalVal_int hd za zb zc

private theorem eval_substBound_pureInt {allowed : List Var} {env : Var → Option ℤ}
    {k : Nat} {c : ℤ} :
    ∀ {t : SymTerm} {z : ℤ}, isPureIntOver allowed t = true →
      t.eval (fun v => if v == .bound k then some c else env v) = some z →
      (substBound k c t).eval env = some z := by
  intro t
  induction t with
  | const n => intro z _ hev; simpa [substBound, SymTerm.eval] using hev
  | var v =>
    intro z _ hev
    simp only [substBound]
    by_cases hvk : v == .bound k
    · simp only [hvk, ↓reduceIte, SymTerm.eval] at hev ⊢; exact hev
    · simp only [hvk, Bool.false_eq_true, ↓reduceIte, SymTerm.eval] at hev ⊢; exact hev
  | unknown => intro z ht _; simp [isPureIntOver] at ht
  | app1 f a iha =>
    intro z ht hev
    simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at ht
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    obtain ⟨za, hza, hf⟩ := hev
    have hza' := iha ht.2 hza
    simp only [substBound]
    rw [SymTerm.eval_mk1]
    simp only [SymTerm.eval, Option.bind_eq_bind, hza', Option.bind_some]
    rw [Fn1.evalIn_of_not_isData _ (by simp [ht.1])] at hf
    rw [Fn1.evalIn_of_not_isData env (by simp [ht.1])]
    exact hf
  | app2 f a b iha ihb =>
    intro z ht hev
    obtain ⟨_, _, hnp, ha0, hb0⟩ := isPureIntOver_app2 ht
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    obtain ⟨za, hza, zb, hzb, hf⟩ := hev
    have hza' := iha ha0 hza
    have hzb' := ihb hb0 hzb
    simp only [substBound]
    rw [SymTerm.eval_mk2_of_not_pbin env hnp]
    simp [SymTerm.eval, hza', hzb', hf]
  | app3 f a b d iha ihb ihd =>
    intro z ht hev
    obtain ⟨_, hred, ha0, hb0, hd0⟩ := isPureIntOver_app3 ht
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨za, hza, hbr⟩ := hev
      have hza' := iha ha0 hza
      simp only [substBound]
      apply SymTerm.eval_mk3
      simp only [SymTerm.eval, Option.bind_eq_bind, hza', Option.bind_some]
      split_ifs at hbr ⊢
      · exact ihb hb0 hbr
      · exact ihd hd0 hbr
    · have hfEval : ∀ (e' : Var → Option ℤ) x y w, (SymTerm.app3 f x y w).eval e' =
          (x.eval e').bind fun vx => (y.eval e').bind fun vy => (w.eval e').bind fun vw => f.eval vx vy vw := by
        cases f <;> try (exact absurd rfl hselp) <;> try (exact absurd rfl (hred _ _))
        all_goals (intro _ _ _ _; rfl)
      rw [hfEval] at hev
      simp only [Option.bind_eq_some_iff] at hev
      obtain ⟨za, hza, zb, hzb, zd, hzd, hf⟩ := hev
      have hza' := iha ha0 hza
      have hzb' := ihb hb0 hzb
      have hzd' := ihd hd0 hzd
      simp only [substBound]
      apply SymTerm.eval_mk3
      rw [hfEval]
      simp [hza', hzb', hzd', hf]

private theorem hwVal_of_eval_allowed {allowed : List Var} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {t : SymTerm} {z : ℤ}, t.eval (intEnvAllowed allowed env) = some z →
      t.hwVal unspecified env M0 = some (.int z) := by
  intro t
  induction t with
  | const c => intro z h; simp only [SymTerm.eval, Option.some.injEq] at h; simp [SymTerm.hwVal, h]
  | var v =>
    intro z h
    simp only [SymTerm.eval, intEnvAllowed] at h
    split at h
    · split at h
      · cases h
      · cases h' : env v with
        | none => simp [h'] at h
        | some val => cases val <;> simp_all [SymTerm.hwVal]
    · cases h
  | unknown => intro z h; simp [SymTerm.eval] at h
  | app1 f a iha =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, hf⟩ := h
    simp only [SymTerm.hwVal, iha hza, Option.bind_eq_bind, Option.bind_some]
    cases hd : f.isData
    · have hr : f.rounds = false := by cases f <;> simp [Fn1.isData, Fn1.rounds] at hd ⊢
      rw [Fn1.evalIn_of_not_isData _ (by simp [hd])] at hf
      have hev : f.evalVal M0 (.int za) = some (.int z) := by rw [Fn1.evalVal_int hd, hf, Option.map_some]
      exact fn1_hwEvalWithInf_of_some (by rw [fn1_hwEval_of_rounds_false unspecified M0 f hr, hev])
    · cases f with
      | initCell w => simp [Fn1.evalIn, intEnvAllowed] at hf
      | _ => rw [Fn1.evalIn_of_ne _ (by intro w hc; cases hc), Fn1.eval_of_isData hd] at hf; cases hf
  | app2 f a b iha ihb =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, zb, hzb, hf⟩ := h
    have hnotMma : f ≠ .mmaAcc := by intro hc; subst hc; simp [Fn2.eval] at hf
    have hfHw : (SymTerm.app2 f a b).hwVal unspecified env M0 =
        (a.hwVal unspecified env M0).bind fun vx => (b.hwVal unspecified env M0).bind fun vy =>
          f.hwEvalWithInf unspecified env M0 vx vy := by
      cases f <;> try (exact absurd rfl hnotMma)
      all_goals rfl
    rw [hfHw, iha hza, ihb hzb]
    simp only [Option.bind_some]
    cases hd : f.isData
    · have hr : f.rounds = false := fn2_rounds_of_not_isData hd
      have hev : f.evalVal env M0 (.int za) (.int zb) = some (.int z) := by
        rw [Fn2.evalVal_int hd (fun s w hc => by subst hc; simp [Fn2.eval] at hf), hf, Option.map_some]
      exact fn2_hwEvalWithInf_of_some (by rw [fn2_hwEval_of_rounds_false unspecified env M0 f hr, hev])
    · cases f with
      | zbin op t =>
        simp only [Fn2.eval] at hf
        exact fn2_hwEvalWithInf_of_some (by simp [Fn2.hwEval, Fn2.evalVal, hf])
      | zcmp c =>
        simp only [Fn2.eval, Option.some.injEq] at hf; subst hf
        exact fn2_hwEvalWithInf_of_some (by simp [Fn2.hwEval, Fn2.evalVal])
      | _ => rw [Fn2.eval_of_isData hd rfl] at hf; cases hf
  | app3 f a b c iha ihb ihc =>
    intro z h
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, hbr⟩ := h
      simp only [SymTerm.hwVal, iha hza, Option.bind_eq_bind, Option.bind_some, Val.int.injEq]
      split_ifs at hbr ⊢
      · exact ihb hbr
      · exact ihc hbr
    · have hfEval : (SymTerm.app3 f a b c).eval (intEnvAllowed allowed env) =
          (a.eval (intEnvAllowed allowed env)).bind fun vx => (b.eval (intEnvAllowed allowed env)).bind fun vy =>
            (c.eval (intEnvAllowed allowed env)).bind fun vz => f.eval vx vy vz := by
        cases f <;> try (exact absurd rfl hselp)
        all_goals rfl
      rw [hfEval] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, zb, hzb, zc, hzc, hf⟩ := h
      have hd : f.isData = false := by cases f <;> simp [Fn3.isData, Fn3.eval] at hf ⊢
      have hr : f.rounds = false := fn3_rounds_of_not_isData hd
      have hfHw : (SymTerm.app3 f a b c).hwVal unspecified env M0 =
          (a.hwVal unspecified env M0).bind fun vx => (b.hwVal unspecified env M0).bind fun vy =>
            (c.hwVal unspecified env M0).bind fun vz => f.hwEvalWithInf vx vy vz := by
        cases f <;> first | exact absurd rfl hselp | (simp [Fn3.eval] at hf; done) | rfl
      rw [hfHw, iha hza, ihb hzb, ihc hzc]
      simp only [Option.bind_some]
      have hev : f.evalVal (.int za : Val 𝕜) (.int zb) (.int zc) = some (.int z) := by
        rw [Fn3.evalVal_int hd, hf, Option.map_some]
      exact fn3_hwEvalWithInf_of_some (by rw [fn3_hwEval_of_rounds_false f hr, hev])

private theorem shiftVal_of_eval_allowed {sites : List Nat} {allowed : List Var}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hEnvEq : intEnvAllowed allowed envS = intEnvAllowed allowed envHw) :
    ∀ {t : SymTerm} {z : ℤ}, t.eval (intEnvAllowed allowed envS) = some z →
      shiftVal sites unspecified envS envHw M0 t = some (.int z) := by
  intro t
  induction t with
  | const c => intro z h; simp only [SymTerm.eval, Option.some.injEq] at h; simp [shiftVal, readExpShift, shiftEvalVal, h]
  | var v =>
    intro z h
    simp only [SymTerm.eval, intEnvAllowed] at h
    split at h
    · split at h
      · cases h
      · cases h' : envS v with
        | none => simp [h'] at h
        | some val => cases val <;> simp_all [shiftVal, readExpShift, shiftEvalVal]
    · cases h
  | unknown => intro z h; simp [SymTerm.eval] at h
  | app1 f a iha =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, hf⟩ := h
    cases hd : f.isData
    · by_cases hAss : ∃ s, f = .assumed s
      · obtain ⟨s, rfl⟩ := hAss
        simp only [Fn1.evalIn, Fn1.eval, Option.some.injEq] at hf; subst hf
        by_cases hs : sites.contains s = true
        · have hShAss : shiftVal sites unspecified envS envHw M0 (.app1 (.assumed s) a) =
              a.hwVal unspecified envHw M0 := by
            simp only [shiftVal, readExpShift_assumed_mem hs, shiftEvalVal, hs, ↓reduceIte]
          rw [hShAss]
          have hzaH : a.eval (intEnvAllowed allowed envHw) = some za := by rwa [← hEnvEq]
          exact hwVal_of_eval_allowed (unspecified := unspecified) (M0 := M0) hzaH
        · have hsf : sites.contains s = false := Bool.eq_false_iff.mpr hs
          have hns : isShiftSiteNode sites (.app1 (.assumed s) a) = false := by simp only [isShiftSiteNode, hsf]
          simp only [shiftVal, readExpShift_of_readsMath_false (t := .app1 (.assumed s) a) rfl hns,
            readExpShiftChildren, shiftEvalVal, hsf, Bool.false_eq_true, ↓reduceIte]
          exact iha hza
      · have hnm : readsMath (.app1 f a) = false := by cases f <;> simp [Fn1.isData, readsMath] at hd ⊢
        have hns : isShiftSiteNode sites (.app1 f a) = false := by
          cases f with
          | assumed s => exact (hAss ⟨s, rfl⟩).elim
          | _ => rfl
        rw [Fn1.evalIn_of_not_isData _ (by simp [hd])] at hf
        have hev : f.evalVal M0 (.int za) = some (.int z) := by rw [Fn1.evalVal_int hd, hf, Option.map_some]
        simp only [shiftVal, readExpShift_of_readsMath_false hnm hns, readExpShiftChildren]
        cases f with
        | assumed s => exact (hAss ⟨s, rfl⟩).elim
        | _ =>
          simp only [shiftEvalVal, Option.bind_eq_bind]
          change (shiftVal sites unspecified envS envHw M0 a).bind (Fn1.evalVal M0 _) = some (.int z)
          rw [iha hza, Option.bind_some, hev]
    · cases f with
      | initCell w => simp [Fn1.evalIn, intEnvAllowed] at hf
      | _ => rw [Fn1.evalIn_of_ne _ (by intro w hc; cases hc), Fn1.eval_of_isData hd] at hf; cases hf
  | app2 f a b iha ihb =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, zb, hzb, hf⟩ := h
    cases hd : f.isData
    · have hnm : readsMath (.app2 f a b) = false := by cases f <;> simp [Fn2.isData, readsMath] at hd ⊢
      have hev : f.evalVal envS M0 (.int za) (.int zb) = some (.int z) := by
        rw [Fn2.evalVal_int hd (fun s w hc => by subst hc; simp [Fn2.eval] at hf), hf, Option.map_some]
      simp only [shiftVal, readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren, shiftEvalVal,
        Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 a).bind (fun va =>
        (shiftVal sites unspecified envS envHw M0 b).bind (f.evalVal envS M0 va)) = some (.int z)
      rw [iha hza, ihb hzb, Option.bind_some, Option.bind_some, hev]
    · cases f with
      | zbin op t =>
        simp only [Fn2.eval] at hf
        simp only [shiftVal, readExpShift_of_readsMath_false (t := .app2 (.zbin op t) a b) rfl rfl,
          readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
        change (shiftVal sites unspecified envS envHw M0 a).bind (fun va =>
          (shiftVal sites unspecified envS envHw M0 b).bind (Fn2.evalVal envS M0 (.zbin op t) va)) = some (.int z)
        rw [iha hza, ihb hzb, Option.bind_some, Option.bind_some]
        simp [Fn2.evalVal, hf]
      | zcmp c =>
        simp only [Fn2.eval, Option.some.injEq] at hf; subst hf
        simp only [shiftVal, readExpShift_of_readsMath_false (t := .app2 (.zcmp c) a b) rfl rfl,
          readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
        change (shiftVal sites unspecified envS envHw M0 a).bind (fun va =>
          (shiftVal sites unspecified envS envHw M0 b).bind (Fn2.evalVal envS M0 (.zcmp c) va)) = _
        rw [iha hza, ihb hzb, Option.bind_some, Option.bind_some]
        simp [Fn2.evalVal]
      | _ => rw [Fn2.eval_of_isData hd rfl] at hf; cases hf
  | app3 f a b c iha ihb ihc =>
    intro z h
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, hbr⟩ := h
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp a b c) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 a).bind (fun vc =>
        if vc = .int 1 then shiftVal sites unspecified envS envHw M0 b else shiftVal sites unspecified envS envHw M0 c) = some (.int z)
      rw [iha hza, Option.bind_some]
      simp only [Val.int.injEq]
      split_ifs at hbr ⊢
      · exact ihb hbr
      · exact ihc hbr
    · have hfEval : (SymTerm.app3 f a b c).eval (intEnvAllowed allowed envS) =
          (a.eval (intEnvAllowed allowed envS)).bind fun vx => (b.eval (intEnvAllowed allowed envS)).bind fun vy =>
            (c.eval (intEnvAllowed allowed envS)).bind fun vz => f.eval vx vy vz := by
        cases f <;> try (exact absurd rfl hselp)
        all_goals rfl
      rw [hfEval] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, zb, hzb, zc, hzc, hf⟩ := h
      have hd : f.isData = false := by cases f <;> simp [Fn3.isData, Fn3.eval] at hf ⊢
      have hnm : readsMath (.app3 f a b c) = false := by cases f <;> simp [Fn3.isData, readsMath] at hd ⊢
      have hShApp3 : shiftVal sites unspecified envS envHw M0 (.app3 f a b c) =
          (shiftVal sites unspecified envS envHw M0 a).bind fun vx =>
            (shiftVal sites unspecified envS envHw M0 b).bind fun vy =>
              (shiftVal sites unspecified envS envHw M0 c).bind fun vz => f.evalVal vx vy vz := by
        cases f <;> first | exact absurd rfl hselp | (simp [Fn3.eval] at hf; done) |
          (simp only [shiftVal, readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]; try rfl)
      rw [hShApp3, iha hza, ihb hzb, ihc hzc]
      simp only [Option.bind_some]
      rw [Fn3.evalVal_int hd, hf, Option.map_some]

theorem hwVal_substBound_pureInt {allowed : List Var} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, env v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} (ht : isPureIntOver allowed t = true)
    {z : ℤ} (hev : t.evalVal (fun v => if v == .bound k then some (.int c) else env v) M0 = some (.int z)) :
    (substBound k c t).hwVal unspecified env M0 = some (.int z) := by
  have hIntExt : ∀ v ∈ allowed, ∀ val, (if v == .bound k then some (.int c) else env v) = some val →
      ∃ zv : ℤ, val = .int zv := by
    intro v hv val hval
    by_cases hvk : v = .bound k
    · subst hvk; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hval; exact ⟨c, hval.symm⟩
    · simp only [beq_iff_eq, hvk, ↓reduceIte] at hval; exact hInt v hv hvk val hval
  rw [evalVal_eq_map_eval_of_pureIntOver hNoCell hIntExt ht] at hev
  obtain ⟨z', he, hval⟩ := Option.map_eq_some_iff.mp hev
  cases hval
  have hEnvEq : ∀ v ∈ allowed, intEnvAllowed allowed (fun v => if v == .bound k then some (.int c) else env v) v =
      (if v == .bound k then some c else intEnvAllowed allowed env v) := by
    intro v hv
    have hmem : allowed.contains v = true := List.contains_iff_mem.mpr hv
    rw [intEnvAllowed_of_mem hmem (hNoCell v hv), intEnvAllowed_of_mem hmem (hNoCell v hv)]
    by_cases hvk : (v == .bound k) = true <;> simp [hvk]
  have hEvalEq : t.eval (intEnvAllowed allowed (fun v => if v == .bound k then some (.int c) else env v)) =
      t.eval (fun v => if v == .bound k then some c else intEnvAllowed allowed env v) := by
    have hgo : ∀ {u : SymTerm}, isPureIntOver allowed u = true →
        u.eval (intEnvAllowed allowed (fun v => if v == .bound k then some (.int c) else env v)) =
        u.eval (fun v => if v == .bound k then some c else intEnvAllowed allowed env v) := by
      intro u hu
      induction u with
      | const _ => rfl
      | var v => exact hEnvEq v (List.contains_iff_mem.mp hu)
      | unknown => simp [isPureIntOver] at hu
      | app1 f a iha =>
        simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at hu
        simp only [SymTerm.eval, iha hu.2]
        cases a.eval (fun v => if v == .bound k then some c else intEnvAllowed allowed env v) with
        | none => rfl
        | some za =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [Fn1.evalIn_of_not_isData _ (by simp [hu.1]), Fn1.evalIn_of_not_isData _ (by simp [hu.1])]
      | app2 f a b iha ihb =>
        obtain ⟨_, _, _, ha0, hb0⟩ := isPureIntOver_app2 hu
        simp only [SymTerm.eval, iha ha0, ihb hb0]
      | app3 f a b d iha ihb ihd =>
        obtain ⟨_, hred, ha0, hb0, hd0⟩ := isPureIntOver_app3 hu
        cases f <;> try (exact absurd rfl (hred _ _))
        all_goals simp only [SymTerm.eval, iha ha0, ihb hb0, ihd hd0]
    exact hgo ht
  rw [hEvalEq] at he
  exact hwVal_of_eval_allowed (eval_substBound_pureInt (allowed := allowed) (env := intEnvAllowed allowed env) ht he)

theorem shiftVal_substBound_pureInt {sites : List Nat} {allowed : List Var} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, envHw v = some val → ∃ z : ℤ, val = .int z)
    (hEnvEq : intEnvAllowed allowed envS = intEnvAllowed allowed envHw)
    {t : SymTerm} (ht : isPureIntOver allowed t = true)
    {z : ℤ} (hev : t.evalVal (fun v => if v == .bound k then some (.int c) else envHw v) M0 = some (.int z)) :
    shiftVal sites unspecified envS envHw M0 (substBound k c t) = some (.int z) := by
  have hIntExt : ∀ v ∈ allowed, ∀ val, (if v == .bound k then some (.int c) else envHw v) = some val →
      ∃ zv : ℤ, val = .int zv := by
    intro v hv val hval
    by_cases hvk : v = .bound k
    · subst hvk; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hval; exact ⟨c, hval.symm⟩
    · simp only [beq_iff_eq, hvk, ↓reduceIte] at hval; exact hInt v hv hvk val hval
  rw [evalVal_eq_map_eval_of_pureIntOver hNoCell hIntExt ht] at hev
  obtain ⟨z', he, hval⟩ := Option.map_eq_some_iff.mp hev
  cases hval
  have hEvalEq : t.eval (intEnvAllowed allowed (fun v => if v == .bound k then some (.int c) else envHw v)) =
      t.eval (fun v => if v == .bound k then some c else intEnvAllowed allowed envS v) := by
    rw [hEnvEq]
    have hgo : ∀ {u : SymTerm}, isPureIntOver allowed u = true →
        u.eval (intEnvAllowed allowed (fun v => if v == .bound k then some (.int c) else envHw v)) =
        u.eval (fun v => if v == .bound k then some c else intEnvAllowed allowed envHw v) := by
      intro u hu
      induction u with
      | const _ => rfl
      | var v =>
        have hmem : allowed.contains v = true := hu
        have hv : v ∈ allowed := List.contains_iff_mem.mp hmem
        simp only [SymTerm.eval]
        rw [intEnvAllowed_of_mem hmem (hNoCell v hv), intEnvAllowed_of_mem hmem (hNoCell v hv)]
        by_cases hvk : (v == .bound k) = true <;> simp [hvk]
      | unknown => simp [isPureIntOver] at hu
      | app1 f a iha =>
        simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at hu
        simp only [SymTerm.eval, iha hu.2]
        cases a.eval (fun v => if v == .bound k then some c else intEnvAllowed allowed envHw v) with
        | none => rfl
        | some za =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [Fn1.evalIn_of_not_isData _ (by simp [hu.1]), Fn1.evalIn_of_not_isData _ (by simp [hu.1])]
      | app2 f a b iha ihb =>
        obtain ⟨_, _, _, ha0, hb0⟩ := isPureIntOver_app2 hu
        simp only [SymTerm.eval, iha ha0, ihb hb0]
      | app3 f a b d iha ihb ihd =>
        obtain ⟨_, hred, ha0, hb0, hd0⟩ := isPureIntOver_app3 hu
        cases f <;> try (exact absurd rfl (hred _ _))
        all_goals simp only [SymTerm.eval, iha ha0, ihb hb0, ihd hd0]
    exact hgo ht
  rw [hEvalEq] at he
  exact shiftVal_of_eval_allowed hEnvEq (eval_substBound_pureInt (allowed := allowed) (env := intEnvAllowed allowed envS) ht he)

theorem indexInts_substBound_pureInt {allowed : List Var} {env : Var → Option (Val 𝕜)}
    {k : Nat} {c : ℤ} :
    ∀ {t : SymTerm} {isv : List ℤ}, isPureIntIdxList allowed t = true →
      t.indexInts (fun v => if v == .bound k then some (.int c) else env v) = some isv →
      (substBound k c t).indexInts env = some isv := by
  intro t
  induction t with
  | const z =>
    intro isv ht hi
    cases z with
    | ofNat n =>
      cases n with
      | zero => simpa [substBound, SymTerm.indexInts] using hi
      | succ _ => change false = true at ht; cases ht
    | negSucc _ => change false = true at ht; cases ht
  | app2 f a b _ ihb =>
    intro isv ht hi
    cases f with
    | idxCons =>
      simp only [isPureIntIdxList, Bool.and_eq_true] at ht
      simp only [SymTerm.indexInts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hi
      obtain ⟨za, hza, rest, hrest, rfl⟩ := hi
      have hRest' := ihb ht.2 hrest
      have hza' : (substBound k c a).eval (fun v => match env v with | some (.int z) => some z | _ => none) = some za := by
        apply eval_substBound_pureInt (allowed := allowed) ht.1
        convert hza using 2
        funext v
        by_cases hvk : v == .bound k
        · simp [hvk]
        · simp only [hvk, Bool.false_eq_true, ↓reduceIte]
          cases env v with
          | none => rfl
          | some val => cases val <;> rfl
      have hNotUnkA : substBound k c a ≠ .unknown := by
        intro h; rw [h] at hza'; simp [SymTerm.eval] at hza'
      have hNotUnkB : substBound k c b ≠ .unknown := by
        intro h; rw [h] at hRest'; simp [SymTerm.indexInts] at hRest'
      have hmk : SymTerm.mk2 .idxCons (substBound k c a) (substBound k c b) =
          .app2 .idxCons (substBound k c a) (substBound k c b) := by
        unfold SymTerm.mk2
        split <;> simp_all [Fn2.eval, Fn2.isData]
      simp only [substBound, hmk, SymTerm.indexInts, Option.bind_eq_bind, hRest', Option.bind_some, Option.pure_def]
      calc ((substBound k c a).eval (fun v => match env v with | some (.int z) => some z | _ => none)).bind
            (fun z => some (z :: rest))
          = (some za).bind (fun z => some (z :: rest)) := by congr 1
        _ = some (za :: rest) := rfl
    | _ => simp [isPureIntIdxList] at ht
  | _ => intro _ ht _; simp [isPureIntIdxList] at ht

def isSubstCall (allowed : List Var) : SymTerm → Bool
  | .app3 (.wgElemOf _ _ _) tA kA nA =>
    isPureIntOver allowed tA && isPureIntOver allowed kA && isPureIntOver allowed nA
  | .app3 (.familyReadOf _ _ _) tA kA iA =>
    isPureIntOver allowed tA && isPureIntOver allowed kA && isPureIntIdxList allowed iA
  | .app2 (.readOf _ _ _) tA kA =>
    isPureIntOver allowed tA && isPureIntOver allowed kA
  | _ => false

def isSubstSafe (allowed : List Var) : SymTerm → Bool
  | .app1 (.cvtData none m (.flt .f32) (.flt ty) dw sw) a =>
    (m == {}) && (ty == .bf16 || ty == .f16) && dw == FTy.f32.width && sw == ty.width && isSubstCall allowed a
  | t => isSubstCall allowed t

private theorem substBound_ne_unknown_of_hwVal_some {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm} {v : Val 𝕜}
    (h : t.hwVal unspecified env M0 = some v) : t ≠ .unknown := by
  intro hu; subst hu; simp [SymTerm.hwVal] at h

private theorem substBound_ne_unknown_of_shiftVal_some {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm} {v : Val 𝕜}
    (h : shiftVal sites unspecified envS envHw M0 t = some v) : t ≠ .unknown := by
  intro hu; subst hu; simp [shiftVal, readExpShift, shiftEvalVal] at h

private theorem hwVal_substBound_call {allowed : List Var} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, env v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} {vH : Val 𝕜} (ht : isSubstCall allowed t = true)
    (hhw : t.hwVal unspecified (fun v => if v == .bound k then some (.int c) else env v) M0 = some vH) :
    (substBound k c t).hwVal unspecified env M0 = some vH ∧
    (∀ srcTy dw sw, SymTerm.mk1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t) =
      .app1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t)) := by
  set env' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int c) else env v
  have hIntExt : ∀ v ∈ allowed, ∀ val, env' v = some val → ∃ zv : ℤ, val = .int zv := by
    intro v hv val hval
    by_cases hvk : v = .bound k
    · subst hvk; simp only [env', beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hval; exact ⟨c, hval.symm⟩
    · have hne : (v == .bound k) = false := Bool.eq_false_iff.mpr (by simpa using hvk)
      simp only [env', hne, Bool.false_eq_true, ↓reduceIte] at hval
      exact hInt v hv hvk val hval
  cases t with
  | app2 f a b =>
    cases f with
    | readOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1),
        hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.2), Option.bind_eq_bind] at hhw
      cases ha : a.evalVal env' M0 with
      | none => simp [ha] at hhw
      | some va =>
        cases hb : b.evalVal env' M0 with
        | none => simp [ha, hb] at hhw
        | some vb =>
          simp only [ha, hb, Option.bind_some] at hhw
          have haMap := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hIntExt ht.1
          have hbMap := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hIntExt ht.2
          rw [ha] at haMap; rw [hb] at hbMap
          cases haE : a.eval (intEnvAllowed allowed env') with
          | none => simp [haE] at haMap
          | some tv =>
            cases hbE : b.eval (intEnvAllowed allowed env') with
            | none => simp [hbE] at hbMap
            | some kv =>
              simp only [haE, Option.map_some, Option.some.injEq] at haMap; subst haMap
              simp only [hbE, Option.map_some, Option.some.injEq] at hbMap; subst hbMap
              have ha' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1 ha
              have hb' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.2 hb
              have hna := substBound_ne_unknown_of_hwVal_some ha'
              have hnb := substBound_ne_unknown_of_hwVal_some hb'
              have hmk : SymTerm.mk2 (.readOf g s p) (substBound k c a) (substBound k c b) =
                  .app2 (.readOf g s p) (substBound k c a) (substBound k c b) := by
                unfold SymTerm.mk2; split <;> simp_all [Fn2.eval, Fn2.isData]
              refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
              simp only [substBound, hmk, SymTerm.hwVal, ha', hb', Option.bind_eq_bind, Option.bind_some]
              have hne : (Var.readHwAt g s p tv kv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
              simpa [Fn2.hwEvalWithInf, Fn2.hwEval, env', hne] using hhw
    | _ => simp [isSubstCall] at ht
  | app3 f a b d =>
    cases f with
    | wgElemOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1.1),
        hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1.2),
        hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.2), Option.bind_eq_bind] at hhw
      cases ha : a.evalVal env' M0 with
      | none => simp [ha] at hhw
      | some va =>
        cases hb : b.evalVal env' M0 with
        | none => simp [ha, hb] at hhw
        | some vb =>
          cases hd : d.evalVal env' M0 with
          | none => simp [ha, hb, hd] at hhw
          | some vd =>
            simp only [ha, hb, hd, Option.bind_some] at hhw
            cases va <;> try (simp at hhw; done)
            cases vb <;> try (simp at hhw; done)
            cases vd <;> try (simp at hhw; done)
            rename_i tv kv nv
            have ha' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1.1 ha
            have hb' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1.2 hb
            have hd' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.2 hd
            have hna := substBound_ne_unknown_of_hwVal_some ha'
            have hnb := substBound_ne_unknown_of_hwVal_some hb'
            have hnd := substBound_ne_unknown_of_hwVal_some hd'
            have hmk : SymTerm.mk3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) =
                .app3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) := by
              unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
            simp only [substBound, hmk, SymTerm.hwVal, ha', hb', hd', Option.bind_eq_bind, Option.bind_some]
            have hne : (Var.wgElemHwAt g s p tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
            simpa [env', hne] using hhw
    | familyReadOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1.1),
        hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1.2), Option.bind_eq_bind] at hhw
      cases ha : a.evalVal env' M0 with
      | none => simp [ha] at hhw
      | some va =>
        cases hb : b.evalVal env' M0 with
        | none => simp [ha, hb] at hhw
        | some vb =>
          cases hd : d.indexInts env' with
          | none => simp [ha, hb, hd] at hhw
          | some isv =>
            simp only [ha, hb, hd, Option.bind_some] at hhw
            cases va <;> try (simp at hhw; done)
            cases vb <;> try (simp at hhw; done)
            rename_i tv kv
            have ha' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1.1 ha
            have hb' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1.2 hb
            have hd' := indexInts_substBound_pureInt (allowed := allowed) ht.2 hd
            have hna := substBound_ne_unknown_of_hwVal_some ha'
            have hnb := substBound_ne_unknown_of_hwVal_some hb'
            have hnd : substBound k c d ≠ .unknown := by
              intro h; rw [h] at hd'; simp [SymTerm.indexInts] at hd'
            have hmk : SymTerm.mk3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) =
                .app3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) := by
              unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
            simp only [substBound, hmk, SymTerm.hwVal, ha', hb', hd', Option.bind_eq_bind, Option.bind_some]
            have hne : (Var.familyHwAt g s p tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
            simpa [env', hne] using hhw
    | _ => simp [isSubstCall] at ht
  | _ => simp [isSubstCall] at ht

theorem hwVal_substBound_eq {allowed : List Var} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, env v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} {vH : Val 𝕜} (ht : isSubstSafe allowed t = true)
    (hhw : t.hwVal unspecified (fun v => if v == .bound k then some (.int c) else env v) M0 = some vH) :
    (substBound k c t).hwVal unspecified env M0 = some vH := by
  cases t with
  | app1 f a =>
    cases f with
    | cvtData ir m dt st dw sw =>
      cases ir with
      | some _ => simp [isSubstSafe, isSubstCall] at ht
      | none =>
        cases dt with
        | flt dstTy =>
          cases dstTy with
          | f32 =>
            cases st with
            | flt srcTy =>
              simp only [isSubstSafe, Bool.and_eq_true, beq_iff_eq] at ht
              obtain ⟨⟨⟨⟨hm, _⟩, _⟩, _⟩, hcall⟩ := ht
              subst hm
              simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hhw
              obtain ⟨va, hva, hfn⟩ := hhw
              obtain ⟨hva', hmk⟩ := hwVal_substBound_call hNoCell hInt hcall hva
              simp only [substBound, hmk srcTy dw sw, SymTerm.hwVal, hva', Option.bind_eq_bind,
                Option.bind_some, hfn]
            | _ => simp [isSubstSafe, isSubstCall] at ht
          | _ => simp [isSubstSafe, isSubstCall] at ht
        | _ => simp [isSubstSafe, isSubstCall] at ht
    | _ => simp [isSubstSafe, isSubstCall] at ht
  | app2 f a b => exact (hwVal_substBound_call hNoCell hInt ht hhw).1
  | app3 f a b d => exact (hwVal_substBound_call hNoCell hInt ht hhw).1
  | _ => simp [isSubstSafe, isSubstCall] at ht

private theorem isPureIntOver_noExactCallVars {allowed : List Var}
    (hNoEx : ∀ v ∈ allowed, isExactCallVar v = false) :
    ∀ {t : SymTerm}, isPureIntOver allowed t = true → noExactCallVars t = true
  | .const _, _ => rfl
  | .var v, h => by
    have hv := List.contains_iff_mem.mp h
    simp [noExactCallVars, hNoEx v hv]
  | .unknown, h => by simp [isPureIntOver] at h
  | .app1 _ a, h => by
    simp only [isPureIntOver, Bool.and_eq_true] at h
    simp only [noExactCallVars]
    exact isPureIntOver_noExactCallVars hNoEx h.2
  | .app2 _ a b, h => by
    obtain ⟨_, _, _, ha, hb⟩ := isPureIntOver_app2 h
    simp [noExactCallVars, isPureIntOver_noExactCallVars hNoEx ha, isPureIntOver_noExactCallVars hNoEx hb]
  | .app3 _ a b c, h => by
    obtain ⟨_, _, ha, hb, hc⟩ := isPureIntOver_app3 h
    simp [noExactCallVars, isPureIntOver_noExactCallVars hNoEx ha,
      isPureIntOver_noExactCallVars hNoEx hb, isPureIntOver_noExactCallVars hNoEx hc]

private theorem isPureIntIdxList_noRounding {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntIdxList allowed t = true → t.noRounding = true
  | .const _, _ => rfl
  | .app2 f a b, h => by
    cases f with
    | idxCons =>
      simp only [isPureIntIdxList, Bool.and_eq_true] at h
      simp [SymTerm.noRounding, Fn2.rounds, isPureIntOver_noRounding h.1, isPureIntIdxList_noRounding h.2]
    | _ => simp [isPureIntIdxList] at h
  | .var _, h | .unknown, h | .app1 _ _, h | .app3 _ _ _ _, h => by simp [isPureIntIdxList] at h

private theorem mk2_noRounding {f : Fn2} {a b : SymTerm}
    (hf : f.rounds = false) (ha : a.noRounding = true) (hb : b.noRounding = true) :
    (SymTerm.mk2 f a b).noRounding = true := by
  unfold SymTerm.mk2
  split
  · split
    · rfl
    · split_ifs <;> simp [SymTerm.noRounding, hf]
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hb
  · exact ha
  · exact hb
  · exact ha
  · split_ifs
    · simp only [SymTerm.noRounding, Bool.and_eq_true] at ha; exact ha.2
    · simp_all [SymTerm.noRounding, Fn1.rounds, Fn2.rounds]
  · split_ifs
    · rfl
    · simp [SymTerm.noRounding, Fn2.rounds, ha, hb]
  · split_ifs
    · rfl
    · rfl
    · simp [SymTerm.noRounding, Fn2.rounds, ha, hb]
  · split_ifs
    · exact ha
    · simp_all [SymTerm.noRounding, Fn1.rounds, Fn2.rounds]
  · split_ifs
    · exact ha
    · rfl
    · simp [SymTerm.noRounding, Fn2.rounds, ha, hb]
  · split_ifs
    · exact hb
    · rfl
    · simp [SymTerm.noRounding, Fn2.rounds, ha, hb]
  · split_ifs
    · rfl
    · simp [SymTerm.noRounding, hf, ha, hb]

private theorem mk3_noRounding {f : Fn3} {a b c : SymTerm}
    (hf : f.rounds = false) (ha : a.noRounding = true) (hb : b.noRounding = true) (hc : c.noRounding = true) :
    (SymTerm.mk3 f a b c).noRounding = true := by
  have hfd : ∀ {u}, SymTerm.fastDivOf? a b c = some u → u = c := by
    intro u h; unfold SymTerm.fastDivOf? at h
    split at h <;> (try cases h)
    split_ifs at h; simp only [Option.some.injEq] at h; exact h.symm
  have hfr : ∀ {u}, SymTerm.fastRemOf? a b c = some u → u = c := by
    intro u h; unfold SymTerm.fastRemOf? at h
    dsimp only at h
    split at h <;> (try cases h)
    split_ifs at h; simp only [Option.some.injEq] at h; exact h.symm
  unfold SymTerm.mk3
  split
  · split_ifs <;> assumption
  · cases h1 : SymTerm.fastDivOf? a b c with
    | some d =>
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse]
      rw [hfd h1]; exact hc
    | none =>
      cases h2 : SymTerm.fastRemOf? a b c with
      | some d =>
        simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse]
        rw [hfr h2]; exact hc
      | none =>
        simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse]
        split_ifs <;> simp [SymTerm.noRounding, hf, ha, hb, hc]
  · split
    · rfl
    · split_ifs <;> simp [SymTerm.noRounding, hf]
  · split_ifs
    · rfl
    · exact mk2_noRounding rfl rfl hc
  · split_ifs
    · rfl
    · simp [SymTerm.noRounding, hf, hc]
    · exact mk2_noRounding rfl rfl hc
  · split_ifs
    · rfl
    · simp [SymTerm.noRounding, hf, ha, hb, hc]

private theorem mk1_noRounding {f : Fn1} {a : SymTerm}
    (hf : f.rounds = false) (ha : a.noRounding = true) :
    (SymTerm.mk1 f a).noRounding = true := by
  have hZext : ∀ {t u : SymTerm}, t.noRounding = true → SymTerm.zextOf? t = some u → u.noRounding = true := by
    intro t u ht hz; unfold SymTerm.zextOf? at hz
    split at hz
    · simp only [Option.some.injEq] at hz; subst hz; simp only [SymTerm.noRounding, Bool.and_eq_true] at ht; exact ht.2
    · cases hz
  have hShifted : ∀ {t u : SymTerm}, t.noRounding = true → SymTerm.shiftedOf? t = some u → u.noRounding = true := by
    intro t u ht hs; unfold SymTerm.shiftedOf? at hs
    split at hs
    · simp only [SymTerm.noRounding, Bool.and_eq_true] at ht; exact hZext ht.1.2 hs
    · cases hs
  have hPair : ∀ {x y u v : SymTerm}, x.noRounding = true → y.noRounding = true →
      SymTerm.pairOfOr x y = some (u, v) → u.noRounding = true ∧ v.noRounding = true := by
    intro x y u v hx hy hp
    unfold SymTerm.pairOfOr at hp
    cases hz1 : SymTerm.zextOf? x <;> cases hs1 : SymTerm.shiftedOf? y <;> simp [hz1, hs1] at hp
    · cases hs2 : SymTerm.shiftedOf? x <;> cases hz2 : SymTerm.zextOf? y <;> simp [hs2, hz2] at hp
      obtain ⟨rfl, rfl⟩ := hp; exact ⟨hZext hy hz2, hShifted hx hs2⟩
    · cases hs2 : SymTerm.shiftedOf? x <;> cases hz2 : SymTerm.zextOf? y <;> simp [hs2, hz2] at hp
      obtain ⟨rfl, rfl⟩ := hp; exact ⟨hZext hy hz2, hShifted hx hs2⟩
    · cases hs2 : SymTerm.shiftedOf? x <;> cases hz2 : SymTerm.zextOf? y <;> simp [hs2, hz2] at hp
      obtain ⟨rfl, rfl⟩ := hp; exact ⟨hZext hy hz2, hShifted hx hs2⟩
    · obtain ⟨rfl, rfl⟩ := hp; exact ⟨hZext hx hz1, hShifted hy hs1⟩
  unfold SymTerm.mk1
  split
  · split
    · rfl
    · split_ifs <;> simp [SymTerm.noRounding, hf]
  · rfl
  · rename_i q x y
    simp only [SymTerm.noRounding, Bool.and_eq_true] at ha
    unfold SymTerm.halfOfPack; dsimp only
    split
    · split_ifs <;> simp [SymTerm.noRounding, Fn1.rounds, Fn2.rounds, ha.1.2, ha.2]
    · split_ifs <;> simp [SymTerm.noRounding, Fn1.rounds, Fn2.rounds, ha.1.2, ha.2]
    · simp [SymTerm.noRounding, hf, Fn2.rounds, ha.1.2, ha.2]
  · rename_i t x y
    simp only [SymTerm.noRounding, Bool.and_eq_true] at ha
    unfold SymTerm.halfOfOr
    cases hp : SymTerm.pairOfOr x y with
    | none => simp [SymTerm.noRounding, hf, Fn2.rounds, ha.1.2, ha.2]
    | some uv =>
      obtain ⟨hu, hv⟩ := hPair ha.1.2 ha.2 hp
      cases uv with
      | mk u v =>
        dsimp only at hu hv ⊢
        cases f with
        | lo pk =>
          cases pk with
          | b64 => dsimp only; split_ifs <;> simp [SymTerm.noRounding, Fn1.rounds, Fn2.rounds, ha.1.2, ha.2, hu]
          | _ => simp [SymTerm.noRounding, Fn1.rounds, Fn2.rounds, ha.1.2, ha.2]
        | hi pk =>
          cases pk with
          | b64 => dsimp only; split_ifs <;> simp [SymTerm.noRounding, Fn1.rounds, Fn2.rounds, ha.1.2, ha.2, hv]
          | _ => simp [SymTerm.noRounding, Fn1.rounds, Fn2.rounds, ha.1.2, ha.2]
        | _ => simp [SymTerm.noRounding, hf, Fn2.rounds, ha.1.2, ha.2]
  · simp [SymTerm.noRounding, Fn2.rounds] at ha
  · simp [SymTerm.noRounding, Fn3.rounds] at ha
  · simp [SymTerm.noRounding, Fn1.rounds] at ha
  · rename_i g x
    simp only [SymTerm.noRounding, Bool.and_eq_true] at ha
    split_ifs
    · exact ha.2
    · simp [SymTerm.noRounding, hf, ha.1, ha.2]
  · simp [SymTerm.noRounding, hf, ha]

private theorem substBound_idxList_noRounding {allowed : List Var} {k : Nat} {c : ℤ} :
    ∀ {t : SymTerm}, isPureIntIdxList allowed t = true → (substBound k c t).noRounding = true := by
  intro t
  induction t with
  | const z =>
    intro h
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => change false = true at h; cases h
    | negSucc _ => change false = true at h; cases h
  | app2 f a b _ ihb =>
    intro h
    cases f with
    | idxCons =>
      simp only [isPureIntIdxList, Bool.and_eq_true] at h
      have haNr : (substBound k c a).noRounding = true := by
        have hgo : ∀ {u : SymTerm}, isPureIntOver allowed u = true → (substBound k c u).noRounding = true := by
          intro u
          induction u with
          | const _ => intro _; rfl
          | var v => intro _; simp only [substBound]; split <;> rfl
          | unknown => intro hu; simp [isPureIntOver] at hu
          | app1 g x ihx =>
            intro hu
            simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at hu
            have hnr : g.rounds = false := by cases g <;> simp [Fn1.isData, Fn1.rounds] at hu ⊢
            exact mk1_noRounding hnr (ihx hu.2)
          | app2 g x y ihx ihy =>
            intro hu
            obtain ⟨hd, _, _, hx0, hy0⟩ := isPureIntOver_app2 hu
            exact mk2_noRounding (fn2_rounds_of_not_isData hd) (ihx hx0) (ihy hy0)
          | app3 g x y z ihx ihy ihz =>
            intro hu
            obtain ⟨hd, _, hx0, hy0, hz0⟩ := isPureIntOver_app3 hu
            exact mk3_noRounding (fn3_rounds_of_not_isData hd) (ihx hx0) (ihy hy0) (ihz hz0)
        exact hgo h.1
      exact mk2_noRounding rfl haNr (ihb h.2)
    | _ => simp [isPureIntIdxList] at h
  | _ => intro h; simp [isPureIntIdxList] at h

private theorem shiftVal_substBound_call {sites : List Nat} {allowed : List Var} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hNoEx : ∀ v ∈ allowed, isExactCallVar v = false)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, envHw v = some val → ∃ z : ℤ, val = .int z)
    (hsh : EnvShiftAgree envS envHw)
    {t : SymTerm} {vE : Val 𝕜} (ht : isSubstCall allowed t = true)
    (hshV : shiftVal sites unspecified
      (fun v => if v == .bound k then some (.int c) else envS v)
      (fun v => if v == .bound k then some (.int c) else envHw v) M0 t = some vE) :
    shiftVal sites unspecified envS envHw M0 (substBound k c t) = some vE ∧
    (∀ srcTy dw sw, SymTerm.mk1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t) =
      .app1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t)) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int c) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int c) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := by
    intro v hv
    by_cases hvk : (v == .bound k) = true
    · simp only [envS', envH', hvk, ↓reduceIte]
    · simp only [envS', envH', hvk, ↓reduceIte]; exact hsh v hv
  have hEnvEq : intEnvAllowed allowed envS = intEnvAllowed allowed envHw := by
    funext v
    unfold intEnvAllowed
    by_cases hv : allowed.contains v = true
    · simp only [hv, ↓reduceIte]
      have hvm := List.contains_iff_mem.mp hv
      have hne := hNoEx v hvm
      rw [hsh v hne]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  cases t with
  | app2 f a b =>
    cases f with
    | readOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      obtain ⟨va, vb, hva, hvb, hfn⟩ := shiftVal_app2_some rfl hshV
      rw [shiftVal_of_noRounding hsh' (isPureIntOver_noRounding ht.1) (isPureIntOver_noExactCallVars hNoEx ht.1)] at hva
      rw [shiftVal_of_noRounding hsh' (isPureIntOver_noRounding ht.2) (isPureIntOver_noExactCallVars hNoEx ht.2)] at hvb
      cases va <;> cases vb <;> try (simp [Fn2.evalVal] at hfn; done)
      rename_i tv kv
      have ha' := shiftVal_substBound_pureInt (sites := sites) (unspecified := unspecified) hNoCell hInt hEnvEq ht.1 hva
      have hb' := shiftVal_substBound_pureInt (sites := sites) (unspecified := unspecified) hNoCell hInt hEnvEq ht.2 hvb
      have hna := substBound_ne_unknown_of_shiftVal_some ha'
      have hnb := substBound_ne_unknown_of_shiftVal_some hb'
      have hmk : SymTerm.mk2 (.readOf g s p) (substBound k c a) (substBound k c b) =
          .app2 (.readOf g s p) (substBound k c a) (substBound k c b) := by
        unfold SymTerm.mk2; split <;> simp_all [Fn2.eval, Fn2.isData]
      refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
      simp only [substBound, hmk, shiftVal,
        readExpShift_of_readsMath_false (t := .app2 (.readOf g s p) (substBound k c a) (substBound k c b)) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 (substBound k c a)).bind (fun x =>
        (shiftVal sites unspecified envS envHw M0 (substBound k c b)).bind (Fn2.evalVal envS M0 (.readOf g s p) x)) = some vE
      rw [ha', hb', Option.bind_some, Option.bind_some]
      have hne : (Var.readAt g s p tv kv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
      simpa [Fn2.evalVal, envS', hne] using hfn
    | _ => simp [isSubstCall] at ht
  | app3 f a b d =>
    cases f with
    | wgElemOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 (.wgElemOf g s p) a b d) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hshV
      change (shiftVal sites unspecified envS' envH' M0 a).bind (fun va =>
        (shiftVal sites unspecified envS' envH' M0 b).bind (fun vb =>
          (shiftVal sites unspecified envS' envH' M0 d).bind (fun vd =>
            match va, vb, vd with | .int tv, .int kv, .int nv => envS' (.wgElemAt g s p tv kv nv) | _, _, _ => none))) = some vE at hshV
      rw [shiftVal_of_noRounding hsh' (isPureIntOver_noRounding ht.1.1) (isPureIntOver_noExactCallVars hNoEx ht.1.1),
          shiftVal_of_noRounding hsh' (isPureIntOver_noRounding ht.1.2) (isPureIntOver_noExactCallVars hNoEx ht.1.2),
          shiftVal_of_noRounding hsh' (isPureIntOver_noRounding ht.2) (isPureIntOver_noExactCallVars hNoEx ht.2)] at hshV
      rw [Option.bind_eq_some_iff] at hshV; obtain ⟨va, hva, hshV⟩ := hshV
      rw [Option.bind_eq_some_iff] at hshV; obtain ⟨vb, hvb, hshV⟩ := hshV
      rw [Option.bind_eq_some_iff] at hshV; obtain ⟨vd, hvd, hfn⟩ := hshV
      cases va <;> cases vb <;> cases vd <;> try (simp at hfn; done)
      rename_i tv kv nv
      have ha' := shiftVal_substBound_pureInt (sites := sites) (unspecified := unspecified) hNoCell hInt hEnvEq ht.1.1 hva
      have hb' := shiftVal_substBound_pureInt (sites := sites) (unspecified := unspecified) hNoCell hInt hEnvEq ht.1.2 hvb
      have hd' := shiftVal_substBound_pureInt (sites := sites) (unspecified := unspecified) hNoCell hInt hEnvEq ht.2 hvd
      have hna := substBound_ne_unknown_of_shiftVal_some ha'
      have hnb := substBound_ne_unknown_of_shiftVal_some hb'
      have hnd := substBound_ne_unknown_of_shiftVal_some hd'
      have hmk : SymTerm.mk3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) =
          .app3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) := by
        unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
      refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
      simp only [substBound, hmk, shiftVal,
        readExpShift_of_readsMath_false (t := .app3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d)) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
      change (shiftVal sites unspecified envS envHw M0 (substBound k c a)).bind (fun va =>
        (shiftVal sites unspecified envS envHw M0 (substBound k c b)).bind (fun vb =>
          (shiftVal sites unspecified envS envHw M0 (substBound k c d)).bind (fun vd =>
            match va, vb, vd with | .int tv, .int kv, .int nv => envS (.wgElemAt g s p tv kv nv) | _, _, _ => none))) = some vE
      rw [ha', hb', hd', Option.bind_some, Option.bind_some, Option.bind_some]
      have hne : (Var.wgElemAt g s p tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
      simpa [envS', hne] using hfn
    | familyReadOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 (.familyReadOf g s p) a b d) rfl rfl,
        readExpShiftChildren, shiftEvalVal, readExpShift_eq_self_of_noRounding (isPureIntIdxList_noRounding ht.2),
        Option.bind_eq_bind] at hshV
      have haEq := shiftVal_of_noRounding (sites := sites) (unspecified := unspecified) (M0 := M0)
        hsh' (isPureIntOver_noRounding ht.1.1) (isPureIntOver_noExactCallVars hNoEx ht.1.1)
      have hbEq := shiftVal_of_noRounding (sites := sites) (unspecified := unspecified) (M0 := M0)
        hsh' (isPureIntOver_noRounding ht.1.2) (isPureIntOver_noExactCallVars hNoEx ht.1.2)
      simp only [shiftVal] at haEq hbEq
      rw [haEq, hbEq] at hshV
      cases hva : a.evalVal envH' M0 with
      | none => simp [hva] at hshV
      | some va =>
        cases hvb : b.evalVal envH' M0 with
        | none => simp [hva, hvb] at hshV
        | some vb =>
          cases hisv : d.indexInts envS' with
          | none => simp [hva, hvb, hisv] at hshV
          | some isv =>
            simp only [hva, hvb, hisv, Option.bind_some] at hshV
            cases va <;> cases vb <;> try (simp at hshV; done)
            rename_i tv kv
            have ha' := shiftVal_substBound_pureInt (sites := sites) (unspecified := unspecified) hNoCell hInt hEnvEq ht.1.1 hva
            have hb' := shiftVal_substBound_pureInt (sites := sites) (unspecified := unspecified) hNoCell hInt hEnvEq ht.1.2 hvb
            have hd' := indexInts_substBound_pureInt (allowed := allowed) ht.2 hisv
            have hna := substBound_ne_unknown_of_shiftVal_some ha'
            have hnb := substBound_ne_unknown_of_shiftVal_some hb'
            have hnd : substBound k c d ≠ .unknown := by
              intro h; rw [h] at hd'; simp [SymTerm.indexInts] at hd'
            have hmk : SymTerm.mk3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) =
                .app3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) := by
              unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
            simp only [substBound, hmk, shiftVal,
              readExpShift_of_readsMath_false (t := .app3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d)) rfl rfl,
              readExpShiftChildren, shiftEvalVal, readExpShift_eq_self_of_noRounding (substBound_idxList_noRounding ht.2),
              Option.bind_eq_bind]
            simp only [shiftVal] at ha' hb'
            rw [ha', hb', hd', Option.bind_some, Option.bind_some]
            have hne : (Var.familyAt g s p tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
            simpa [envS', hne] using hshV
    | _ => simp [isSubstCall] at ht
  | _ => simp [isSubstCall] at ht

theorem shiftVal_substBound_eq {sites : List Nat} {allowed : List Var} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hNoEx : ∀ v ∈ allowed, isExactCallVar v = false)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, envHw v = some val → ∃ z : ℤ, val = .int z)
    (hsh : EnvShiftAgree envS envHw)
    {t : SymTerm} {vE : Val 𝕜} (ht : isSubstSafe allowed t = true)
    (hshV : shiftVal sites unspecified
      (fun v => if v == .bound k then some (.int c) else envS v)
      (fun v => if v == .bound k then some (.int c) else envHw v) M0 t = some vE) :
    shiftVal sites unspecified envS envHw M0 (substBound k c t) = some vE := by
  cases t with
  | app1 f a =>
    cases f with
    | cvtData ir m dt st dw sw =>
      cases ir with
      | some _ => simp [isSubstSafe, isSubstCall] at ht
      | none =>
        cases dt with
        | flt dstTy =>
          cases dstTy with
          | f32 =>
            cases st with
            | flt srcTy =>
              simp only [isSubstSafe, Bool.and_eq_true, beq_iff_eq] at ht
              obtain ⟨⟨⟨⟨hm, _⟩, _⟩, _⟩, hcall⟩ := ht
              subst hm
              obtain ⟨va, hva, hfn⟩ := shiftVal_app1_some rfl rfl hshV
              obtain ⟨hva', hmk⟩ := shiftVal_substBound_call hNoCell hNoEx hInt hsh hcall hva
              simp only [substBound, hmk srcTy dw sw, shiftVal,
                readExpShift_of_readsMath_false (t := .app1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c a)) rfl rfl,
                readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
              change (shiftVal sites unspecified envS envHw M0 (substBound k c a)).bind
                (Fn1.evalVal M0 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw)) = some vE
              rw [hva', Option.bind_some, hfn]
            | _ => simp [isSubstSafe, isSubstCall] at ht
          | _ => simp [isSubstSafe, isSubstCall] at ht
        | _ => simp [isSubstSafe, isSubstCall] at ht
    | _ => simp [isSubstSafe, isSubstCall] at ht
  | app2 f a b => exact (shiftVal_substBound_call hNoCell hNoEx hInt hsh ht hshV).1
  | app3 f a b d => exact (shiftVal_substBound_call hNoCell hNoEx hInt hsh ht hshV).1
  | _ => simp [isSubstSafe, isSubstCall] at ht

private theorem isPureIntOver_hasReduce_false {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntOver allowed t = true → t.hasReduce = false := by
  intro t
  induction t with
  | const _ | var _ | unknown => intro _; rfl
  | app1 _ a iha =>
    intro h; simp only [isPureIntOver, Bool.and_eq_true] at h
    exact iha h.2
  | app2 f a b iha ihb =>
    intro h
    cases f <;> try (simp [isPureIntOver] at h; done)
    all_goals
      simp only [isPureIntOver, Bool.and_eq_true] at h
      simp [SymTerm.hasReduce, iha h.1.2, ihb h.2]
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f <;> try (simp [isPureIntOver] at h; done)
    all_goals
      simp only [isPureIntOver, Bool.and_eq_true] at h
      simp [SymTerm.hasReduce, iha h.1.1.2, ihb h.1.2, ihc h.2]

private theorem isPureIntIdxList_hasReduce_false {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntIdxList allowed t = true → t.hasReduce = false := by
  intro t
  induction t with
  | const _ | var _ | unknown => intro _; rfl
  | app2 f a b _ ihb =>
    intro h
    cases f <;> try (simp [isPureIntIdxList] at h; done)
    simp only [isPureIntIdxList, Bool.and_eq_true] at h
    simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false h.1, ihb h.2]
  | _ => intro h; simp [isPureIntIdxList] at h

private theorem isSubstSafe_hasReduce_false {allowed : List Var} {t : SymTerm}
    (ht : isSubstSafe allowed t = true) : t.hasReduce = false := by
  have hCall : ∀ {u : SymTerm}, isSubstCall allowed u = true → u.hasReduce = false := by
    intro u hu
    cases u with
    | app2 f a b =>
      cases f <;> try (simp [isSubstCall] at hu; done)
      simp only [isSubstCall, Bool.and_eq_true] at hu
      simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false hu.1, isPureIntOver_hasReduce_false hu.2]
    | app3 f a b c =>
      cases f <;> try (simp [isSubstCall] at hu; done)
      · simp only [isSubstCall, Bool.and_eq_true] at hu
        simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false hu.1.1,
          isPureIntOver_hasReduce_false hu.1.2, isPureIntOver_hasReduce_false hu.2]
      · simp only [isSubstCall, Bool.and_eq_true] at hu
        simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false hu.1.1,
          isPureIntOver_hasReduce_false hu.1.2, isPureIntIdxList_hasReduce_false hu.2]
    | _ => simp [isSubstCall] at hu
  cases t with
  | app1 f a =>
    cases f <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    rename_i ir m dt st dw sw
    cases ir <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    cases dt <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    rename_i dft; cases dft <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    cases st <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    simp only [isSubstSafe, Bool.and_eq_true] at ht
    simp only [SymTerm.hasReduce]
    exact hCall ht.2
  | _ => exact hCall ht

theorem replace_eq_substBound_of_not_hasReduce {k : Nat} {c : ℤ} :
    ∀ {t : SymTerm}, t.hasReduce = false →
      (t.replace fun v => if v == .bound k then some (.const c) else none) = substBound k c t := by
  intro t
  induction t with
  | const _ | unknown => intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]; rfl
  | var v =>
    intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]
    simp only [substBound]
    cases (v == .bound k) <;> rfl
  | app1 g a iha =>
    intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]
    simp only [SymTerm.hasReduce] at h
    simp only [substBound, iha h]
  | app2 g a b iha ihb =>
    intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]
    simp only [SymTerm.hasReduce, Bool.or_eq_false_iff] at h
    simp only [substBound, iha h.1, ihb h.2]
  | app3 g a b c iha ihb ihc =>
    intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]
    cases g <;> try (simp [SymTerm.hasReduce] at h; done)
    all_goals
      simp only [SymTerm.hasReduce, Bool.or_eq_false_iff] at h
      simp only [substBound, iha h.1.1, ihb h.1.2, ihc h.2]

def dotAllowedVars (S : KernelNumericsSummary) (d : ReadDefSummary) (k : Nat) : List Var :=
  .bound k :: .tid :: .iter d.depth :: d.indices ++
    (S.intParams.map fun p => .param p.1 p.2.1) ++
    (S.sregRanges.map fun s => .sreg s.1)

def checkReduceMsumDot (S : KernelNumericsSummary) (d : ReadDefSummary) (k : Nat) (lo hi : ℤ)
    (ty : FTy) (x y : SymTerm) : Bool :=
  let n := (hi - lo).toNat
  let allowed := dotAllowedVars S d k
  decide (0 < n) &&
  decide (lo + (n : ℤ) = hi) &&
  (ty == .bf16 || ty == .f16) &&
  d.indices.all isLocalVar &&
  symTermEq d.body (.app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y)) &&
  (widenedElem? x == some ty) &&
  (widenedElem? y == some ty) &&
  !readsMath x && !readsMath y &&
  isSubstSafe allowed x && isSubstSafe allowed y

private theorem msumOf_fadd_exact {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {vs : List (Option (Val 𝕜))} {vD : Val 𝕜},
      msumOf (fun a b => Fn2.mmaSum.evalVal env M0 a b) vs = some vD →
      (∀ o ∈ vs, ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜)) →
      ∃ rs : List 𝕜, ∃ hlen : rs.length = vs.length,
        FP.ofVal .fp32 vD = some ((rs.sum : 𝕜) : ExtReal 𝕜) ∧
        ∀ j (hj : j < vs.length), ∃ vj : Val 𝕜, vs[j]'hj = some vj ∧
          FP.ofVal .fp32 vj = some ((rs[j]'(by omega) : 𝕜) : ExtReal 𝕜) := by
  intro vs
  cases vs with
  | nil => intro vD h _; simp [msumOf] at h
  | cons v0 rest =>
    intro vD h hfin
    simp only [msumOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u0, hu0, hfold⟩ := h
    subst hu0
    obtain ⟨r0, hr0⟩ := hfin (some u0) (List.mem_cons_self ..) u0 rfl
    have hgen : ∀ (l : List (Option (Val 𝕜))) (acc vOut : Val 𝕜) (rAcc : 𝕜),
        FP.ofVal .fp32 acc = some (rAcc : ExtReal 𝕜) →
        (∀ o ∈ l, ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜)) →
        l.foldlM (init := acc) (fun a b => do Fn2.mmaSum.evalVal env M0 a (← b)) = some vOut →
        ∃ rs : List 𝕜, ∃ hlen : rs.length = l.length,
          FP.ofVal .fp32 vOut = some (((rAcc + rs.sum : 𝕜)) : ExtReal 𝕜) ∧
          ∀ j (hj : j < l.length), ∃ vj : Val 𝕜, l[j]'hj = some vj ∧
            FP.ofVal .fp32 vj = some ((rs[j]'(by omega) : 𝕜) : ExtReal 𝕜) := by
      intro l
      induction l with
      | nil =>
        intro acc vOut rAcc hacc _ hf
        simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hf; subst hf
        exact ⟨[], rfl, by simpa using hacc, fun j hj => by simp at hj⟩
      | cons o os ih =>
        intro acc vOut rAcc hacc hfinL hf
        simp only [List.foldlM_cons, Bind.bind, Option.bind_eq_some_iff] at hf
        obtain ⟨v1, hv1, hrest⟩ := hf
        cases o with
        | none => simp at hv1
        | some vo =>
          obtain ⟨_, hEq, hv1⟩ := hv1
          injection hEq with hEq; subst hEq
          have hvo : some vo = some vo := rfl
          obtain ⟨rb, hrb⟩ := hfinL (some vo) (List.mem_cons_self ..) vo rfl
          rw [evalVal_mmaSum_eq_fadd, evalVal_fbin_exact env M0 .add {} rfl .f32 acc vo,
              exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hacc,
              elem_of_ofVal (ty := .f32) rfl hrb, Option.bind_some, Option.bind_some] at hv1
          simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hv1
          subst hv1
          obtain ⟨rs, hlen, hvOut, hitem⟩ :=
            ih _ vOut (rAcc + rb) (by simp [FP.ofVal, FTy.fmt])
              (fun o' ho' => hfinL o' (List.mem_cons_of_mem _ ho')) hrest
          refine ⟨rb :: rs, by simp [hlen], ?_, fun j hj => ?_⟩
          · rw [hvOut, List.sum_cons]; congr 1; congr 1; congr 1; ring
          · cases j with
            | zero => exact ⟨vo, hvo, hrb⟩
            | succ j' => exact hitem j' (by simp only [List.length_cons] at hj; omega)
    obtain ⟨rs, hlen, hvOut, hitem⟩ :=
      hgen rest u0 vD r0 hr0 (fun o' ho' => hfin o' (List.mem_cons_of_mem _ ho')) hfold
    refine ⟨r0 :: rs, by simp [hlen], by simpa [List.sum_cons] using hvOut, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨u0, rfl, hr0⟩
    | succ j' => exact hitem j' (by simpa using hj)

private theorem dotAllowedVars_props {S : KernelNumericsSummary} {d : ReadDefSummary} {k : Nat}
    {envHw0 : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin envHw0 M0)
    (hloc : d.indices.all isLocalVar = true)
    (tv kv : ℤ) (isv : List ℤ) (hlen : isv.length = d.indices.length) :
    (∀ v ∈ dotAllowedVars S d k, ∀ a w, v ≠ .initCell a w) ∧
    (∀ v ∈ dotAllowedVars S d k, isExactCallVar v = false) ∧
    (∀ v ∈ dotAllowedVars S d k, v ≠ .bound k → ∀ val,
      envAtIndices envHw0 d.depth tv kv d.indices isv v = some val → ∃ z : ℤ, val = .int z) := by
  have hmemIdx : ∀ v ∈ d.indices, ∃ z : ℤ, (d.indices.zip isv).lookup v = some z := by
    intro v hv
    have hgo : ∀ (vs : List Var) (zs : List ℤ), zs.length = vs.length → v ∈ vs →
        ∃ z : ℤ, (vs.zip zs).lookup v = some z := by
      intro vs
      induction vs with
      | nil => intro _ _ h; cases h
      | cons a as ih =>
        intro zs hz hmem
        cases zs with
        | nil => simp at hz
        | cons z0 zs' =>
          simp only [List.zip_cons_cons, List.lookup]
          by_cases hva : v == a
          · exact ⟨z0, by simp [hva]⟩
          · simp only [hva]
            have hne : v ≠ a := fun h => hva (beq_iff_eq.mpr h)
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd rfl hne
            · exact ih zs' (by simpa using hz) htl
    exact hgo d.indices isv hlen hv
  have hag : EnvGlobalAgree envHw0 (envAtIndices envHw0 d.depth tv kv d.indices isv) :=
    (EnvGlobalAgree.refl envHw0).envAtIndices d.depth tv kv hloc isv
  refine ⟨?_, ?_, ?_⟩
  · intro v hv a w hEq; subst hEq
    simp only [dotAllowedVars, List.mem_append, List.mem_cons, List.mem_map] at hv
    rcases hv with (((h | h | h | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> try (cases h; done)
    have hl := List.all_eq_true.mp hloc _ h; simp [isLocalVar] at hl
  · intro v hv
    simp only [dotAllowedVars, List.mem_append, List.mem_cons, List.mem_map] at hv
    rcases hv with (((rfl | rfl | rfl | hvIdx) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> try rfl
    have hl := List.all_eq_true.mp hloc _ hvIdx
    cases v <;> simp [isLocalVar, isExactCallVar] at hl ⊢
  · intro v hv hne val hval
    simp only [dotAllowedVars, List.mem_append, List.mem_cons, List.mem_map] at hv
    rcases hv with (((rfl | rfl | rfl | hvIdx) | ⟨p, hp, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact absurd rfl hne
    · cases hl : (d.indices.zip isv).lookup .tid with
      | some z => simp only [envAtIndices, hl, Option.some.injEq] at hval; exact ⟨z, hval.symm⟩
      | none => simp only [envAtIndices, envAt, hl, ↓reduceIte, Option.some.injEq] at hval; exact ⟨tv, hval.symm⟩
    · cases hl : (d.indices.zip isv).lookup (.iter d.depth) with
      | some z => simp only [envAtIndices, hl, Option.some.injEq] at hval; exact ⟨z, hval.symm⟩
      | none =>
        have hneIt : Var.iter d.depth ≠ .tid := by intro h; cases h
        simp only [envAtIndices, envAt, hl, hneIt, ↓reduceIte, Option.some.injEq] at hval
        exact ⟨kv, hval.symm⟩
    · obtain ⟨z, hz⟩ := hmemIdx v hvIdx
      simp only [envAtIndices, hz, Option.some.injEq] at hval
      exact ⟨z, hval.symm⟩
    · cases hfind : S.intParams.find? (fun q => q.1 == p.1 && q.2.1 == p.2.1) with
      | none =>
        have hfalse := List.find?_eq_none.mp hfind p hp
        simp at hfalse
      | some q =>
        have h1 := hparams.2.1 p.1 p.2.1 q.2.2.1 q.2.2.2
          (by simp [KernelNumericsSummary.intParamRange, hfind]) val
          (by simp only [SymTerm.evalVal]; rw [hag (.param p.1 p.2.1) rfl] at hval; exact hval)
        obtain ⟨n, rfl, _⟩ := h1
        exact ⟨n, rfl⟩
    · have h1 := hparams.2.2.1 s.1 s.2.1 s.2.2 hs val
        (by simp only [SymTerm.evalVal]; rw [hag (.sreg s.1) rfl] at hval; exact hval)
      obtain ⟨n, rfl, _⟩ := h1
      exact ⟨n, rfl⟩

private theorem readExpShift_eq_self_of_isSubstCall {sites : List Nat} {allowed : List Var}
    {t : SymTerm} (ht : isSubstCall allowed t = true) :
    readExpShift sites t = t := by
  cases t with
  | app2 f a b =>
    cases f with
    | readOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [readExpShift, readExpShiftChildren,
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.2)]
    | _ => simp [isSubstCall] at ht
  | app3 f a b d =>
    cases f with
    | wgElemOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [readExpShift, readExpShiftChildren,
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.1),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.2),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.2)]
    | familyReadOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [readExpShift, readExpShiftChildren,
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.1),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.2),
        readExpShift_eq_self_of_noRounding (isPureIntIdxList_noRounding ht.2)]
    | _ => simp [isSubstCall] at ht
  | _ => simp [isSubstCall] at ht

private theorem readExpShift_eq_self_of_isSubstSafe {sites : List Nat} {allowed : List Var}
    {t : SymTerm} (ht : isSubstSafe allowed t = true) :
    readExpShift sites t = t := by
  cases t with
  | app1 f a =>
    cases f with
    | cvtData g m dst src dw sw =>
      cases g <;> cases dst <;> cases src <;>
        try (simp [isSubstSafe, isSubstCall] at ht; done)
      rename_i dstF srcF
      cases dstF <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
      simp only [isSubstSafe, Bool.and_eq_true] at ht
      have haEq := readExpShift_eq_self_of_isSubstCall (sites := sites) ht.2
      simp only [readExpShift, readExpShiftChildren, haEq]
    | _ => exact readExpShift_eq_self_of_isSubstCall (allowed := allowed) ht
  | _ => exact readExpShift_eq_self_of_isSubstCall (allowed := allowed) ht

/-- Rule: calling a `.reduce .msum` dot-product `familyDef` (`Σmma j ∈ [lo, hi), mul.f32(x, y)`)
directly yields `UniformDotBoundsHolds` (including `hwProducts` and `envW` weight sum!) from
ONE quantified bound on `x` and ONE on `y` (no 16× unrolling), optionally parameterized by a
loop-iteration predicate `Pk kv` (e.g. `LoopIterOk envHw0 M0 kv`). -/
theorem rule_shift_familyDot_reduceMsum_uniform {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin envHw0 M0)
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hwRuns : S.DefsRunWeight unspecified envS0 envHw0 envW M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {k : Nat} {lo hi : ℤ} {ty : FTy} {x y : SymTerm}
    {eA eB : DyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {Pk : ℤ → Prop} (hPk0 : Pk 0)
    (hkIn : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) → Pk kv)
    (hchk : checkReduceMsumDot S d k lo hi ty x y = true)
    (hx : ∀ tv kv : ℤ, Pk kv → ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x)
    (hy : ∀ tv kv : ℤ, Pk kv → ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eB unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 y) :
    UniformDotBoundsHolds S.shiftSites ty (hi - lo).toNat eA eB unspecified envS envHw envW M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  unfold checkReduceMsumDot at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnPos, hloHi⟩, htyOr⟩, hloc⟩, hbodyEq⟩, hwx⟩, hwy⟩, hnmX⟩, hnmY⟩, hsafeX⟩, hsafeY⟩ := hchk
  have hbody : d.body = .app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y) :=
    symTermEq_eq hbodyEq
  have h0x := hx 0 0 hPk0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
  have h0y := hy 0 0 hPk0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
  set n := (hi - lo).toNat
  have hdp : dotPairs d.body = some (ty, (List.range n).map fun (i : ℕ) =>
      (x.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none,
       y.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none)) := by
    rw [hbody]
    simp only [dotPairs, guard, Pure.pure, Bind.bind, hwx, hwy, ↓reduceIte,
      Option.bind_some, List.map_cons, List.map_nil, n]
    congr 1; congr 1
    induction (List.range (hi - lo).toNat) with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  refine ⟨htyOr, h0x.1, h0x.2.1, h0y.1, h0y.2.1, fun vD hvD => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvD
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvD
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvD
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvD
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hvD
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hvD
        cases vt <;> try (simp at hvD)
        cases vk <;> try (simp at hvD)
        rename_i tv kv
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen, hbody] at hvD
        simp only [shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind, Option.bind_some] at hvD
        have hRng : (do let a ← List.range (hi - lo).toNat; pure (a : ℤ)) =
            (List.range n).map (fun a : ℕ => (a : ℤ)) := by
          simp only [Bind.bind, Pure.pure, List.bind_eq_flatMap, List.pure_def, n]
          induction (List.range (hi - lo).toNat) with
          | nil => rfl
          | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
        rw [hRng, List.map_map] at hvD
        have hrxEq : readExpShift S.shiftSites x = x := readExpShift_eq_self_of_isSubstSafe hsafeX
        have hryEq : readExpShift S.shiftSites y = y := readExpShift_eq_self_of_isSubstSafe hsafeY
        set envS' := envAtIndices envS0 d.depth tv kv d.indices isv
        set envH' := envAtIndices envHw0 d.depth tv kv d.indices isv
        have hsh' : EnvShiftAgree envS' envH' := hsh0.envAtIndices d.depth tv kv d.indices isv
        have hkvB := hkIn kv hkE
        have hAllFin : ∀ o ∈ ((List.range n).map fun i : ℕ =>
            shiftEvalVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0
              (readExpShift S.shiftSites (.app2 (.fbin .mul {} .f32) x y))),
            ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜) := by
          intro o ho vj heq
          rw [List.mem_map] at ho
          obtain ⟨i, hiMem, rfl⟩ := ho
          rw [List.mem_range] at hiMem
          have hnmMul : readsMath (.app2 (.fbin .mul {} .f32) x y) = false := by
            cases x with
            | app1 f _ => cases f <;> simp [widenedElem?] at hwx <;> rfl
            | app3 _ _ _ _ => rfl
            | _ => simp [widenedElem?] at hwx
          rw [readExpShift_of_readsMath_false hnmMul rfl, readExpShiftChildren, hrxEq, hryEq] at heq
          simp only [shiftEvalVal, Bind.bind] at heq
          rw [Option.bind_eq_some_iff] at heq
          obtain ⟨vx, hvx, heq⟩ := heq
          rw [Option.bind_eq_some_iff] at heq
          obtain ⟨vy, hvy, hmul⟩ := heq
          have hxi := hx tv kv hkvB isv hlen (lo + (i : ℤ)) (by omega) (by omega)
          have hyi := hy tv kv hkvB isv hlen (lo + (i : ℤ)) (by omega) (by omega)
          have hvx' : shiftVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0 x = some vx := by
            simp only [shiftVal, hrxEq]; exact hvx
          have hvy' : shiftVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0 y = some vy := by
            simp only [shiftVal, hryEq]; exact hvy
          obtain ⟨exA, _, _, _, hofA, _⟩ := hxi.2.2 vx hvx'
          obtain ⟨exB, _, _, _, hofB, _⟩ := hyi.2.2 vy hvy'
          rw [evalVal_fbin_exact _ M0 .mul {} rfl .f32 vx vy, exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofA, elem_of_ofVal (ty := .f32) rfl hofB] at hmul
          simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
          subst hmul; exact ⟨exA * exB, by simp [FP.ofVal, FTy.fmt]⟩
        obtain ⟨rs, hLenRs, hofD, hTerm⟩ := msumOf_fadd_exact hvD hAllFin
        rw [List.length_map, List.length_range] at hLenRs
        obtain ⟨hNoCell, hNoEx, hIntH⟩ := dotAllowedVars_props hparams hloc tv kv isv hlen
        have hPerIdx : ∀ i (hi' : i < n),
            ∃ (aEx bEx aHw bHw : 𝕜) (vEa vHa vHb : Val 𝕜),
              rs[i]'(by omega) = aEx * bEx ∧
              shiftVal S.shiftSites unspecified envS' envH' M0
                (x.replace fun v => if v == .bound k then some (.const (lo + i)) else none) = some vEa ∧
              FP.ofVal .fp32 vEa = some (aEx : ExtReal 𝕜) ∧
              (x.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHa ∧
              FP.ofVal .fp32 vHa = some (aHw : ExtReal 𝕜) ∧
              (y.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHb ∧
              FP.ofVal .fp32 vHb = some (bHw : ExtReal 𝕜) ∧
              eA.lo.toField ≤ aEx ∧ aEx ≤ eA.hi.toField ∧
              |aHw - aEx| ≤ eA.rel.toField * |aEx| + eA.abs.toField ∧
              eB.lo.toField ≤ bEx ∧ bEx ≤ eB.hi.toField ∧
              |bHw - bEx| ≤ eB.rel.toField * |bEx| + eB.abs.toField := by
          intro i hi'
          obtain ⟨vj, hvj, hofVj⟩ := hTerm i (by simp [hi'])
          simp only [List.getElem_map, List.getElem_range] at hvj
          have hnmMul : readsMath (.app2 (.fbin .mul {} .f32) x y) = false := by
            cases x with
            | app1 f _ => cases f <;> simp [widenedElem?] at hwx <;> rfl
            | app3 _ _ _ _ => rfl
            | _ => simp [widenedElem?] at hwx
          rw [readExpShift_of_readsMath_false hnmMul rfl, readExpShiftChildren, hrxEq, hryEq] at hvj
          simp only [shiftEvalVal, Function.comp_apply, Bind.bind, Option.bind_eq_bind] at hvj
          rw [Option.bind_eq_some_iff] at hvj; obtain ⟨vx, hvx, hvj⟩ := hvj
          rw [Option.bind_eq_some_iff] at hvj; obtain ⟨vy, hvy, hmul⟩ := hvj
          have hvx' : shiftVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0 x = some vx := by
            simp only [shiftVal, hrxEq]; exact hvx
          have hvy' : shiftVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0 y = some vy := by
            simp only [shiftVal, hryEq]; exact hvy
          have hxi := hx tv kv hkvB isv hlen (lo + i) (by omega) (by omega)
          have hyi := hy tv kv hkvB isv hlen (lo + i) (by omega) (by omega)
          obtain ⟨aEx, aHw, vHa, haHw, hofAE, hofAH, hALo, hAHi, hAErr⟩ := hxi.2.2 vx hvx'
          obtain ⟨bEx, bHw, vHb, hbHw, hofBE, hofBH, hBLo, hBHi, hBErr⟩ := hyi.2.2 vy hvy'
          rw [evalVal_fbin_exact _ M0 .mul {} rfl .f32 vx vy, exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofBE] at hmul
          simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
          subst hmul
          simp only [FP.ofVal, FTy.fmt, ↓reduceIte, Option.some.injEq] at hofVj
          have hrsEq : rs[i]'(by omega) = aEx * bEx := (WithTop.coe_inj.mp (WithBot.coe_inj.mp hofVj)).symm
          have haRepSh : shiftVal S.shiftSites unspecified envS' envH' M0
              (x.replace fun v => if v == .bound k then some (.const (lo + i)) else none) = some vx := by
            rw [replace_eq_substBound_of_not_hasReduce (isSubstSafe_hasReduce_false hsafeX)]
            exact shiftVal_substBound_eq hNoCell hNoEx hIntH hsh' hsafeX hvx'
          have haRepHw : (x.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHa := by
            rw [replace_eq_substBound_of_not_hasReduce (isSubstSafe_hasReduce_false hsafeX)]
            exact hwVal_substBound_eq hNoCell hIntH hsafeX haHw
          have hbRepHw : (y.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHb := by
            rw [replace_eq_substBound_of_not_hasReduce (isSubstSafe_hasReduce_false hsafeY)]
            exact hwVal_substBound_eq hNoCell hIntH hsafeY hbHw
          exact ⟨aEx, bEx, aHw, bHw, vx, vHa, vHb, hrsEq, haRepSh, hofAE, haRepHw, hofAH, hbRepHw, hofBH,
            hALo, hAHi, hAErr, hBLo, hBHi, hBErr⟩
        choose fAEx fBEx fAHw fBHw fVEa fVHa fVHb hAll using hPerIdx
        let psEx : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fAEx j.1 j.2, fBEx j.1 j.2)
        let psHw : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fAHw j.1 j.2, fBHw j.1 j.2)
        have hExLen : psEx.length = n := by simp [psEx]
        have hHwLen : psHw.length = n := by simp [psHw]
        have hSumEq : (psEx.map fun p => p.1 * p.2).sum = rs.sum := by
          congr 1
          apply List.ext_getElem (by simp [psEx, hLenRs])
          intro j hj1 hj2
          simp only [psEx, List.getElem_map, List.getElem_finRange]
          exact (hAll j (by simpa [psEx] using hj1)).1.symm
        obtain ⟨⟨code, hcode, htyEnv⟩, hlenEnv, hfacEnv⟩ := (hruns.2.2.2.2.2.2.1 d hd).1 ty _ hdp
        have hHwProds : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwProducts
            unspecified envHw M0 = some (ty, psHw) := by
          simp only [SymTerm.hwProducts, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyDotTyAt d.group d.site d.part) rfl, htyEnv]
          simp only [Option.bind_some]
          set stepM : ℕ → Option (𝕜 × 𝕜) := fun j =>
            (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun vf =>
            (FP.ofVal .fp32 vf).bind fun ef =>
            match ef.toReal? with
            | some x =>
              (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vt =>
              (FP.ofVal .fp32 vt).bind fun et =>
              match et.toReal? with
              | some y => some (x, y)
              | none => none
            | none => none
          have hMapM : (List.range n).mapM stepM = some psHw := by
            have hEachM : ∀ j (hj : j < n), stepM j = some (psHw[j]'(by omega)) := by
              intro j hj
              have hfac := hfacEnv tv kv isv hlen j (by simp [hj])
              simp only [List.getElem_map, List.getElem_range] at hfac
              have hSpec := hAll j hj
              simp only [stepM]
              rw [hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) rfl, hfac.1, hSpec.2.2.2.1,
                  hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) rfl, hfac.2, hSpec.2.2.2.2.2.1]
              simp [hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.2.1, psHw]
            have hTake : ∀ m (hm : m ≤ n), (List.range m).mapM stepM = some (psHw.take m) := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ m ihm =>
                intro hm
                rw [List.range_succ, List.mapM_append, ihm (by omega), List.mapM_cons, List.mapM_nil,
                    hEachM m (by omega), List.take_succ_eq_append_getElem (by omega)]
                rfl
            have h := hTake n le_rfl
            have htk : psHw.take n = psHw := by rw [← hHwLen, List.take_length]
            rwa [htk] at h
          have hFunEq : (fun j =>
              (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun vf =>
              (FP.ofVal .fp32 vf).bind fun ef =>
              match ef.toReal? with
              | some x =>
                (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vt =>
                (FP.ofVal .fp32 vt).bind fun et =>
                match et.toReal? with
                | some y => pure (x, y)
                | _ => none
              | _ => none) = stepM := by
            funext j; simp only [stepM]
            cases envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) with
            | none => rfl
            | some vf =>
              simp only [Option.bind_some]
              cases FP.ofVal .fp32 vf with
              | none => rfl
              | some ef =>
                simp only [Option.bind_some]
                cases ef.toReal? with
                | none => rfl
                | some x =>
                  cases envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) with
                  | none => rfl
                  | some vt =>
                    simp only [Option.bind_some]
                    cases FP.ofVal .fp32 vt with
                    | none => rfl
                    | some et =>
                      simp only [Option.bind_some]
                      cases et.toReal? <;> rfl
          rcases htyOr with rfl | rfl
          · simp only [dotTyCode, Option.some.injEq] at hcode; subst hcode
            simp only [show ((1 : ℤ) = 0) ↔ False from by decide, ↓reduceIte]
            rw [hagH (.familyDotLenAt d.group d.site d.part) rfl, hlenEnv]
            simp only [List.length_map, List.length_range, Int.toNat_natCast, Option.bind_some]
            have hEqM : List.mapM (fun j =>
                (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun vf =>
                (FP.ofVal .fp32 vf).bind fun ef =>
                match ef.toReal? with
                | some x =>
                  (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vt =>
                  (FP.ofVal .fp32 vt).bind fun et =>
                  match et.toReal? with
                  | some y => pure (x, y)
                  | _ => none
                | _ => none) (List.range n) = some psHw := by
              rw [hFunEq]; exact hMapM
            exact congrArg (fun o => o.bind fun ps => pure (FTy.bf16, ps)) hEqM
          · simp only [dotTyCode, Option.some.injEq] at hcode; subst hcode
            simp only [↓reduceIte]
            rw [hagH (.familyDotLenAt d.group d.site d.part) rfl, hlenEnv]
            simp only [List.length_map, List.length_range, Int.toNat_natCast, Option.bind_some]
            have hEqM : List.mapM (fun j =>
                (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun vf =>
                (FP.ofVal .fp32 vf).bind fun ef =>
                match ef.toReal? with
                | some x =>
                  (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vt =>
                  (FP.ofVal .fp32 vt).bind fun et =>
                  match et.toReal? with
                  | some y => pure (x, y)
                  | _ => none
                | _ => none) (List.range n) = some psHw := by
              rw [hFunEq]; exact hMapM
            exact congrArg (fun o => o.bind fun ps => pure (FTy.f16, ps)) hEqM
        have hWCall : ∀ tv' kv' isv',
            shiftVal S.shiftSites unspecified envS envHw M0 tArg = some (.int tv') →
            shiftVal S.shiftSites unspecified envS envHw M0 kArg = some (.int kv') →
            iArg.indexInts envS = some isv' →
            envW (.familyAt d.group d.site d.part tv' kv' isv') = some (psEx.map (·.1)).sum := by
          intro tv' kv' isv' htS' hkS' hiS'
          simp only [shiftVal] at htS' hkS'
          rw [htEq, htE, Option.some.injEq, Val.int.injEq] at htS'; subst htS'
          rw [hkEq, hkE, Option.some.injEq, Val.int.injEq] at hkS'; subst hkS'
          rw [hiE, Option.some.injEq] at hiS'; subst hiS'
          rw [hwRuns.2.1 d hd ty _ hdp tv kv isv hlen]
          have hSumTake : ∀ m (hm : m ≤ n),
              dotLeftSum S.shiftSites unspecified envS' envH' M0
                ((List.range m).map fun i : ℕ =>
                  (x.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none,
                   y.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none)) =
              some ((psEx.take m).map (·.1)).sum := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hm
              rw [List.range_succ, List.map_append, List.map_singleton,
                List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
              have hStep := ihm (by omega)
              have hOne : dotLeftSum S.shiftSites unspecified envS' envH' M0
                  [(x.replace fun v => if v == .bound k then some (.const (lo + (m : ℤ))) else none,
                    y.replace fun v => if v == .bound k then some (.const (lo + (m : ℤ))) else none)] =
                  some (psEx[m]'(by omega)).1 := by
                have hSpec := hAll m (by omega)
                simp only [dotLeftSum, hSpec.2.1, hSpec.2.2.1, ExtReal.toReal?_coe,
                  Option.bind_eq_bind, Option.bind_some, Option.pure_def, add_zero, psEx,
                  List.getElem_map, List.getElem_finRange]
                rfl
              have hApp : ∀ {l1 l2 : List (SymTerm × SymTerm)} {s1 s2 : 𝕜},
                  dotLeftSum S.shiftSites unspecified envS' envH' M0 l1 = some s1 →
                  dotLeftSum S.shiftSites unspecified envS' envH' M0 l2 = some s2 →
                  dotLeftSum S.shiftSites unspecified envS' envH' M0 (l1 ++ l2) = some (s1 + s2) := by
                intro l1
                induction l1 with
                | nil =>
                  intro l2 s1 s2 h1 h2
                  simp only [dotLeftSum, Option.some.injEq] at h1; subst h1
                  simpa using h2
                | cons hd1 tl1 ih1 =>
                  intro l2 s1 s2 h1 h2
                  obtain ⟨x1, y1⟩ := hd1
                  simp only [List.cons_append, dotLeftSum, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 ⊢
                  obtain ⟨vx1, hvx1, h1⟩ := h1
                  obtain ⟨ef1, hef1, h1⟩ := h1
                  cases htr : ef1.toReal? with
                  | none => simp [htr] at h1
                  | some rx1 =>
                    simp only [htr, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
                    obtain ⟨rt1, hrt1, rfl⟩ := h1
                    refine ⟨vx1, hvx1, ef1, hef1, ?_⟩
                    simp only [htr, ih1 hrt1 h2, Option.bind_some, Option.pure_def, Option.some.injEq]
                    ring
              exact hApp hStep hOne
          have hFull := hSumTake n le_rfl
          have htk : psEx.take n = psEx := by rw [← hExLen, List.take_length]
          rwa [htk] at hFull
        refine ⟨psEx, psHw, hExLen, hHwLen, hHwProds, by rw [hSumEq]; exact hofD, ?_, hWCall⟩
        intro j hj
        have hSpec := hAll j hj
        simp only [psEx, psHw, List.getElem_map, List.getElem_finRange]
        exact ⟨hSpec.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.1,
          hSpec.2.2.2.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem envShiftAgree_setBound {envS envHw : Var → Option (Val 𝕜)}
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ) :
    EnvShiftAgree (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) := by
  intro v hv
  dsimp only
  split_ifs
  · rfl
  · exact hsh v hv

/-- `rule_shift_wgCall` inside a `.reduce .msum k` bound-variable environment (with optional `Pk kv`). -/
theorem rule_shift_wgCall_inBound {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs)
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    {F : FloatFormat} {e : DyEst}
    {Pk : ℤ → Prop} (hPk0 : Pk 0)
    (hkIn : ∀ kv : ℤ, kArg.evalVal (fun v => if v == .bound k then some (.int j) else envHw v) M0 = some (.int kv) → Pk kv)
    (hbody : ∀ tv kv nv : ℤ, Pk kv →
      ShiftDyHolds S.shiftSites e unspecified
        (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  have h0 := hbody 0 0 0 hPk0
  refine ⟨h0.1, h0.2.1, fun vE hv => ?_⟩
  set envS' := fun v => if v == .bound k then some (.int j) else envS v
  set envH' := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := envShiftAgree_setBound hsh k j
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
  have htEq : shiftVal S.shiftSites unspecified envS' envH' M0 tArg = tArg.evalVal envH' M0 :=
    shiftVal_of_noRounding hsh' htNoR htNe
  have hkEq : shiftVal S.shiftSites unspecified envS' envH' M0 kArg = kArg.evalVal envH' M0 :=
    shiftVal_of_noRounding hsh' hkNoR hkNe
  have hnEq : shiftVal S.shiftSites unspecified envS' envH' M0 nArg = nArg.evalVal envH' M0 :=
    shiftVal_of_noRounding hsh' hnNoR hnNe
  simp only [shiftVal] at htEq hkEq hnEq
  rw [htEq, hkEq, hnEq] at hv
  cases htE : tArg.evalVal envH' M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : kArg.evalVal envH' M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      cases hnE : nArg.evalVal envH' M0 with
      | none => simp [htE, hkE, hnE] at hv
      | some vn =>
        simp only [htE, hkE, hnE, Option.bind_some] at hv
        cases vt <;> try (simp at hv)
        cases vk <;> try (simp at hv)
        cases vn <;> try (simp at hv)
        rename_i tv kv nv
        have hSAt : envS' (.wgElemAt d.group d.site d.part tv kv nv) = envS0 (.wgElemAt d.group d.site d.part tv kv nv) := by
          simp only [envS', beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl
        have hHAt : envH' (.wgElemHwAt d.group d.site d.part tv kv nv) = envHw0 (.wgElemHwAt d.group d.site d.part tv kv nv) := by
          simp only [envH', beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl
        rw [hSAt, hshRuns.2.2.1 d hd tv kv nv] at hv
        obtain ⟨ex, hw, vH, hhw, hofE, hofH, hxLo, hxHi, hxErr⟩ := (hbody tv kv nv (hkIn kv hkE)).2.2 vE hv
        have hHwCall : (SymTerm.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg).hwVal
            unspecified envH' M0 = some vH := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
            Option.bind_eq_bind, Option.bind_some]
          rw [hHAt, (hruns.2.2.2.1 d hd tv kv nv).2, hhw]
        exact ⟨ex, hw, vH, hHwCall, hofE, hofH, hxLo, hxHi, hxErr⟩

/-- `rule_shift_familyCall` inside a `.reduce .msum k` bound-variable environment. -/
theorem rule_shift_familyCall_inBound {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {F : FloatFormat} {e : DyEst}
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftDyHolds S.shiftSites e unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have h0 := hbody 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  refine ⟨h0.1, h0.2.1, fun vE hv => ?_⟩
  set envS' := fun v => if v == .bound k then some (.int j) else envS v
  set envH' := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := envShiftAgree_setBound hsh k j
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
  have htEq : shiftVal S.shiftSites unspecified envS' envH' M0 tArg = tArg.evalVal envH' M0 :=
    shiftVal_of_noRounding hsh' htNoR htNe
  have hkEq : shiftVal S.shiftSites unspecified envS' envH' M0 kArg = kArg.evalVal envH' M0 :=
    shiftVal_of_noRounding hsh' hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hv
  cases htE : tArg.evalVal envH' M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : kArg.evalVal envH' M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      cases hiE : iArg.indexInts envS' with
      | none => simp [htE, hkE, hiE] at hv
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hv
        cases vt <;> try (simp at hv)
        cases vk <;> try (simp at hv)
        rename_i tv kv
        have hlen : isv.length = d.indices.length := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envH' = some isv := by rwa [← indexInts_of_shiftAgree hsh' hiNe]
        have hSAt : envS' (.familyAt d.group d.site d.part tv kv isv) = envS0 (.familyAt d.group d.site d.part tv kv isv) := by
          simp only [envS', beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact hagS (.familyAt d.group d.site d.part tv kv isv) rfl
        have hHAt : envH' (.familyHwAt d.group d.site d.part tv kv isv) = envHw0 (.familyHwAt d.group d.site d.part tv kv isv) := by
          simp only [envH', beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl
        rw [hSAt, hshRuns.2.1 d hd tv kv isv hlen] at hv
        obtain ⟨ex, hw, vH, hhw, hofE, hofH, hxLo, hxHi, hxErr⟩ := (hbody tv kv isv hlen).2.2 vE hv
        have hHwCall : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal
            unspecified envH' M0 = some vH := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hHAt, (hruns.2.1 d hd tv kv isv hlen).2, hhw]
        exact ⟨ex, hw, vH, hHwCall, hofE, hofH, hxLo, hxHi, hxErr⟩

/-- `rule_hw_cvtFloat` under `substBound k j` (parametric over the `.reduce .msum` bound index `j`). -/
theorem rule_hw_substBound_cvtFloat {B BOut : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {m : FMods} {dst src : FTy} {k : Nat} {j : ℤ} {a : SymTerm}
    (hscalar : dst.packed = false) (hsrcScalar : src.packed = false)
    (hm : m = {} ∨ m = { rnd := some .rn })
    (hchk : checkHwFitBound dst.fmt false B BOut = true)
    (ha : HwBoundHolds B unspecified envHw M0 src.fmt (substBound k j a)) :
    HwBoundHolds BOut unspecified envHw M0 dst.fmt
      (substBound k j (.app1 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) a)) := by
  have hMain := rule_hw_cvtFloat hscalar hsrcScalar hm hchk ha
  simp only [substBound]
  have hmk : SymTerm.mk1 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) (substBound k j a) =
      if substBound k j a = .unknown then .unknown
      else .app1 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) (substBound k j a) := by
    cases substBound k j a with
    | const x => simp [SymTerm.mk1, Fn1.eval, Fn1.isData]
    | unknown => rfl
    | app2 g x y =>
      cases g with
      | ibin op _ => cases op <;> simp [SymTerm.mk1, SymTerm.halfOfOr]
      | _ => simp [SymTerm.mk1, SymTerm.halfOfPack, SymTerm.laneHalf]
    | app3 g x y z => cases g <;> simp [SymTerm.mk1, SymTerm.laneHalf]
    | app1 g x => cases g <;> simp [SymTerm.mk1, SymTerm.laneHalf, SymTerm.truncOfZext]
    | var _ => simp [SymTerm.mk1]
  rw [hmk]
  split_ifs
  · exact ⟨hMain.1, fun _ h => by simp [SymTerm.hwVal] at h⟩
  · exact hMain

/-- `rule_hw_wgCall` under `substBound k j` (parametric over the `.reduce .msum` bound index `j`). -/
theorem rule_hw_substBound_wgCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {F : FloatFormat} {B : Dy}
    {k : Nat} {j : ℤ} {tArg kArg nArg : SymTerm}
    (hB0 : (0 : ℝ) ≤ B.toField)
    (hbody : ∀ t k' n : ℤ, HwBoundHolds B unspecified (envAtElem env0 d.depth t k' n) M0 F d.body) :
    HwBoundHolds B unspecified envHw M0 F
      (substBound k j (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg)) := by
  simp only [substBound]
  have hmk : SymTerm.mk3 (.wgElemOf d.group d.site d.part)
        (substBound k j tArg) (substBound k j kArg) (substBound k j nArg) = .unknown ∨
      SymTerm.mk3 (.wgElemOf d.group d.site d.part)
        (substBound k j tArg) (substBound k j kArg) (substBound k j nArg) =
        .app3 (.wgElemOf d.group d.site d.part) (substBound k j tArg) (substBound k j kArg) (substBound k j nArg) := by
    unfold SymTerm.mk3; split <;> (try split_ifs) <;> simp_all [Fn3.eval, Fn3.isData]
  rcases hmk with h | h <;> rw [h]
  · exact ⟨hB0, fun _ hv => by simp [SymTerm.hwVal] at hv⟩
  · exact rule_hw_wgCall hruns hag hd hB0 hbody

private theorem substBound_idxTermLen {k : Nat} {j : ℤ} :
    ∀ {t : SymTerm} {n : Nat}, idxTermLen t = some n →
      substBound k j t = .unknown ∨ idxTermLen (substBound k j t) = some n := by
  intro t
  induction t with
  | const z => intro n h; exact Or.inr h
  | app2 f a b _ ihb =>
    intro n h
    cases f with
    | idxCons =>
      simp only [idxTermLen, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      simp only [substBound]
      have hmk : SymTerm.mk2 .idxCons (substBound k j a) (substBound k j b) = .unknown ∨
          SymTerm.mk2 .idxCons (substBound k j a) (substBound k j b) =
            .app2 .idxCons (substBound k j a) (substBound k j b) := by
        unfold SymTerm.mk2; split <;> (try split_ifs) <;> simp_all [Fn2.eval, Fn2.isData]
      rcases hmk with h1 | h1
      · exact Or.inl h1
      · rcases ihb hm with hbU | hbLen
        · left
          rw [hbU]
          unfold SymTerm.mk2; split <;> simp_all
        · right
          rw [h1]
          simp [idxTermLen, hbLen]
    | _ => simp [idxTermLen] at h
  | _ => intro n h; simp [idxTermLen] at h

/-- `rule_hw_familyCall` under `substBound k j` (parametric over the `.reduce .msum` bound index `j`). -/
theorem rule_hw_substBound_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {F : FloatFormat} {B : Dy}
    {k : Nat} {j : ℤ} {tArg kArg iArg : SymTerm}
    (hB0 : (0 : ℝ) ≤ B.toField)
    (hiLen : idxTermLen iArg = some d.indices.length)
    (hbody : ∀ t k' : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      HwBoundHolds B unspecified (envAtIndices env0 d.depth t k' d.indices is) M0 F d.body) :
    HwBoundHolds B unspecified envHw M0 F
      (substBound k j (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg)) := by
  simp only [substBound]
  have hmk : SymTerm.mk3 (.familyReadOf d.group d.site d.part)
        (substBound k j tArg) (substBound k j kArg) (substBound k j iArg) = .unknown ∨
      SymTerm.mk3 (.familyReadOf d.group d.site d.part)
        (substBound k j tArg) (substBound k j kArg) (substBound k j iArg) =
        .app3 (.familyReadOf d.group d.site d.part) (substBound k j tArg) (substBound k j kArg) (substBound k j iArg) := by
    unfold SymTerm.mk3; split <;> (try split_ifs) <;> simp_all [Fn3.eval, Fn3.isData]
  rcases hmk with h | h
  · rw [h]; exact ⟨hB0, fun _ hv => by simp [SymTerm.hwVal] at hv⟩
  · rcases substBound_idxTermLen (k := k) (j := j) hiLen with hiU | hiLen'
    · have hU : SymTerm.mk3 (.familyReadOf d.group d.site d.part)
          (substBound k j tArg) (substBound k j kArg) (substBound k j iArg) = .unknown := by
        rw [hiU]; unfold SymTerm.mk3; split <;> simp_all
      rw [hU]; exact ⟨hB0, fun _ hv => by simp [SymTerm.hwVal] at hv⟩
    · rw [h]; exact rule_hw_familyCall hruns hag hd hB0 hiLen' hbody

/-- Hardware `HwDotBoundHolds` rule for a `.reduce .msum` dot-product `familyDef`
(`Σmma j ∈ [lo, hi), mul.f32(x, y)`), proving `dotPairs` structurally from `checkReduceMsumDot`
without unrolling `dot_ps_*` or `dp_*`. -/
theorem rule_hw_familyDot_reduceMsum_uniform {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {k : Nat} {lo hi : ℤ} {ty : FTy} {x y : SymTerm}
    {BA BB : Dy} (hBA0 : (0 : ℝ) ≤ BA.toField) (hBB0 : (0 : ℝ) ≤ BB.toField)
    {tArg kArg iArg : SymTerm} (hiLen : idxTermLen iArg = some d.indices.length)
    (hchk : checkReduceMsumDot S d k lo hi ty x y = true)
    (hxy : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      HwBoundHolds BA unspecified (envAtIndices env0 d.depth tv kv d.indices isv) M0 .fp32 (substBound k j x) ∧
      HwBoundHolds BB unspecified (envAtIndices env0 d.depth tv kv d.indices isv) M0 .fp32 (substBound k j y)) :
    HwDotBoundHolds ty (hi - lo).toNat BA BB unspecified envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  unfold checkReduceMsumDot at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hloHi⟩, htyOr⟩, _⟩, hbodyEq⟩, hwx⟩, hwy⟩, _⟩, _⟩, hsafeX⟩, hsafeY⟩ := hchk
  have hbody := symTermEq_eq hbodyEq
  have hty : ty = .f16 ∨ ty = .bf16 := htyOr.symm
  set n := (hi - lo).toNat
  set ps := (List.range n).map fun (i : ℕ) =>
    (x.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none,
     y.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none)
  have hdp : dotPairs d.body = some (ty, ps) := by
    rw [hbody]
    simp only [dotPairs, guard, Pure.pure, Bind.bind, hwx, hwy, ↓reduceIte,
      Option.bind_some, List.map_cons, List.map_nil, ps, n]
    congr 1; congr 1
    induction (List.range (hi - lo).toNat) with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  have hlenPs : ps.length = n := by simp [ps]
  rw [← hlenPs]
  refine rule_hw_familyDot_uniform hruns hag hd hty hdp hBA0 hBB0 hiLen ?_
  intro tv kv isv his p hp
  rw [List.mem_map] at hp
  obtain ⟨i, hiMem, rfl⟩ := hp
  rw [List.mem_range] at hiMem
  simp only [replace_eq_substBound_of_not_hasReduce (isSubstSafe_hasReduce_false hsafeX),
             replace_eq_substBound_of_not_hasReduce (isSubstSafe_hasReduce_false hsafeY)]
  exact hxy tv kv isv his (lo + i) (by omega) (by omega)

end FwdMsum

/-! ## 10. General `bf16` Bit-Widening, Arithmetic & 64-bit `bf16x4` Quad Hardware-Bound Rules -/

section HwWidenAndQuad

/-- Helper: hardware magnitude bound through `hwFit` under arbitrary `ftz` and `m.rnd ∈ {none, some .rn}`. -/
private theorem hwFit_abs_bound {ty : FTy} {m : FMods} (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    {B BOut : Dy} (hchk : checkHwFitBound ty.fmt m.ftz B BOut = true) {y : ℝ} (hy : |y| ≤ B.toField) :
    (0 : ℝ) ≤ BOut.toField ∧
    ∃ rH : ℝ, hwFit ty m (y : ExtReal ℝ) = some (rH : ExtReal ℝ) ∧ |rH| ≤ BOut.toField := by
  simp only [checkHwFitBound, Bool.and_eq_true] at hchk
  have hB0 : (0 : ℝ) ≤ B.toField := Dy.nonneg_sound hchk.1.1
  have hMax : (B.toField : ℝ) * (1 + (Dy.nearestUnit ty.fmt).toField) + (Dy.flushEta ty.fmt m.ftz).toField ≤
      ty.fmt.maxFinite := by
    have := Dy.le_sound (𝕜 := ℝ) hchk.1.2
    simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.maxFinite_toField] using this
  have hLeOut : (B.toField : ℝ) * (1 + (Dy.nearestUnit ty.fmt).toField) + (Dy.flushEta ty.fmt m.ftz).toField ≤
      BOut.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hchk.2
    simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_one] using this
  have hU0 : (0 : ℝ) ≤ (Dy.nearestUnit ty.fmt).toField := by
    rw [Dy.nearestUnit_toField]; positivity
  have hEta0 : (0 : ℝ) ≤ (Dy.flushEta ty.fmt m.ftz).toField := by
    rw [Dy.flushEta_toField]; cases m.ftz <;> simp <;> positivity
  have hyMax : |y| ≤ ty.fmt.maxFinite := by nlinarith
  obtain ⟨rH, hrH⟩ := hwFit_some_of_abs_le ty m.ftz hyMax
  have hrErr := abs_hwFit_sub_le ty { ftz := m.ftz } hrH hyMax
  have hUeq : (roundUnit ty.fmt none : ℝ) = (Dy.nearestUnit ty.fmt).toField := by
    rw [Dy.nearestUnit_toField]; rfl
  have hEtaLe : (fitEta ty.fmt { ftz := m.ftz } : ℝ) ≤ (Dy.flushEta ty.fmt m.ftz).toField := by
    rw [Dy.flushEta_toField]
    simp only [fitEta, roundEta]
    cases m.ftz
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · simp only [↓reduceIte]
      have h1 : (2 : ℝ) ^ (ty.fmt.emin - (ty.fmt.p : ℤ)) ≤ (2 : ℝ) ^ (ty.fmt.emin - (ty.fmt.p : ℤ) + 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (ty.fmt.emin - (ty.fmt.p : ℤ) + 1) ≤ (2 : ℝ) ^ ty.fmt.emin :=
        zpow_le_zpow_right₀ (by norm_num) (by unfold FloatFormat.p; omega)
      have h3 : (2 : ℝ) ^ (ty.fmt.emin + 1) = 2 ^ ty.fmt.emin + 2 ^ ty.fmt.emin := by
        rw [zpow_add₀ two_ne_zero, zpow_one]; ring
      linarith
  have hrAbs : |rH| ≤ BOut.toField := by
    have := abs_sub_abs_le_abs_sub rH y
    rw [hUeq] at hrErr
    have hmul : (Dy.nearestUnit ty.fmt).toField * |y| ≤ (Dy.nearestUnit ty.fmt).toField * B.toField :=
      mul_le_mul_of_nonneg_left hy hU0
    linarith
  refine ⟨by nlinarith, rH, ?_, hrAbs⟩
  rw [hwFit_eq_ftz_nearest ty hrnd]
  exact hrH

/-- Hardware-only magnitude bound on all 4 lanes of a 64-bit packed quad (`bf16x4` / `f16x4`). -/
def HwQuadBoundHolds (B : Dy) (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ))
    (M0 : Mem ℝ) (ty : FTy) (t : SymTerm) : Prop :=
  HwLaneBoundHolds B unspecified envHw M0 ty (.app1 (.lo .b64) t) ∧
  HwLaneBoundHolds B unspecified envHw M0 ty (.app1 (.hi .b64) t)

theorem rule_hw_lane_of_quad {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} {q : SymTerm} (isHi : Bool)
    (hq : HwQuadBoundHolds B unspecified envHw M0 ty q) :
    HwLaneBoundHolds B unspecified envHw M0 ty (.app1 (if isHi then .hi .b64 else .lo .b64) q) := by
  cases isHi
  · exact hq.1
  · exact hq.2

theorem rule_hw_lane_readWord {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : S.ReadsWithinList reads envHw M0)
    {r : ReadSummary} (hr : r ∈ reads) {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : Numerics.InputRange} (hρ : S.inputRange .bf16 r.view = some ρ) (hfin : ρ.negInf = false)
    (hxSe : ShiftExact x) {dLo dHi B : Dy}
    (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true)
    (hB : (dLo.abs.max dHi.abs).le B = true) :
    HwLaneBoundHolds B unspecified envHw M0 .bf16x2 x := by
  have hB' : max |(dLo.toField : ℝ)| |(dHi.toField : ℝ)| ≤ B.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hB
    rwa [Dy.toField_max, Dy.toField_abs, Dy.toField_abs] at this
  have hsh := rule_shift_lane_readWord (unspecified := unspecified) hreads (EnvShiftAgree.refl envHw) hr hx hρ hfin hxSe hchk hB
  refine ⟨(le_max_of_le_left (abs_nonneg _)).trans hB', fun vH hv hi => ?_⟩
  have hev : x.evalVal envHw M0 = some vH := by rwa [← hwVal_eq_evalVal unspecified envHw M0 x hxSe.1]
  have hsv : shiftVal S.shiftSites unspecified envHw envHw M0 x = some vH := by
    rw [shiftVal_of_noRounding (EnvShiftAgree.refl envHw) hxSe.1 hxSe.2]; exact hev
  obtain ⟨vH', hhw', hls⟩ := hsh.2 vH hsv
  rw [hv, Option.some.injEq] at hhw'; subst hhw'
  obtain ⟨ex, hw, _, hofH, hlo, hhi, herr⟩ := hls hi
  have hEq : hw = ex := by
    have h0 : |hw - ex| ≤ 0 := by cases hi <;> simpa [LaneDyEst.lane] using herr
    linarith [abs_nonpos_iff.mp h0]
  subst hEq
  have habs : |hw| ≤ B.toField := by
    have hlo' : dLo.toField ≤ hw := by cases hi <;> simpa [LaneDyEst.lane] using hlo
    have hhi' : hw ≤ dHi.toField := by cases hi <;> simpa [LaneDyEst.lane] using hhi
    have := DyEst.abs_le_size (e := ⟨Dy.zero, Dy.zero, dLo, dHi⟩) hlo' hhi'
    simp only [DyEst.size, Dy.toField_max, Dy.toField_abs] at this
    exact this.trans hB'
  exact ⟨hw, hofH, habs⟩

theorem rule_hw_lane_cvtPack {Ba Bb BOut : Dy} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm}
    (hchk : checkHwFitBound pt.fmt false (Ba.max Bb) BOut = true)
    (ha : HwBoundHolds Ba unspecified envHw M0 .fp32 a)
    (hb : HwBoundHolds Bb unspecified envHw M0 .fp32 b) :
    HwLaneBoundHolds BOut unspecified envHw M0 pt (.app2 (.cvtPack pt) a b) := by
  have hB0 : (0 : ℝ) ≤ BOut.toField := by
    have h0 : |(0 : ℝ)| ≤ (Ba.max Bb).toField := by
      rw [abs_zero, Dy.toField_max]; exact le_max_of_le_left ha.1
    exact (hwFit_abs_bound (ty := pt) (m := {}) (Or.inl rfl) hchk h0).1
  refine ⟨hB0, fun vH hv hi => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hv
  | some va =>
    cases hvb : b.hwVal unspecified envHw M0 with
    | none => simp [hva, hvb] at hv
    | some vb =>
      simp only [hva, hvb, Option.bind_some] at hv
      obtain ⟨xA, hofA, hleA⟩ := ha.2 va hva
      obtain ⟨xB, hofB, hleB⟩ := hb.2 vb hvb
      have hleA' : |xA| ≤ (Ba.max Bb).toField := by
        rw [Dy.toField_max]; exact le_max_of_le_left hleA
      have hleB' : |xB| ≤ (Ba.max Bb).toField := by
        rw [Dy.toField_max]; exact le_max_of_le_right hleB
      obtain ⟨_, rA, hrA, hAbsA⟩ := hwFit_abs_bound (ty := pt) (m := {}) (Or.inl rfl) hchk hleA'
      obtain ⟨_, rB, hrB, hAbsB⟩ := hwFit_abs_bound (ty := pt) (m := {}) (Or.inl rfl) hchk hleB'
      have hHw : Fn2.hwEvalWithInf unspecified envHw M0 (.cvtPack pt) va vb =
          some (.pair (.num pt.fmt rB) (.num pt.fmt rA)) := by
        apply fn2_hwEvalWithInf_of_some
        rw [hwEval_cvtPack unspecified envHw M0 pt hp]
        simp [hofA, hofB, hrA, hrB]
      rw [hHw, Option.some.injEq] at hv; subst hv
      cases hi with
      | false => exact ⟨rB, by simp [FP.elem, hp, Val.half, FP.ofVal], hAbsB⟩
      | true => exact ⟨rA, by simp [FP.elem, hp, Val.half, FP.ofVal], hAbsA⟩

theorem rule_hw_quad_opaque {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} {t : SymTerm}
    (hop : isOpaqueTerm t = true) (hB0 : B.nonneg = true) :
    HwQuadBoundHolds B unspecified envHw M0 ty t := by
  have hB : (0 : ℝ) ≤ B.toField := Dy.nonneg_sound hB0
  constructor
  · refine ⟨hB, fun _ hv => ?_⟩
    simp only [SymTerm.hwVal, hwVal_of_isOpaqueTerm hop, Option.bind_eq_bind, Option.bind_none] at hv
    cases hv
  · refine ⟨hB, fun _ hv => ?_⟩
    simp only [SymTerm.hwVal, hwVal_of_isOpaqueTerm hop, Option.bind_eq_bind, Option.bind_none] at hv
    cases hv

theorem rule_hw_quad_selp {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} {c a b : SymTerm}
    (ha : HwQuadBoundHolds B unspecified envHw M0 ty a)
    (hb : HwQuadBoundHolds B unspecified envHw M0 ty b) :
    HwQuadBoundHolds B unspecified envHw M0 ty (.app3 .selp c a b) := by
  have hSide (isHi : Bool)
      (hA : HwLaneBoundHolds B unspecified envHw M0 ty (.app1 (if isHi then .hi .b64 else .lo .b64) a))
      (hB : HwLaneBoundHolds B unspecified envHw M0 ty (.app1 (if isHi then .hi .b64 else .lo .b64) b)) :
      HwLaneBoundHolds B unspecified envHw M0 ty (.app1 (if isHi then .hi .b64 else .lo .b64) (.app3 .selp c a b)) := by
    refine ⟨hA.1, fun vH hv => ?_⟩
    conv_lhs at hv => unfold SymTerm.hwVal
    simp only [Option.bind_eq_bind] at hv
    cases hsel : (SymTerm.app3 .selp c a b).hwVal unspecified envHw M0 with
    | none => simp [hsel] at hv
    | some vs =>
      simp only [hsel, Option.bind_some] at hv
      conv_lhs at hsel => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hsel
      cases hc : c.hwVal unspecified envHw M0 with
      | none => simp [hc] at hsel
      | some cv =>
        simp only [hc, Option.bind_some] at hsel
        split_ifs at hsel with h1
        · exact hA.2 vH (by conv_lhs => unfold SymTerm.hwVal; simp [hsel, hv])
        · exact hB.2 vH (by conv_lhs => unfold SymTerm.hwVal; simp [hsel, hv])
  exact ⟨hSide false ha.1 hb.1, hSide true ha.2 hb.2⟩

theorem rule_hw_quad_readQuad {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : S.ReadsWithinList reads envHw M0)
    {r : ReadSummary} (hr : r ∈ reads) (hspan : r.span = 4) (hwidth : r.width = .w64)
    {ρ : Numerics.InputRange} (hρ : S.inputRange .bf16 r.view = some ρ) (hfin : ρ.negInf = false)
    (hloSe : ShiftExact (.app1 (.lo .b64) (.app1 (.initCell .w64) r.addr)))
    (hhiSe : ShiftExact (.app1 (.hi .b64) (.app1 (.initCell .w64) r.addr)))
    {dLo dHi B : Dy} (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true)
    (hB : (dLo.abs.max dHi.abs).le B = true) :
    HwQuadBoundHolds B unspecified envHw M0 .bf16x2 (.app1 (.initCell .w64) r.addr) := by
  have hloMem : .app1 (.lo .b64) (.app1 (.initCell .w64) r.addr) ∈ readWords r := by
    simp [readWords, hspan, hwidth]
  have hhiMem : .app1 (.hi .b64) (.app1 (.initCell .w64) r.addr) ∈ readWords r := by
    simp [readWords, hspan, hwidth]
  exact ⟨rule_hw_lane_readWord hreads hr hloMem hρ hfin hloSe hchk hB,
         rule_hw_lane_readWord hreads hr hhiMem hρ hfin hhiSe hchk hB⟩

theorem rule_hw_quad_pack64 {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} (hp : ty.packed = true) (hpart : ty.part = .w16) {lo hi : SymTerm}
    (hlo : HwLaneBoundHolds B unspecified envHw M0 ty lo)
    (hhi : HwLaneBoundHolds B unspecified envHw M0 ty hi) :
    HwQuadBoundHolds B unspecified envHw M0 ty (.app2 (.pack .b64) lo hi) := by
  have hSide (isHi : Bool) :
      HwLaneBoundHolds B unspecified envHw M0 ty
        (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) := by
    refine ⟨hlo.1, fun vH hv b => ?_⟩
    conv_lhs at hv => unfold SymTerm.hwVal
    simp only [Option.bind_eq_bind] at hv
    cases hpack : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 with
    | none => simp [hpack] at hv
    | some vp =>
      simp only [hpack, Option.bind_some] at hv
      have hR : (if isHi then Fn1.hi .b64 else Fn1.lo .b64).rounds = false := by cases isHi <;> rfl
      rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hR] at hv
      conv_lhs at hpack => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hpack
      cases hu : lo.hwVal unspecified envHw M0 with
      | none => simp [hu] at hpack
      | some uH =>
        cases hw : hi.hwVal unspecified envHw M0 with
        | none => simp [hu, hw] at hpack
        | some wH =>
          simp only [hu, hw, Option.bind_some] at hpack
          rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl] at hpack
          cases isHi with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hv
            obtain ⟨rH, hrH, he⟩ := ofElem_lo_pack_b64 envHw M0 hp hpart uH wH
            simp only [Option.bind_eq_bind, hpack, Option.bind_some, hv, Option.some.injEq] at hrH
            subst hrH
            obtain ⟨x, hof, hle⟩ := hlo.2 uH hu b
            exact ⟨x, (he b).trans hof, hle⟩
          | true =>
            simp only [↓reduceIte] at hv
            obtain ⟨rH, hrH, he⟩ := ofElem_hi_pack_b64 envHw M0 hp hpart uH wH
            simp only [Option.bind_eq_bind, hpack, Option.bind_some, hv, Option.some.injEq] at hrH
            subst hrH
            obtain ⟨x, hof, hle⟩ := hhi.2 wH hw b
            exact ⟨x, (he b).trans hof, hle⟩
  exact ⟨hSide false, hSide true⟩

theorem rule_hw_quad_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {ty : FTy} {B : Dy} {tArg kArg iArg : SymTerm}
    (hB0 : (0 : ℝ) ≤ B.toField) (hiLen : idxTermLen iArg = some d.indices.length)
    (hbody : ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      HwQuadBoundHolds B unspecified (envAtIndices env0 d.depth t k d.indices is) M0 ty d.body) :
    HwQuadBoundHolds B unspecified envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have hSide (isHi : Bool) :
      HwLaneBoundHolds B unspecified envHw M0 ty
        (.app1 (if isHi then .hi .b64 else .lo .b64) (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg)) := by
    refine ⟨hB0, fun vH hv => ?_⟩
    conv_lhs at hv => unfold SymTerm.hwVal
    simp only [Option.bind_eq_bind] at hv
    cases hfam : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal unspecified envHw M0 with
    | none => simp [hfam] at hv
    | some vf =>
      simp only [hfam, Option.bind_some] at hv
      conv_lhs at hfam => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hfam
      cases ht : tArg.hwVal unspecified envHw M0 with
      | none => simp [ht] at hfam
      | some vt =>
        cases hk : kArg.hwVal unspecified envHw M0 with
        | none => simp [ht, hk] at hfam
        | some vk =>
          cases hi : iArg.indexInts envHw with
          | none => simp [ht, hk, hi] at hfam
          | some isv =>
            simp only [ht, hk, hi, Option.bind_some] at hfam
            cases vt <;> cases vk <;> try (simp at hfam)
            rename_i tv kv
            have hlen : isv.length = d.indices.length := indexInts_length_of_idxTermLen hiLen hi
            rw [hag (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2] at hfam
            have hsub := hbody tv kv isv hlen
            cases isHi with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hv
              exact hsub.1.2 vH (by conv_lhs => unfold SymTerm.hwVal; simp [hfam, hv])
            | true =>
              simp only [↓reduceIte] at hv
              exact hsub.2.2 vH (by conv_lhs => unfold SymTerm.hwVal; simp [hfam, hv])
  exact ⟨hSide false, hSide true⟩

theorem rule_hw_widenShl_word {dLo dHi B : Dy} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {bas : Basic} {x : SymTerm}
    (hxNoR : x.noRounding = true) (hx : Bf16WordHolds dLo dHi unspecified envHw M0 x)
    (hB : (dLo.abs.max dHi.abs).le B = true) :
    HwBoundHolds B unspecified envHw M0 .fp32 (.app2 (.shl ⟨bas, .w32⟩) x (.const 16)) := by
  have hB' : max |(dLo.toField : ℝ)| |(dHi.toField : ℝ)| ≤ B.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hB
    rwa [Dy.toField_max, Dy.toField_abs, Dy.toField_abs] at this
  refine ⟨(le_max_of_le_left (abs_nonneg _)).trans hB', fun vH hv => ?_⟩
  have hNoR : (SymTerm.app2 (.shl ⟨bas, .w32⟩) x (.const 16)).noRounding = true := by
    simp [SymTerm.noRounding, Fn2.rounds, hxNoR]
  rw [hwVal_eq_evalVal unspecified envHw M0 _ hNoR] at hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
  cases hvx : x.evalVal envHw M0 with
  | none => simp [hvx] at hv
  | some vx =>
    simp only [hvx, Option.bind_some] at hv
    have hxEx : exactVal envHw M0 x = some vx := by rw [exactVal_of_noRounding hxNoR, hvx]
    obtain ⟨_, hword, hlo, _⟩ := hx vx hxEx
    obtain ⟨u, hu, hofEq⟩ := widen_shl envHw M0 bas hword hv
    obtain ⟨val, hof, hvLo, hvHi⟩ := hlo u hu
    rw [hof] at hofEq
    have hSz := DyEst.abs_le_size (e := ⟨Dy.zero, Dy.zero, dLo, dHi⟩) hvLo hvHi
    simp only [DyEst.size, Dy.toField_max, Dy.toField_abs] at hSz
    exact ⟨val, hofEq, hSz.trans hB'⟩

theorem rule_hw_widenAnd_word {dLo dHi B : Dy} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {bas : Basic}
    {m : ℤ} (hm : m = 0xFFFF0000 ∨ m = -65536) {x : SymTerm}
    (hxNoR : x.noRounding = true) (hx : Bf16WordHolds dLo dHi unspecified envHw M0 x)
    (hB : (dLo.abs.max dHi.abs).le B = true) :
    HwBoundHolds B unspecified envHw M0 .fp32 (.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)) := by
  have hB' : max |(dLo.toField : ℝ)| |(dHi.toField : ℝ)| ≤ B.toField := by
    have := Dy.le_sound (𝕜 := ℝ) hB
    rwa [Dy.toField_max, Dy.toField_abs, Dy.toField_abs] at this
  refine ⟨(le_max_of_le_left (abs_nonneg _)).trans hB', fun vH hv => ?_⟩
  have hNoR : (SymTerm.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)).noRounding = true := by
    simp [SymTerm.noRounding, Fn2.rounds, hxNoR]
  rw [hwVal_eq_evalVal unspecified envHw M0 _ hNoR] at hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
  cases hvx : x.evalVal envHw M0 with
  | none => simp [hvx] at hv
  | some vx =>
    simp only [hvx, Option.bind_some] at hv
    have hxEx : exactVal envHw M0 x = some vx := by rw [exactVal_of_noRounding hxNoR, hvx]
    obtain ⟨_, hword, _, hhi⟩ := hx vx hxEx
    obtain ⟨u, hu, hofEq⟩ := widen_and_mask envHw M0 bas hm hword hv
    obtain ⟨val, hof, hvLo, hvHi⟩ := hhi u hu
    rw [hof] at hofEq
    have hSz := DyEst.abs_le_size (e := ⟨Dy.zero, Dy.zero, dLo, dHi⟩) hvLo hvHi
    simp only [DyEst.size, Dy.toField_max, Dy.toField_abs] at hSz
    exact ⟨val, hofEq, hSz.trans hB'⟩

theorem rule_hw_fun1Neg {B BOut : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {m : FMods} {ty : FTy} {a : SymTerm}
    (hscalar : ty.packed = false) (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    (hchk : checkHwFitBound ty.fmt m.ftz B BOut = true)
    (ha : HwBoundHolds B unspecified envHw M0 ty.fmt a) :
    HwBoundHolds BOut unspecified envHw M0 ty.fmt (.app1 (.fun1 .neg m ty) a) := by
  have hB0 : (0 : ℝ) ≤ BOut.toField :=
    (hwFit_abs_bound (ty := ty) (m := m) hrnd hchk (by rw [abs_zero]; exact ha.1)).1
  refine ⟨hB0, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hv
  | some va =>
    simp only [hva, Option.bind_some] at hv
    obtain ⟨xH, hof, hxB⟩ := ha.2 va hva
    have hyB : |-flushVal ty.fmt m.ftz xH| ≤ B.toField := by
      rw [abs_neg]; exact (abs_flushVal_le ty.fmt m.ftz xH).trans hxB
    obtain ⟨_, rH, hrH, hrAbs⟩ := hwFit_abs_bound (ty := ty) (m := m) hrnd hchk hyB
    have hHw : Fn1.hwEvalWithInf unspecified M0 (.fun1 .neg m ty) va = some (.num ty.fmt rH) := by
      apply fn1_hwEvalWithInf_of_some
      simp only [Fn1.hwEval, FUn.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hscalar,
        elem_of_ofVal hscalar hof, Option.bind_eq_bind, Option.map_some, Option.bind_some,
        flushIn_coe, FP.un, FP.neg, hrH]
    rw [hHw, Option.some.injEq] at hv; subst hv
    exact ⟨rH, by simp [FP.ofVal], hrAbs⟩

/-- Decidable hardware magnitude bound check for `fbin` (`add`, `sub`, `mul`). -/
def checkHwFbin (F : FloatFormat) (op : FBin) (ftz : Bool) (Ba Bb BOut : Dy) : Bool :=
  let raw? : Option Dy := match op with
    | .add | .sub => some (Ba.add Bb)
    | .mul => some (Ba.mul Bb)
    | _ => none
  match raw? with
  | some raw => Ba.nonneg && Bb.nonneg && checkHwFitBound F ftz raw BOut
  | none => false

theorem rule_hw_fbin {Ba Bb BOut : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {op : FBin} {m : FMods} {ty : FTy} {a b : SymTerm}
    (hscalar : ty.packed = false) (hsat : m.sat = false) (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    (hchk : checkHwFbin ty.fmt op m.ftz Ba Bb BOut = true)
    (ha : HwBoundHolds Ba unspecified envHw M0 ty.fmt a)
    (hb : HwBoundHolds Bb unspecified envHw M0 ty.fmt b) :
    HwBoundHolds BOut unspecified envHw M0 ty.fmt (.app2 (.fbin op m ty) a b) := by
  unfold checkHwFbin at hchk
  cases op <;> simp only [reduceCtorEq] at hchk
  · -- add
    simp only [Bool.and_eq_true] at hchk
    have hFit := hchk.2
    have hRaw0 : (0 : ℝ) ≤ (Ba.add Bb).toField := by rw [Dy.toField_add]; exact add_nonneg ha.1 hb.1
    have hB0 : (0 : ℝ) ≤ BOut.toField :=
      (hwFit_abs_bound (ty := ty) (m := m) hrnd hFit (by rw [abs_zero]; exact hRaw0)).1
    refine ⟨hB0, fun vH hv => ?_⟩
    simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
    cases hva : a.hwVal unspecified envHw M0 with
    | none => simp [hva] at hv
    | some va =>
      cases hvb : b.hwVal unspecified envHw M0 with
      | none => simp [hva, hvb] at hv
      | some vb =>
        simp only [hva, hvb, Option.bind_some] at hv
        obtain ⟨xH, hofX, hxB⟩ := ha.2 va hva
        obtain ⟨yH, hofY, hyB⟩ := hb.2 vb hvb
        have hfxB : |flushVal ty.fmt m.ftz xH| ≤ Ba.toField := (abs_flushVal_le _ _ _).trans hxB
        have hfyB : |flushVal ty.fmt m.ftz yH| ≤ Bb.toField := (abs_flushVal_le _ _ _).trans hyB
        have hsumB : |flushVal ty.fmt m.ftz xH + flushVal ty.fmt m.ftz yH| ≤ (Ba.add Bb).toField := by
          rw [Dy.toField_add]; exact (abs_add_le _ _).trans (add_le_add hfxB hfyB)
        obtain ⟨_, rH, hrH, hrAbs⟩ := hwFit_abs_bound (ty := ty) (m := m) hrnd hFit hsumB
        have hHw : Fn2.hwEvalWithInf unspecified envHw M0 (.fbin .add m ty) va vb = some (.num ty.fmt rH) := by
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hscalar, hsat, Bool.false_eq_true,
            elem_of_ofVal hscalar hofX, elem_of_ofVal hscalar hofY, Option.map_some, flushIn_coe,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def, FP.bin, FP.add, hrH]
        rw [hHw, Option.some.injEq] at hv; subst hv
        exact ⟨rH, by simp [FP.ofVal], hrAbs⟩
  · -- sub
    simp only [Bool.and_eq_true] at hchk
    have hFit := hchk.2
    have hRaw0 : (0 : ℝ) ≤ (Ba.add Bb).toField := by rw [Dy.toField_add]; exact add_nonneg ha.1 hb.1
    have hB0 : (0 : ℝ) ≤ BOut.toField :=
      (hwFit_abs_bound (ty := ty) (m := m) hrnd hFit (by rw [abs_zero]; exact hRaw0)).1
    refine ⟨hB0, fun vH hv => ?_⟩
    simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
    cases hva : a.hwVal unspecified envHw M0 with
    | none => simp [hva] at hv
    | some va =>
      cases hvb : b.hwVal unspecified envHw M0 with
      | none => simp [hva, hvb] at hv
      | some vb =>
        simp only [hva, hvb, Option.bind_some] at hv
        obtain ⟨xH, hofX, hxB⟩ := ha.2 va hva
        obtain ⟨yH, hofY, hyB⟩ := hb.2 vb hvb
        have hfxB : |flushVal ty.fmt m.ftz xH| ≤ Ba.toField := (abs_flushVal_le _ _ _).trans hxB
        have hfyB : |flushVal ty.fmt m.ftz yH| ≤ Bb.toField := (abs_flushVal_le _ _ _).trans hyB
        have hsubB : |flushVal ty.fmt m.ftz xH - flushVal ty.fmt m.ftz yH| ≤ (Ba.add Bb).toField := by
          rw [Dy.toField_add]; exact (abs_sub _ _).trans (add_le_add hfxB hfyB)
        obtain ⟨_, rH, hrH, hrAbs⟩ := hwFit_abs_bound (ty := ty) (m := m) hrnd hFit hsubB
        have hHw : Fn2.hwEvalWithInf unspecified envHw M0 (.fbin .sub m ty) va vb = some (.num ty.fmt rH) := by
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hscalar, hsat, Bool.false_eq_true,
            elem_of_ofVal hscalar hofX, elem_of_ofVal hscalar hofY, Option.map_some, flushIn_coe,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def, FP.bin, FP.sub, FP.add, FP.neg,
            ← sub_eq_add_neg, hrH]
        rw [hHw, Option.some.injEq] at hv; subst hv
        exact ⟨rH, by simp [FP.ofVal], hrAbs⟩
  · -- mul
    simp only [Bool.and_eq_true] at hchk
    have hFit := hchk.2
    have hRaw0 : (0 : ℝ) ≤ (Ba.mul Bb).toField := by rw [Dy.toField_mul]; exact mul_nonneg ha.1 hb.1
    have hB0 : (0 : ℝ) ≤ BOut.toField :=
      (hwFit_abs_bound (ty := ty) (m := m) hrnd hFit (by rw [abs_zero]; exact hRaw0)).1
    refine ⟨hB0, fun vH hv => ?_⟩
    simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
    cases hva : a.hwVal unspecified envHw M0 with
    | none => simp [hva] at hv
    | some va =>
      cases hvb : b.hwVal unspecified envHw M0 with
      | none => simp [hva, hvb] at hv
      | some vb =>
        simp only [hva, hvb, Option.bind_some] at hv
        obtain ⟨xH, hofX, hxB⟩ := ha.2 va hva
        obtain ⟨yH, hofY, hyB⟩ := hb.2 vb hvb
        have hfxB : |flushVal ty.fmt m.ftz xH| ≤ Ba.toField := (abs_flushVal_le _ _ _).trans hxB
        have hfyB : |flushVal ty.fmt m.ftz yH| ≤ Bb.toField := (abs_flushVal_le _ _ _).trans hyB
        have hmulB : |flushVal ty.fmt m.ftz xH * flushVal ty.fmt m.ftz yH| ≤ (Ba.mul Bb).toField := by
          rw [Dy.toField_mul, abs_mul]; exact mul_le_mul hfxB hfyB (abs_nonneg _) ha.1
        obtain ⟨_, rH, hrH, hrAbs⟩ := hwFit_abs_bound (ty := ty) (m := m) hrnd hFit hmulB
        have hHw : Fn2.hwEvalWithInf unspecified envHw M0 (.fbin .mul m ty) va vb = some (.num ty.fmt rH) := by
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hscalar, hsat, Bool.false_eq_true,
            elem_of_ofVal hscalar hofX, elem_of_ofVal hscalar hofY, Option.map_some, flushIn_coe,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def, FP.bin, FP.mul, hrH]
        rw [hHw, Option.some.injEq] at hv; subst hv
        exact ⟨rH, by simp [FP.ofVal], hrAbs⟩

/-- Decidable hardware magnitude bound check for `ffma`. -/
def checkHwFfma (F : FloatFormat) (ftz : Bool) (Ba Bb Bc BOut : Dy) : Bool :=
  Ba.nonneg && Bb.nonneg && Bc.nonneg && checkHwFitBound F ftz ((Ba.mul Bb).add Bc) BOut

theorem rule_hw_ffma {Ba Bb Bc BOut : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {m : FMods} {ty : FTy} {a b c : SymTerm}
    (hscalar : ty.packed = false) (hsat : m.sat = false) (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    (hchk : checkHwFfma ty.fmt m.ftz Ba Bb Bc BOut = true)
    (ha : HwBoundHolds Ba unspecified envHw M0 ty.fmt a)
    (hb : HwBoundHolds Bb unspecified envHw M0 ty.fmt b)
    (hc : HwBoundHolds Bc unspecified envHw M0 ty.fmt c) :
    HwBoundHolds BOut unspecified envHw M0 ty.fmt (.app3 (.ffma m ty) a b c) := by
  simp only [checkHwFfma, Bool.and_eq_true] at hchk
  have hFit := hchk.2
  have hRaw0 : (0 : ℝ) ≤ ((Ba.mul Bb).add Bc).toField := by
    rw [Dy.toField_add, Dy.toField_mul]; exact add_nonneg (mul_nonneg ha.1 hb.1) hc.1
  have hB0 : (0 : ℝ) ≤ BOut.toField :=
    (hwFit_abs_bound (ty := ty) (m := m) hrnd hFit (by rw [abs_zero]; exact hRaw0)).1
  refine ⟨hB0, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hva : a.hwVal unspecified envHw M0 with
  | none => simp [hva] at hv
  | some va =>
    cases hvb : b.hwVal unspecified envHw M0 with
    | none => simp [hva, hvb] at hv
    | some vb =>
      cases hvc : c.hwVal unspecified envHw M0 with
      | none => simp [hva, hvb, hvc] at hv
      | some vc =>
        simp only [hva, hvb, hvc, Option.bind_some] at hv
        obtain ⟨xH, hofX, hxB⟩ := ha.2 va hva
        obtain ⟨yH, hofY, hyB⟩ := hb.2 vb hvb
        obtain ⟨zH, hofZ, hzB⟩ := hc.2 vc hvc
        have hfxB : |flushVal ty.fmt m.ftz xH| ≤ Ba.toField := (abs_flushVal_le _ _ _).trans hxB
        have hfyB : |flushVal ty.fmt m.ftz yH| ≤ Bb.toField := (abs_flushVal_le _ _ _).trans hyB
        have hfzB : |flushVal ty.fmt m.ftz zH| ≤ Bc.toField := (abs_flushVal_le _ _ _).trans hzB
        have hfmaB : |flushVal ty.fmt m.ftz xH * flushVal ty.fmt m.ftz yH + flushVal ty.fmt m.ftz zH| ≤
            ((Ba.mul Bb).add Bc).toField := by
          rw [Dy.toField_add, Dy.toField_mul]
          calc |flushVal ty.fmt m.ftz xH * flushVal ty.fmt m.ftz yH + flushVal ty.fmt m.ftz zH|
              ≤ |flushVal ty.fmt m.ftz xH * flushVal ty.fmt m.ftz yH| + |flushVal ty.fmt m.ftz zH| := abs_add_le _ _
            _ = |flushVal ty.fmt m.ftz xH| * |flushVal ty.fmt m.ftz yH| + |flushVal ty.fmt m.ftz zH| := by rw [abs_mul]
            _ ≤ Ba.toField * Bb.toField + Bc.toField :=
                add_le_add (mul_le_mul hfxB hfyB (abs_nonneg _) ha.1) hfzB
        obtain ⟨_, rH, hrH, hrAbs⟩ := hwFit_abs_bound (ty := ty) (m := m) hrnd hFit hfmaB
        have hHw : Fn3.hwEvalWithInf (.ffma m ty) va vb vc = some (.num ty.fmt rH) := by
          apply fn3_hwEvalWithInf_of_some
          simp only [Fn3.hwEval, hwLanes_scalar _ _ _ hscalar, hsat, Bool.false_eq_true, ↓reduceIte,
            elem_of_ofVal hscalar hofX, elem_of_ofVal hscalar hofY, elem_of_ofVal hscalar hofZ,
            Option.map_some, flushIn_coe, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            FP.fma, FP.mul, FP.add, hrH]
        rw [hHw, Option.some.injEq] at hv; subst hv
        exact ⟨rH, by simp [FP.ofVal], hrAbs⟩

theorem rule_hw_quad_constZero {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) (hB : B.nonneg = true) :
    HwQuadBoundHolds B unspecified envHw M0 ty (.const 0) := by
  have hSide (isHi : Bool) :
      HwLaneBoundHolds B unspecified envHw M0 ty (.app1 (if isHi then .hi .b64 else .lo .b64) (.const 0)) := by
    have h0 := rule_hw_lane_constZero (unspecified := unspecified) (envHw := envHw) (M0 := M0) hty hB
    refine ⟨h0.1, fun vH hv => ?_⟩
    conv_lhs at hv => unfold SymTerm.hwVal
    have hR : (if isHi then Fn1.hi .b64 else Fn1.lo .b64).rounds = false := by cases isHi <;> rfl
    simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hR] at hv
    have hEq : Fn1.evalVal M0 (if isHi then .hi .b64 else .lo .b64) (.int 0) = some (.int 0) := by
      cases isHi <;> simp [Fn1.evalVal, Fn1.isData, Fn1.eval]
    rw [hEq, Option.some.injEq] at hv; subst hv
    exact h0.2 (.int 0) rfl
  exact ⟨hSide false, hSide true⟩

theorem rule_shift_writeQuad_constZero {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {ty : FTy}
    (hty : ty = .f16x2 ∨ ty = .bf16x2) :
    ShiftWriteHolds sites unspecified envS envHw M0
      (.halves .b64
        (.pair ty (⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩)
          (some (⟨Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero⟩)))
        (.pair ty (⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩)
          (some (⟨Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero⟩))))
      (.const 0) := by
  have hSide (isHi : Bool) :
      ShiftWriteHolds sites unspecified envS envHw M0
        (.pair ty (⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩)
          (some (⟨Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero⟩)))
        (.app1 (if isHi then .hi .b64 else .lo .b64) (.const 0)) := by
    have h0 := rule_shift_writePair_constZero (sites := sites) (unspecified := unspecified)
      (envS := envS) (envHw := envHw) (M0 := M0) hty
    refine shiftWrite_lift_pointwise ?_ h0
    intro v hv
    have hR : (if isHi then Fn1.hi .b64 else Fn1.lo .b64).rounds = false := by cases isHi <;> rfl
    have hEq : Fn1.evalVal M0 (if isHi then .hi .b64 else .lo .b64) (.int 0) = some (.int 0) := by
      cases isHi <;> simp [Fn1.evalVal, Fn1.isData, Fn1.eval]
    have hnm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) (.const 0)) = false := by cases isHi <;> rfl
    have hns : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) (.const 0)) = false := by cases isHi <;> rfl
    obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvp; subst hvp
    rw [hEq, Option.some.injEq] at hfe; subst hfe
    refine ⟨rfl, ?_⟩
    conv_lhs => unfold SymTerm.hwVal
    simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hR, hEq]
  exact ⟨hSide false, hSide true⟩

theorem rule_hw_lane_weaken {B B' : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} {t : SymTerm}
    (hle : B.le B' = true) (h : HwLaneBoundHolds B unspecified envHw M0 ty t) :
    HwLaneBoundHolds B' unspecified envHw M0 ty t :=
  ⟨h.1.trans (Dy.le_sound hle), fun vH hv hi =>
    let ⟨xH, hof, hx⟩ := h.2 vH hv hi
    ⟨xH, hof, hx.trans (Dy.le_sound hle)⟩⟩

theorem rule_hw_quad_weaken {B B' : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ty : FTy} {t : SymTerm}
    (hle : B.le B' = true) (h : HwQuadBoundHolds B unspecified envHw M0 ty t) :
    HwQuadBoundHolds B' unspecified envHw M0 ty t :=
  ⟨rule_hw_lane_weaken hle h.1, rule_hw_lane_weaken hle h.2⟩

/-- Hardware value of a 32-bit term is a `.bf16` word (`Val.IsWordOf .bf16`). -/
def HwBf16Word (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ))
    (M0 : Mem ℝ) (t : SymTerm) : Prop :=
  ∀ vH, t.hwVal unspecified envHw M0 = some vH → vH.IsWordOf .bf16

/-- Both 32-bit halves of a 64-bit quad term satisfy `HwBf16Word`. -/
def HwQuadWord (unspecified : Unspecified ℝ) (envHw : Var → Option (Val ℝ))
    (M0 : Mem ℝ) (q : SymTerm) : Prop :=
  HwBf16Word unspecified envHw M0 (.app1 (.lo .b64) q) ∧
  HwBf16Word unspecified envHw M0 (.app1 (.hi .b64) q)

/-- General rule: exact `bf16 → fp32` low-lane widening `shl.b32 x 16` from ANY `HwLaneBoundHolds` + `HwBf16Word`. -/
theorem rule_hw_widenShl_laneWord {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {bas : Basic} {x : SymTerm}
    (hx : HwLaneBoundHolds B unspecified envHw M0 .bf16x2 x)
    (hW : HwBf16Word unspecified envHw M0 x) :
    HwBoundHolds B unspecified envHw M0 .fp32 (.app2 (.shl ⟨bas, .w32⟩) x (.const 16)) := by
  refine ⟨hx.1, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hvx : x.hwVal unspecified envHw M0 with
  | none => simp [hvx] at hv
  | some vx =>
    simp only [hvx, Option.bind_some,
      fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.shl ⟨bas, .w32⟩) rfl] at hv
    have hvxW := hW vx hvx
    obtain ⟨u, hu, hofEq⟩ := widen_shl envHw M0 bas hvxW hv
    rw [← elem_bf16x2_of_lo hvxW hu] at hofEq
    obtain ⟨xH, hof, hle⟩ := hx.2 vx hvx false
    rw [hof] at hofEq
    exact ⟨xH, hofEq, hle⟩

/-- General rule: exact `bf16 → fp32` high-lane widening `and.b32 x mask` (`0xFFFF0000` / `-65536`)
from ANY `HwLaneBoundHolds` + `HwBf16Word`. -/
theorem rule_hw_widenAnd_laneWord {B : Dy} {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {bas : Basic} {m : ℤ} (hm : m = 0xFFFF0000 ∨ m = -65536) {x : SymTerm}
    (hx : HwLaneBoundHolds B unspecified envHw M0 .bf16x2 x)
    (hW : HwBf16Word unspecified envHw M0 x) :
    HwBoundHolds B unspecified envHw M0 .fp32 (.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)) := by
  refine ⟨hx.1, fun vH hv => ?_⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases hvx : x.hwVal unspecified envHw M0 with
  | none => simp [hvx] at hv
  | some vx =>
    simp only [hvx, Option.bind_some,
      fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.ibin .and ⟨bas, .w32⟩) rfl] at hv
    have hvxW := hW vx hvx
    obtain ⟨u, hu, hofEq⟩ := widen_and_mask envHw M0 bas hm hvxW hv
    rw [← elem_bf16x2_of_hi hvxW hu] at hofEq
    obtain ⟨xH, hof, hle⟩ := hx.2 vx hvx true
    rw [hof] at hofEq
    exact ⟨xH, hofEq, hle⟩

theorem rule_hw_word_opaque {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {t : SymTerm} (hop : isOpaqueTerm t = true) :
    HwBf16Word unspecified envHw M0 t :=
  fun _ hv => by rw [hwVal_of_isOpaqueTerm hop] at hv; cases hv

theorem rule_hw_word_constZero {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} :
    HwBf16Word unspecified envHw M0 (.const 0) :=
  fun _ hv => by simp [SymTerm.hwVal] at hv; subst hv; exact Or.inl ⟨0, rfl⟩

theorem rule_hw_word_readWord {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : S.ReadsWithinList reads envHw M0)
    {r : ReadSummary} (hr : r ∈ reads) {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : Numerics.InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hxNoR : x.noRounding = true) :
    HwBf16Word unspecified envHw M0 x :=
  fun vH hv => by
    rw [hwVal_eq_evalVal unspecified envHw M0 x hxNoR] at hv
    exact hreads.2.2.1 r hr x hx .bf16 ρ hρ vH hv

theorem rule_hw_word_cvtPack {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {a b : SymTerm} :
    HwBf16Word unspecified envHw M0 (.app2 (.cvtPack .bf16x2) a b) :=
  (rule_shift_word_cvtPack (sites := []) (unspecified := unspecified) (envS := envHw) (envHw := envHw) (M0 := M0)).2

theorem rule_hw_word_selp {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {c a b : SymTerm}
    (ha : HwBf16Word unspecified envHw M0 a)
    (hb : HwBf16Word unspecified envHw M0 b) :
    HwBf16Word unspecified envHw M0 (.app3 .selp c a b) := by
  intro vH hv
  conv_lhs at hv => unfold SymTerm.hwVal
  simp only [Option.bind_eq_bind] at hv
  cases hc : c.hwVal unspecified envHw M0 with
  | none => simp [hc] at hv
  | some vc =>
    simp only [hc, Option.bind_some] at hv
    split_ifs at hv
    · exact ha vH hv
    · exact hb vH hv

theorem rule_hw_word_of_quad {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {q : SymTerm} (isHi : Bool)
    (hq : HwQuadWord unspecified envHw M0 q) :
    HwBf16Word unspecified envHw M0 (.app1 (if isHi then .hi .b64 else .lo .b64) q) := by
  cases isHi
  · exact hq.1
  · exact hq.2

theorem rule_hw_quadWord_opaque {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {t : SymTerm} (hop : isOpaqueTerm t = true) :
    HwQuadWord unspecified envHw M0 t :=
  ⟨(rule_shift_quadWord_opaque (sites := []) (unspecified := unspecified) (envS := envHw) (envHw := envHw) (M0 := M0) hop).1.2,
   (rule_shift_quadWord_opaque (sites := []) (unspecified := unspecified) (envS := envHw) (envHw := envHw) (M0 := M0) hop).2.2⟩

theorem rule_hw_quadWord_constZero {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} :
    HwQuadWord unspecified envHw M0 (.const 0) :=
  ⟨(rule_shift_quadWord_constZero (sites := []) (unspecified := unspecified) (envS := envHw) (envHw := envHw) (M0 := M0)).1.2,
   (rule_shift_quadWord_constZero (sites := []) (unspecified := unspecified) (envS := envHw) (envHw := envHw) (M0 := M0)).2.2⟩

theorem rule_hw_quadWord_readQuad {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : S.ReadsWithinList reads envHw M0)
    {r : ReadSummary} (hr : r ∈ reads) (hspan : r.span = 4) (hwidth : r.width = .w64)
    {ρ : Numerics.InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hloNoR : (SymTerm.app1 (.lo .b64) (.app1 (.initCell .w64) r.addr)).noRounding = true)
    (hhiNoR : (SymTerm.app1 (.hi .b64) (.app1 (.initCell .w64) r.addr)).noRounding = true) :
    HwQuadWord unspecified envHw M0 (.app1 (.initCell .w64) r.addr) := by
  have hloMem : .app1 (.lo .b64) (.app1 (.initCell .w64) r.addr) ∈ readWords r := by simp [readWords, hspan, hwidth]
  have hhiMem : .app1 (.hi .b64) (.app1 (.initCell .w64) r.addr) ∈ readWords r := by simp [readWords, hspan, hwidth]
  exact ⟨rule_hw_word_readWord hreads hr hloMem hρ hloNoR,
         rule_hw_word_readWord hreads hr hhiMem hρ hhiNoR⟩

theorem rule_hw_quadWord_pack64 {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {lo hi : SymTerm}
    (hlo : HwBf16Word unspecified envHw M0 lo)
    (hhi : HwBf16Word unspecified envHw M0 hi) :
    HwQuadWord unspecified envHw M0 (.app2 (.pack .b64) lo hi) := by
  have hSide (isHi : Bool) : HwBf16Word unspecified envHw M0
      (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) := by
    have hR : (if isHi then Fn1.hi .b64 else Fn1.lo .b64).rounds = false := by cases isHi <;> rfl
    intro vH hv
    conv_lhs at hv => unfold SymTerm.hwVal
    simp only [Option.bind_eq_bind] at hv
    cases hpack : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 with
    | none => simp [hpack] at hv
    | some vp =>
      simp only [hpack, Option.bind_some, fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hR] at hv
      conv_lhs at hpack => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hpack
      cases hu : lo.hwVal unspecified envHw M0 with
      | none => simp [hu] at hpack
      | some uH =>
        cases hw : hi.hwVal unspecified envHw M0 with
        | none => simp [hu, hw] at hpack
        | some wH =>
          simp only [hu, hw, Option.bind_some,
            fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl] at hpack
          cases uH <;> cases wH
          case int.int x y =>
            cases isHi <;>
              (simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
                Option.map_some, Option.some.injEq] at hpack
               subst hpack
               simp only [Bool.false_eq_true, ↓reduceIte, Fn1.evalVal, Fn1.isData, Fn1.eval,
                 Option.map_some, Option.some.injEq] at hv
               subst hv; exact Or.inl ⟨_, rfl⟩)
          all_goals
            rw [evalVal_pack_b64_pair envHw M0 _ _ (by simp), Option.some.injEq] at hpack
            subst hpack
            cases isHi
            · simp only [Bool.false_eq_true, ↓reduceIte, evalVal_lo_b64_pair, Option.some.injEq] at hv
              subst hv; exact hlo _ hu
            · simp only [↓reduceIte, evalVal_hi_b64_pair, Option.some.injEq] at hv
              subst hv; exact hhi _ hw
  exact ⟨hSide false, hSide true⟩

theorem rule_hw_quadWord_selp {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {c a b : SymTerm}
    (ha : HwQuadWord unspecified envHw M0 a)
    (hb : HwQuadWord unspecified envHw M0 b) :
    HwQuadWord unspecified envHw M0 (.app3 .selp c a b) := by
  have hSide (isHi : Bool)
      (hA : HwBf16Word unspecified envHw M0 (.app1 (if isHi then .hi .b64 else .lo .b64) a))
      (hB : HwBf16Word unspecified envHw M0 (.app1 (if isHi then .hi .b64 else .lo .b64) b)) :
      HwBf16Word unspecified envHw M0 (.app1 (if isHi then .hi .b64 else .lo .b64) (.app3 .selp c a b)) := by
    intro vH hv
    conv_lhs at hv => unfold SymTerm.hwVal
    simp only [Option.bind_eq_bind] at hv
    cases hsel : (SymTerm.app3 .selp c a b).hwVal unspecified envHw M0 with
    | none => simp [hsel] at hv
    | some vs =>
      simp only [hsel, Option.bind_some] at hv
      conv_lhs at hsel => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hsel
      cases hc : c.hwVal unspecified envHw M0 with
      | none => simp [hc] at hsel
      | some vc =>
        simp only [hc, Option.bind_some] at hsel
        split_ifs at hsel
        · exact hA vH (by conv_lhs => unfold SymTerm.hwVal; simp [hsel, hv])
        · exact hB vH (by conv_lhs => unfold SymTerm.hwVal; simp [hsel, hv])
  exact ⟨hSide false ha.1 hb.1, hSide true ha.2 hb.2⟩

theorem rule_hw_quadWord_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {tArg kArg iArg : SymTerm}
    (hiLen : idxTermLen iArg = some d.indices.length)
    (hbody : ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      HwQuadWord unspecified (envAtIndices env0 d.depth t k d.indices is) M0 d.body) :
    HwQuadWord unspecified envHw M0 (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have hSide (isHi : Bool) : HwBf16Word unspecified envHw M0
      (.app1 (if isHi then .hi .b64 else .lo .b64) (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg)) := by
    intro vH hv
    conv_lhs at hv => unfold SymTerm.hwVal
    simp only [Option.bind_eq_bind] at hv
    cases hfam : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal unspecified envHw M0 with
    | none => simp [hfam] at hv
    | some vf =>
      simp only [hfam, Option.bind_some] at hv
      conv_lhs at hfam => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hfam
      cases ht : tArg.hwVal unspecified envHw M0 with
      | none => simp [ht] at hfam
      | some vt =>
        cases hk : kArg.hwVal unspecified envHw M0 with
        | none => simp [ht, hk] at hfam
        | some vk =>
          cases hi : iArg.indexInts envHw with
          | none => simp [ht, hk, hi] at hfam
          | some isv =>
            simp only [ht, hk, hi, Option.bind_some] at hfam
            cases vt <;> cases vk <;> try (simp at hfam)
            rename_i tv kv
            have hlen : isv.length = d.indices.length := indexInts_length_of_idxTermLen hiLen hi
            rw [hag (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2] at hfam
            exact rule_hw_word_of_quad isHi (hbody tv kv isv hlen) vH (by conv_lhs => unfold SymTerm.hwVal; simp [hfam, hv])
  exact ⟨hSide false, hSide true⟩

/-- General rule: calling a 32-bit packed `familyDef` at lane level (`HwLaneBoundHolds`). -/
theorem rule_hw_lane_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {tArg kArg iArg : SymTerm}
    {B : Dy} {ty : FTy}
    (hB0 : B.nonneg = true)
    (hiLen : idxTermLen iArg = some d.indices.length)
    (hbody : ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      HwLaneBoundHolds B unspecified (envAtIndices env0 d.depth t k d.indices is) M0 ty d.body) :
    HwLaneBoundHolds B unspecified envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  refine ⟨Dy.nonneg_sound hB0, fun vH hv hi => ?_⟩
  conv_lhs at hv => unfold SymTerm.hwVal
  simp only [Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => simp [ht, hk] at hv
    | some vk =>
      cases hiI : iArg.indexInts envHw with
      | none => simp [ht, hk, hiI] at hv
      | some isv =>
        simp only [ht, hk, hiI, Option.bind_some] at hv
        cases vt <;> cases vk <;> try (simp at hv)
        rename_i tv kv
        have hlen : isv.length = d.indices.length := indexInts_length_of_idxTermLen hiLen hiI
        rw [hag (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2] at hv
        exact (hbody tv kv isv hlen).2 vH hv hi

/-- General rule: calling a 32-bit `bf16x2` `familyDef` preserves `HwBf16Word`. -/
theorem rule_hw_word_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {tArg kArg iArg : SymTerm}
    (hiLen : idxTermLen iArg = some d.indices.length)
    (hbody : ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      HwBf16Word unspecified (envAtIndices env0 d.depth t k d.indices is) M0 d.body) :
    HwBf16Word unspecified envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  intro vH hv
  conv_lhs at hv => unfold SymTerm.hwVal
  simp only [Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    cases hk : kArg.hwVal unspecified envHw M0 with
    | none => simp [ht, hk] at hv
    | some vk =>
      cases hi : iArg.indexInts envHw with
      | none => simp [ht, hk, hi] at hv
      | some isv =>
        simp only [ht, hk, hi, Option.bind_some] at hv
        cases vt <;> cases vk <;> try (simp at hv)
        rename_i tv kv
        have hlen : isv.length = d.indices.length := indexInts_length_of_idxTermLen hiLen hi
        rw [hag (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2] at hv
        exact hbody tv kv isv hlen vH hv

end HwWidenAndQuad

end PtxSem.Symbolic.Reconstruct.Numerics


