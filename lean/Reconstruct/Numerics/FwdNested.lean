import Reconstruct.Numerics.FwdReplay
import Reconstruct.Numerics.GemmReplay

/-!
# Nested-Loop (`f.depth > 0`) Online-Softmax & Weighted-Average Replay (`FwdNested`)

Generalizes the `f.depth = 0` fold induction and call-site lemmas of `FwdReplay` to arbitrary
loop nesting depth `f.depth : ℕ` via `iterPack` and `foldKey` (`Reconstruct.Numerics.Core`),
so persistent-scheduler kernels (such as FA-3 `FlashAttnFwdSm90` with an outer tile loop and
an inner K-block loop at `depth = 1`) replay cleanly inside `ProofCore` without touching or
risking any existing `depth = 0` certificates.

Zero `sorry`, zero `Check`, zero `ErrorBound`, zero SMT.
-/

namespace PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound
open PtxSem.Symbolic.Reconstruct.Numerics.Gemm
  (iterPack_noExactCallVars shiftEvalVal_iterPack_of
   isPureIntOver isPureIntIdxList isSubstCall isSubstSafe substBound
   isPureIntOver_noRounding evalVal_eq_map_eval_of_pureIntOver
   eval_substBound_pureInt evalVal_substBound_pureInt hwVal_substBound_pureInt
   indexInts_substBound_pureInt hwVal_substBound_eq replace_eq_substBound_of_isSubstSafe
   intEnvNoCell EnvShiftAgree.setBound)

/-! ## 1. Outer-Loop Iteration Agreement & `iterPack` Evaluation Helpers -/

/-- Agreement of all outer loop iteration variables `iter 0 .. iter (d - 1)` between `env0` and `env`. -/
def EnvOuterAgree {𝕜 : Type} (d : ℕ) (env0 env : Var → Option (Val 𝕜)) : Prop :=
  ∀ i < d, env (.iter i) = env0 (.iter i)

theorem EnvOuterAgree.refl {𝕜 : Type} (d : ℕ) (env0 : Var → Option (Val 𝕜)) :
    EnvOuterAgree d env0 env0 := fun _ _ => rfl

theorem EnvOuterAgree.envAt {𝕜 : Type} {d d' : ℕ} {env0 env : Var → Option (Val 𝕜)}
    (h : EnvOuterAgree d env0 env) (hd : d ≤ d') (t k : ℤ) :
    EnvOuterAgree d env0 (Numerics.envAt env d' t k) := by
  intro i hi
  have h1 : Var.iter i ≠ .tid := by intro heq; cases heq
  have h2 : Var.iter i ≠ .iter d' := by intro heq; cases heq; omega
  simp only [Numerics.envAt, h1, h2, ↓reduceIte]
  exact h i hi

theorem EnvOuterAgree.envAtElem {𝕜 : Type} {d d' : ℕ} {env0 env : Var → Option (Val 𝕜)}
    (h : EnvOuterAgree d env0 env) (hd : d ≤ d') (t k n : ℤ) :
    EnvOuterAgree d env0 (Numerics.envAtElem env d' t k n) := by
  intro i hi
  have h1 : Var.iter i ≠ .tid := by intro heq; cases heq
  have h2 : Var.iter i ≠ .iter d' := by intro heq; cases heq; omega
  have h3 : Var.iter i ≠ .boxElem := by intro heq; cases heq
  simp only [Numerics.envAtElem, Numerics.envAt, h1, h2, h3, ↓reduceIte]
  exact h i hi

theorem EnvOuterAgree.envAtIndices {𝕜 : Type} {d d' : ℕ} {env0 env : Var → Option (Val 𝕜)}
    (h : EnvOuterAgree d env0 env) (hd : d ≤ d') (t k : ℤ) (idxs : List Var) (vals : List ℤ)
    (hno : ∀ v ∈ idxs, ∀ i < d, v ≠ .iter i) :
    EnvOuterAgree d env0 (Numerics.envAtIndices env d' t k idxs vals) := by
  intro i hi
  have hne : Var.iter i ∉ idxs := fun hm => hno (.iter i) hm i hi rfl
  have hnotmem : ∀ (l : List (Var × ℤ)), (∀ p ∈ l, p.1 ≠ Var.iter i) →
      (l.lookup (Var.iter i)) = none := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.lookup]
      have hne' : (Var.iter i == p.1) = false := beq_false_of_ne (Ne.symm (hl p (by simp)))
      rw [hne']; exact ih fun q hq => hl q (by simp [hq])
  have hzip : ∀ p ∈ idxs.zip vals, p.1 ≠ Var.iter i := by
    intro p hp heq
    have hmem : p.1 ∈ idxs := (List.of_mem_zip hp).1
    rw [heq] at hmem; exact hne hmem
  have h1 : Var.iter i ≠ .tid := by intro heq; cases heq
  have h2 : Var.iter i ≠ .iter d' := by intro heq; cases heq; omega
  simp only [Numerics.envAtIndices, Numerics.envAt, hnotmem (idxs.zip vals) hzip, h1, h2, ↓reduceIte]
  exact h i hi

/-- Computable check that `idxs` contains no outer iteration variable `.iter i` (`i < d`). -/
def indicesNoOuterIter (d : ℕ) (idxs : List Var) : Bool :=
  idxs.all fun v => match v with | .iter i => decide (d ≤ i) | _ => true

theorem EnvOuterAgree.envAtIndices_of_check {𝕜 : Type} {d d' : ℕ} {env0 env : Var → Option (Val 𝕜)}
    (h : EnvOuterAgree d env0 env) (hd : d ≤ d') (t k : ℤ) (idxs : List Var) (vals : List ℤ)
    (hchk : indicesNoOuterIter d idxs = true) :
    EnvOuterAgree d env0 (Numerics.envAtIndices env d' t k idxs vals) :=
  h.envAtIndices hd t k idxs vals fun v hv i hi heq => by
    rw [heq] at hv
    have hall := List.all_eq_true.mp hchk (.iter i) hv
    simp only [decide_eq_true_eq] at hall
    omega

theorem EnvOuterAgree.setTidVal {𝕜 : Type} {d : ℕ} {env0 env : Var → Option (Val 𝕜)}
    (h : EnvOuterAgree d env0 env) (v : Option (Val 𝕜)) :
    EnvOuterAgree d env0 (envSetTidVal env v) := by
  intro i hi
  have h1 : Var.iter i ≠ .tid := by intro heq; cases heq
  simp only [envSetTidVal, h1, ↓reduceIte]
  exact h i hi

theorem foldKey_eq_of_outerAgree {d : ℕ} {env0 env : Var → Option (Val ℝ)}
    (h : EnvOuterAgree d env0 env) (k : ℤ) :
    foldKey env d k = foldKey env0 d k :=
  foldKey_congr k h

theorem foldKey_eq_of_shiftAgree {d : ℕ} {envS envHw : Var → Option (Val ℝ)}
    (h : EnvShiftAgree envS envHw) (k : ℤ) :
    foldKey envS d k = foldKey envHw d k :=
  foldKey_congr k fun i _ => h (.iter i) rfl

theorem outer_envS0_of_envHw0 {d : ℕ} {envS0 envHw0 : Var → Option (Val ℝ)}
    (hsh : EnvShiftAgree envS0 envHw0)
    (hout : ∀ i < d, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi)) :
    ∀ i < d, ∃ zi : ℤ, envS0 (.iter i) = some (.int zi) := by
  intro i hi
  obtain ⟨zi, hzi⟩ := hout i hi
  exact ⟨zi, by rw [hsh (.iter i) rfl, hzi]⟩

/-- Hardware evaluation of `.app2 (.carried site g r) (.var .tid) (iterPack (.var (.iter d)) d)`
at `envAt env0 d t k`, given outer iterations `0 .. d - 1` evaluate to integers in `env0`. -/
theorem carried_hwVal_iterPack_eq {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (site g r d : Nat) (t k : ℤ)
    (hout : ∀ i < d, ∃ zi : ℤ, env0 (.iter i) = some (.int zi)) :
    (SymTerm.app2 (.carried site g r) (.var .tid) (iterPack (.var (.iter d)) d)).hwVal
      unspecified (envAt env0 d t k) M0 =
      env0 (.carriedHwAt site g r t (foldKey env0 d k)) := by
  have hne : Var.iter d ≠ Var.tid := by intro h; cases h
  have hneq1 : Var.carriedHwAt site g r t (foldKey env0 d k) ≠ Var.tid := by intro h; cases h
  have hneq2 : Var.carriedHwAt site g r t (foldKey env0 d k) ≠ Var.iter d := by intro h; cases h
  have houtAt : ∀ i < d, ∃ zi : ℤ, (envAt env0 d t k) (.iter i) = some (.int zi) := by
    intro i hi
    have h1 : Var.iter i ≠ .tid := by intro h; cases h
    have h2 : Var.iter i ≠ .iter d := by intro h; cases h; omega
    simpa [envAt, h1, h2] using hout i hi
  have hPackEval : (iterPack (.var (.iter d)) d).evalVal (envAt env0 d t k) M0 =
      some (.int (foldKey env0 d k)) := by
    rw [← foldKey_envAt env0 d t k k]
    exact evalVal_iterPack_of (by simp [SymTerm.evalVal, envAt, hne]) houtAt
  have hPackHw : (iterPack (.var (.iter d)) d).hwVal unspecified (envAt env0 d t k) M0 =
      some (.int (foldKey env0 d k)) := by
    rw [hwVal_eq_evalVal _ _ _ _ (iterPack_noRounding (base := .var (.iter d)) rfl), hPackEval]
  simp only [SymTerm.hwVal, envAt, ↓reduceIte, hPackHw,
    Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond, hneq1, hneq2]
  cases env0 (.carriedHwAt site g r t (foldKey env0 d k)) <;> rfl

theorem readExpShift_iterPack (sites : List Nat) (base : SymTerm) (d : ℕ)
    (hb : readExpShift sites base = base) :
    readExpShift sites (iterPack base d) = iterPack base d := by
  induction d with
  | zero => exact hb
  | succ d ih => simp [iterPack, readExpShift, ih]

/-- Shift-reading evaluation of `.app2 (.carried site g r) (.var .tid) (iterPack (.var (.iter d)) d)`
at `envAt envS0 d t k`. -/
theorem carried_shiftVal_iterPack_eq {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ} (site g r d : Nat) (t k : ℤ)
    (houtS : ∀ i < d, ∃ zi : ℤ, envS0 (.iter i) = some (.int zi)) :
    shiftVal sites unspecified (envAt envS0 d t k) (envAt envHw0 d t k) M0
      (.app2 (.carried site g r) (.var .tid) (iterPack (.var (.iter d)) d)) =
      envS0 (.carriedAt site g r t (foldKey envS0 d k)) := by
  have hne : Var.iter d ≠ Var.tid := by intro h; cases h
  have hneq1 : Var.carriedAt site g r t (foldKey envS0 d k) ≠ Var.tid := by intro h; cases h
  have hneq2 : Var.carriedAt site g r t (foldKey envS0 d k) ≠ Var.iter d := by intro h; cases h
  have houtAtS : ∀ i < d, ∃ zi : ℤ, (envAt envS0 d t k) (.iter i) = some (.int zi) := by
    intro i hi
    have h1 : Var.iter i ≠ .tid := by intro h; cases h
    have h2 : Var.iter i ≠ .iter d := by intro h; cases h; omega
    simpa [envAt, h1, h2] using houtS i hi
  have hPackS : shiftEvalVal sites unspecified (envAt envS0 d t k) (envAt envHw0 d t k) M0
      (iterPack (.var (.iter d)) d) = some (.int (foldKey envS0 d k)) := by
    rw [← foldKey_envAt envS0 d t k k]
    exact shiftEvalVal_iterPack_of (by simp [shiftEvalVal, envAt, hne]) houtAtS
  simp only [shiftVal, readExpShift, readExpShift_iterPack sites (.var (.iter d)) d rfl,
    shiftEvalVal, envAt, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  rw [hPackS]; simp [Fn2.evalVal, envAt, hneq1, hneq2]

/-- Weight-sum evaluation of `.app2 (.carried site g r) (.var .tid) (iterPack (.var (.iter d)) d)`
at `envAt`. -/
theorem weightSumVal_carried_iterPack_eq {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS0 envHw0 : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ} {M0 : Mem ℝ}
    (site g r d : Nat) (t k : ℤ)
    (houtS : ∀ i < d, ∃ zi : ℤ, envS0 (.iter i) = some (.int zi)) :
    weightSumVal sites unspecified (envAt envS0 d t k) (envAt envHw0 d t k) envW0 M0
      (.app2 (.carried site g r) (.var .tid) (iterPack (.var (.iter d)) d)) =
      envW0 (.carriedAt site g r t (foldKey envS0 d k)) := by
  have hne : Var.iter d ≠ Var.tid := by intro h; cases h
  have houtAtS : ∀ i < d, ∃ zi : ℤ, (envAt envS0 d t k) (.iter i) = some (.int zi) := by
    intro i hi
    have h1 : Var.iter i ≠ .tid := by intro h; cases h
    have h2 : Var.iter i ≠ .iter d := by intro h; cases h; omega
    simpa [envAt, h1, h2] using houtS i hi
  have hPackS : shiftEvalVal sites unspecified (envAt envS0 d t k) (envAt envHw0 d t k) M0
      (iterPack (.var (.iter d)) d) = some (.int (foldKey envS0 d k)) := by
    rw [← foldKey_envAt envS0 d t k k]
    exact shiftEvalVal_iterPack_of (by simp [shiftEvalVal, envAt, hne]) houtAtS
  simp only [weightSumVal, shiftVal, readExpShift, readExpShift_iterPack sites (.var (.iter d)) d rfl,
    shiftEvalVal, envAt, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  rw [hPackS]; simp

/-- Helper: `f.update.hwVal` at `envAt env0 f.depth t k` equals
`env0 (.carriedHwAt ... t (foldKey env0 f.depth (k + 1)))` for ANY `f.depth`. -/
theorem foldUpdate_hwVal_eq_pack {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) {f : FoldSummary} (hf : f ∈ S.folds)
    (hth : f.thread = .var .tid) (t : ℤ) (k : ℕ)
    (hlt : ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n) :
    f.update.hwVal unspecified (envAt env0 f.depth t k) M0 =
      env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth (k + 1))) := by
  have h := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hlt).2
  simpa only [Nat.cast_add, Nat.cast_one] using h.symm

/-! ## 2. Empty Weighted Sum (`AvgHolds` for `.const 0`) -/

/-- Zero (`0.0f`, `.const 0`) is the empty weighted sum (`κ = 0, lam = 0, V = 0, τ = 0, Lm = 0`),
matching `clear(tOrO)` before the loop in FA-3 `FlashAttnFwdSm90` (`IntraWGOverlap`). -/
theorem rule_avg_constZero {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ} {M0 : Mem ℝ} :
    AvgHolds sites Dy.zero Dy.zero Dy.zero Dy.zero Dy.zero unspecified envS envHw envW0 M0 (.const 0) := by
  refine ⟨by simp [Dy.toField, Dy.zero], by simp [Dy.toField, Dy.zero],
    by simp [Dy.toField, Dy.zero], by simp [Dy.toField, Dy.zero], by simp [Dy.toField, Dy.zero],
    fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE; subst hvE
  have hdec0 : FP.ofVal (𝕜 := ℝ) .fp32 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
    have h := decodeDy_sound (𝕜 := ℝ) (F := .fp32) (z := 0) (d := ⟨0, -149⟩) (by decide)
    simpa [Dy.toField] using h
  refine ⟨0, 0, 0, 0, .int 0, rfl, hdec0, hdec0, ?_, le_rfl, by simp [Dy.toField, Dy.zero],
    le_rfl, by simp, by simp [Dy.toField, Dy.zero], by simp [Dy.toField, Dy.zero]⟩
  simp [weightSumVal]

/-! ## 3. Nested-Loop `row_max` Fold Induction (`f.depth : ℕ`) -/

/-- Warp-wide `MaxHwOk` + monotonicity fold induction for arbitrary `f.depth : ℕ`. -/
theorem rule_maxFold_all_pack {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    (htripsNoLoc : ∀ c, f.trips = some c → noLocalVars c = true)
    (hout : ∀ i < f.depth, ∃ zi : ℤ, env0 (.iter i) = some (.int zi))
    (hinit : ∀ t : ℤ, MaxHwOk ftz mBound unspecified (envAt env0 f.depth t 0) M0 f.init)
    (hstep : ∀ (t : ℤ) (k : ℕ),
      (∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n) →
      (∀ (t' : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t' (foldKey env0 f.depth k)) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) →
      MaxDomHolds ftz mBound unspecified (envAt env0 f.depth t k) M0
        (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) f.update) :
    (∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth k)) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) ∧
    (∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vP vC : Val ℝ,
        env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth k)) = some vP →
        env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth (k + 1))) = some vC →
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
      ∀ (t : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth k)) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH := by
    intro k
    induction k with
    | zero =>
      intro _ t vH hvH
      simp only [Nat.cast_zero] at hvH
      have h0 := (hruns.2.2.1 f hf hth t).2.1
      rw [h0] at hvH
      exact hinit t vH hvH
    | succ k ih =>
      intro hlt t vH hvH
      have hltPrev : ∀ (t' : ℤ) (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
        fun t' j hj => hlt t' j (Nat.lt_succ_of_lt hj)
      have hltLe : ∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
        fun t' j hj => hlt t' j (Nat.lt_succ_of_le hj)
      have hUpdEq := foldUpdate_hwVal_eq_pack hruns hf hth t k (hltLe t k le_rfl)
      have hvH' : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth ((k : ℤ) + 1))) = some vH := by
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
  have hCarHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)).hwVal
      unspecified (envAt env0 f.depth t k) M0 = some vP := by
    rw [carried_hwVal_iterPack_eq f.site f.reg.1 f.reg.2 f.depth t k hout]; exact hvP
  have hUpdEq := foldUpdate_hwVal_eq_pack hruns hf hth t k (hlt k le_rfl)
  have hvC' : f.update.hwVal unspecified (envAt env0 f.depth t k) M0 = some vC := by
    rw [hUpdEq]; simpa [Nat.cast_add, Nat.cast_one] using hvC
  obtain ⟨xP, xC, hofP, hofC, _, hphiLe⟩ := hDom.2 vP vC hCarHw hvC'
  obtain ⟨xP2, hofP2, hokP⟩ := hPrevAll t vP hvP
  rw [hofP, Option.some.injEq] at hofP2; subst hofP2
  rw [hokP.phiExt_eq] at hphiLe
  exact ⟨xP, xC, hofP, hofC, hphiLe⟩

/-- Warp-wide `MaxHwOk` fold induction (non-self-referential max copies) for arbitrary `f.depth : ℕ`. -/
theorem rule_maxFold_ok_all_pack {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    (htripsNoLoc : ∀ c, f.trips = some c → noLocalVars c = true)
    (hinit : ∀ t : ℤ, MaxHwOk ftz mBound unspecified (envAt env0 f.depth t 0) M0 f.init)
    (hstep : ∀ (t : ℤ) (k : ℕ),
      (∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n) →
      (∀ (t' : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t' (foldKey env0 f.depth k)) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) →
      MaxHwOk ftz mBound unspecified (envAt env0 f.depth t k) M0 f.update) :
    ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth k)) = some vH →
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
      ∀ (t : ℤ) (vH : Val ℝ), env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth k)) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH := by
    intro k
    induction k with
    | zero =>
      intro _ t vH hvH
      simp only [Nat.cast_zero] at hvH
      have h0 := (hruns.2.2.1 f hf hth t).2.1
      rw [h0] at hvH
      exact hinit t vH hvH
    | succ k ih =>
      intro hlt t vH hvH
      have hltPrev : ∀ (t' : ℤ) (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
        fun t' j hj => hlt t' j (Nat.lt_succ_of_lt hj)
      have hltLe : ∀ (t' : ℤ) (j : ℕ), j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t' j) M0) = some (.int n) → (j : ℤ) < n :=
        fun t' j hj => hlt t' j (Nat.lt_succ_of_le hj)
      have hUpdEq := foldUpdate_hwVal_eq_pack hruns hf hth t k (hltLe t k le_rfl)
      have hvH' : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth ((k : ℤ) + 1))) = some vH := by
        simpa [Nat.cast_add, Nat.cast_one] using hvH
      rw [← hUpdEq] at hvH'
      exact hstep t k hltLe (ih hltPrev) vH hvH'
  exact fun t k hlt vH hvH => hOkAll k (fun t' j hj n hn => hlt j hj n (hTripsIndep t t' j n hn)) t vH hvH

/-- Shift-equals-hardware bit-agreement for a shift-site fold at arbitrary `f.depth : ℕ`. -/
theorem rule_maxFold_shiftEq_pack {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh0 : EnvShiftAgree envS0 envHw0)
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    (hinitEq : ∀ t : ℤ,
      shiftVal S.shiftSites unspecified (envAt envS0 f.depth t 0) (envAt envHw0 f.depth t 0) M0 f.init =
      f.init.hwVal unspecified (envAt envHw0 f.depth t 0) M0)
    (hupdEq : ∀ (t : ℤ) (k : ℕ),
      (∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n) →
      shiftVal S.shiftSites unspecified (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) M0 f.update =
      f.update.hwVal unspecified (envAt envHw0 f.depth t k) M0) :
    ∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) =
        envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) := by
  intro t k hlt
  have hS := hshRuns.2.2.2 f hf hth t
  have hH := hruns.2.2.1 f hf hth t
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

/-- Lift a warp-wide previous-step `MaxValOk` hypothesis to `iterPack` carried call in any `envHw`. -/
theorem maxFold_prevAll_carried_ok_pack {f : FoldSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hag : EnvGlobalAgree env0 envHw) (houtA : EnvOuterAgree f.depth env0 envHw)
    {k : ℕ} {tArg : SymTerm}
    (hkEq : envHw (.iter f.depth) = some (.int k))
    (hPrevAll : ∀ (t' : ℤ) (vH : Val ℝ),
      env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t' (foldKey env0 f.depth k)) = some vH →
      ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) :
    MaxHwOk ftz mBound unspecified envHw M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack (.var (.iter f.depth)) f.depth)) := by
  intro vH hv
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    rw [ht, Option.bind_some] at hv
    cases hkP : (iterPack (.var (.iter f.depth)) f.depth).hwVal unspecified envHw M0 with
    | none => simp [hkP] at hv
    | some vk =>
      rw [hkP, Option.bind_some] at hv
      cases vt <;> cases vk <;> try (simp [Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond] at hv; done)
      rename_i tv z
      rw [hwVal_eq_evalVal _ _ _ _ (iterPack_noRounding (base := .var (.iter f.depth)) rfl)] at hkP
      obtain ⟨kb, hkb, hzEq, _⟩ := evalVal_iterPack hkP
      simp only [SymTerm.evalVal, hkEq, Option.some.injEq, Val.int.injEq] at hkb
      subst hkb
      rw [foldKey_eq_of_outerAgree houtA] at hzEq; subst hzEq
      simp only [Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond,
        hag (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey env0 f.depth k)) rfl] at hv
      cases hcv : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey env0 f.depth k)) with
      | none => simp [hcv] at hv
      | some vc =>
        simp only [hcv, Option.some.injEq] at hv; subst hv
        exact hPrevAll tv vc hcv

/-- Lift a proved `maxFold` invariant `hOk` to `MaxHwOk` on an `iterPack` carried call in any `envHw`. -/
theorem maxFold_carried_ok_env_pack {f : FoldSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hag : EnvGlobalAgree env0 envHw) (houtA : EnvOuterAgree f.depth env0 envHw)
    {k : ℕ} {tArg : SymTerm}
    (hkEq : envHw (.iter f.depth) = some (.int k))
    (hlt : ∀ (t : ℤ) (j : ℕ), j < k →
      ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n)
    (hOk : (∀ i < f.depth, ∃ zi : ℤ, env0 (.iter i) = some (.int zi)) →
      ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt env0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, env0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env0 f.depth k)) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH) :
    MaxHwOk ftz mBound unspecified envHw M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack (.var (.iter f.depth)) f.depth)) := by
  intro vH hv
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
  cases ht : tArg.hwVal unspecified envHw M0 with
  | none => simp [ht] at hv
  | some vt =>
    rw [ht, Option.bind_some] at hv
    cases hkP : (iterPack (.var (.iter f.depth)) f.depth).hwVal unspecified envHw M0 with
    | none => simp [hkP] at hv
    | some vk =>
      rw [hkP, Option.bind_some] at hv
      cases vt <;> cases vk <;> try (simp [Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond] at hv; done)
      rename_i tv z
      rw [hwVal_eq_evalVal _ _ _ _ (iterPack_noRounding (base := .var (.iter f.depth)) rfl)] at hkP
      obtain ⟨kb, hkb, hzEq, houtEnv⟩ := evalVal_iterPack hkP
      have hout0 : ∀ i < f.depth, ∃ zi : ℤ, env0 (.iter i) = some (.int zi) := fun i hi => by
        rw [← houtA i hi]; exact houtEnv i hi
      simp only [SymTerm.evalVal, hkEq, Option.some.injEq, Val.int.injEq] at hkb
      subst hkb
      rw [foldKey_eq_of_outerAgree houtA] at hzEq; subst hzEq
      simp only [Fn2.hwEvalWithInf, Fn2.hwEval, Fn2.hwBeyond,
        hag (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey env0 f.depth k)) rfl] at hv
      cases hcv : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey env0 f.depth k)) with
      | none => simp [hcv] at hv
      | some vc =>
        simp only [hcv, Option.some.injEq] at hv; subst hv
        exact hOk hout0 tv k (hlt tv) vc hcv

/-- Nested-loop (`f.depth : ℕ`) call wrapper for `row_max` fold at `iterPack kInner f.depth`. -/
theorem rule_shift_maxFoldCall_pack {S : KernelNumericsSummary} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {f : FoldSummary} {tArg kInner : SymTerm}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (houtA : EnvOuterAgree f.depth envHw0 envHw)
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kInner.noRounding = true) (hkNe : noExactCallVars kInner = true)
    (hkNonneg : ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hFoldOk : (∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi)) →
      ∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH : Val ℝ, envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH →
        ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH)
    (hFoldEq : ∀ (t : ℤ) (k : ℕ),
      (∀ (j : ℕ), j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) =
        envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k))) :
    ShiftInfHolds S.shiftSites
      ⟨some ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩, true, false⟩
      unspecified envS envHw M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
  refine ⟨fun e he => by injection he with heq; subst heq; simp, fun vE hvE => ?_⟩
  have hkPackNoR := iterPack_noRounding (d := f.depth) hkNoR
  have hkPackNe := iterPack_noExactCallVars (d := f.depth) hkNe
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkPackNoR hkPackNe] at hvk
  cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
  rename_i tv z
  obtain ⟨kv, hkv, hzEq, houtEnv⟩ := evalVal_iterPack hvk
  have hout0 : ∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi) := fun i hi => by
    rw [← houtA i hi]; exact houtEnv i hi
  rw [foldKey_eq_of_outerAgree houtA] at hzEq; subst hzEq
  simp only [Fn2.evalVal] at hf
  rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kv)) rfl] at hf
  obtain ⟨hkv0, hltTrips⟩ := hkNonneg kv hkv
  set kNat : ℕ := kv.toNat
  have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
  have hltNat : ∀ (j : ℕ), j < kNat → ∀ n,
      (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n :=
    fun j hj => hltTrips tv hvt j (by omega)
  rw [← hkEq, hFoldEq tv kNat hltNat] at hf
  obtain ⟨xH, hof, hok⟩ := hFoldOk hout0 tv kNat hltNat vE hf
  have hHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)).hwVal
      unspecified envHw M0 = some vE := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt,
      hwVal_eq_evalVal _ _ _ _ hkPackNoR, hvk, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kNat)) rfl]
    exact hf
  refine ⟨vE, hHw, ?_⟩
  rcases hok with rfl | ⟨r, rfl, hle, _⟩
  · exact Or.inl ⟨rfl, hof, hof⟩
  · obtain ⟨hL, hR⟩ := abs_le.mp hle
    exact Or.inr (Or.inr ⟨⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩, rfl, r, r,
      hof, hof, by simpa [Dy.toField_neg, Dy.toField_ofInt] using hL,
      by simpa [Dy.toField_ofInt] using hR, by simp⟩)

/-! ## 4. Nested-Loop `row_sum` & `avgMma` Fold Induction & Call Wrappers (`f.depth : ℕ`) -/

/-- Nested-loop (`f.depth : ℕ`) `row_sum` potential-method fold induction. -/
theorem rule_shift_rowSumFold_pack {S : KernelNumericsSummary} {ftz : Bool} {mBound N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh0 : EnvShiftAgree envS0 envHw0)
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    {mHw : ℤ → ℕ → Option (Val ℝ)}
    {ηStep ηM G ρ0 α0 B0 αStep BStep : Dy}
    (hPot : checkPotGain mBound N_max ηStep ηM G = true)
    (hρ0 : (0 : ℝ) ≤ ρ0.toField) (hα0 : (0 : ℝ) ≤ α0.toField) (hB0 : (0 : ℝ) ≤ B0.toField)
    (hαS : (0 : ℝ) ≤ αStep.toField) (hBS : (0 : ℝ) ≤ BStep.toField)
    (hmOk : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH, mHw t k = some vH → ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH)
    (hmMono : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vP vC, mHw t k = some vP → mHw t (k + 1) = some vC →
        ∃ xP xC : ExtReal ℝ, FP.ofVal .fp32 vP = some xP ∧ FP.ofVal .fp32 vC = some xC ∧ xP ≤ xC)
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
          envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
          ∃ ex hw : ℝ, ∃ vH : Val ℝ,
            envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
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
              (α * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + αStep.toField)) :
    ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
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
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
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
      rw [hS0] at hvE
      obtain ⟨ex, hw, vH, hHw0, hofE, hofH, hex0, hexB0, hErr⟩ := hInit t vE hvE
      refine ⟨ex, hw, vH, by rw [hH0]; exact hHw0, hofE, hofH, hex0, by simpa using hexB0, ?_⟩
      have h1 : ρ0.toField ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) * (1 + ρ0.toField) - 1 := by
        have := mul_le_mul_of_nonneg_right hPhi1 (by linarith : (0 : ℝ) ≤ 1 + ρ0.toField); linarith
      have h2 : α0.toField ≤ potValOpt mBound ηStep.toField ηM.toField 0 (mHw t 0) * α0.toField := by
        have := mul_le_mul_of_nonneg_right hPhi1 hα0; linarith
      have h3 := mul_le_mul_of_nonneg_right h1 hex0
      simp only [zero_mul, add_zero]; linarith
    | succ k ih =>
      intro hk hlt vE' hvE'
      have hkLt : k < N_max := Nat.lt_of_succ_le hk
      have hltPrev : ∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_succ_of_lt hj)
      have hltLe : ∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_succ_of_le hj)
      have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n :=
        hlt k (Nat.lt_succ_self k)
      set Φk := potValOpt mBound ηStep.toField ηM.toField k (mHw t k)
      set Φk1 := potValOpt mBound ηStep.toField ηM.toField (k + 1) (mHw t (k + 1))
      have hΦk1 : 1 ≤ Φk := potValOpt_ge_one hS0' hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      have hΦkG : Φk ≤ G.toField := potValOpt_le_G hPot (Nat.le_of_lt hkLt) (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      have hΦk1_ge1 : 1 ≤ Φk1 := potValOpt_ge_one hS0' hM0' (k + 1) (hmOk t (k + 1) hk hlt)
      set ρ := Φk * (1 + ρ0.toField) - 1
      set α := Φk * (α0.toField + (k : ℝ) * αStep.toField)
      set B := B0.toField + (k : ℝ) * BStep.toField
      have hρ_nn : ρ0.toField ≤ ρ := by dsimp only [ρ]; have := mul_le_mul_of_nonneg_right hΦk1 (by linarith : (0 : ℝ) ≤ 1 + ρ0.toField); linarith
      have hρ_le : ρ ≤ G.toField * (1 + ρ0.toField) - 1 := by
        dsimp only [ρ]; have := mul_le_mul_of_nonneg_right hΦkG (by linarith : (0 : ℝ) ≤ 1 + ρ0.toField); linarith
      have hkLeN_R : (k : ℝ) ≤ (N_max : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hkLt)
      have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
      have hα_le : α ≤ G.toField * (α0.toField + (N_max : ℝ) * αStep.toField) := by
        dsimp only [α]
        have h1 : α0.toField + (k : ℝ) * αStep.toField ≤ α0.toField + (N_max : ℝ) * αStep.toField := by
          have := mul_le_mul_of_nonneg_right hkLeN_R hαS; linarith
        exact mul_le_mul hΦkG h1 (by positivity) (by linarith)
      have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
      have hB_le : B ≤ B0.toField + (N_max : ℝ) * BStep.toField := by
        dsimp only [B]; have := mul_le_mul_of_nonneg_right hkLeN_R hBS; linarith
      have hShUpd := (hshRuns.2.2.2 f hf hth t).2 k (Nat.cast_nonneg k) hltK
      have hHwUpd := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hltK).2
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hShUpd] at hvE'
      obtain ⟨hNoneBot, ex', hw', vH', hHw', hofE', hofH', hex'0, hex'B, hErr'⟩ :=
        hStep t k hkLt hltLe ρ α B hρ_nn hρ_le hα_nn hα_le hB_nn hB_le
          (ih (Nat.le_of_lt hkLt) hltPrev) vE' hvE'
      have hPotStep : Φk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤ Φk1 :=
        potValOpt_step hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev) (hmOk t (k + 1) hk hlt)
          (fun vP vC xP xC hvP hvC hofP hofC => by
            obtain ⟨xP', xC', hofP', hofC', hle⟩ := hmMono t k hkLt hltLe vP vC hvP hvC
            rw [hofP, Option.some.injEq] at hofP'; rw [hofC, Option.some.injEq] at hofC'
            subst hofP'; subst hofC'; exact hle) hNoneBot
      have h1pρ : 1 + ρ = Φk * (1 + ρ0.toField) := by dsimp only [ρ]; ring
      have hMulRel : (1 + ρ) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤
          Φk1 * (1 + ρ0.toField) := by
        rw [h1pρ]; calc Φk * (1 + ρ0.toField) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))
            = (Φk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * (1 + ρ0.toField) := by ring
          _ ≤ Φk1 * (1 + ρ0.toField) := mul_le_mul_of_nonneg_right hPotStep (by linarith)
      have hMulAbs : α * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + αStep.toField ≤
          Φk1 * (α0.toField + ((k + 1 : ℕ) : ℝ) * αStep.toField) := by
        dsimp only [α]
        have h1 : Φk * (α0.toField + (k : ℝ) * αStep.toField) *
            (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤
            Φk1 * (α0.toField + (k : ℝ) * αStep.toField) := by
          calc _ = (Φk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) *
                (α0.toField + (k : ℝ) * αStep.toField) := by ring
            _ ≤ Φk1 * (α0.toField + (k : ℝ) * αStep.toField) := mul_le_mul_of_nonneg_right hPotStep (by positivity)
        have h2 : αStep.toField ≤ Φk1 * αStep.toField := by
          have := mul_le_mul_of_nonneg_right hΦk1_ge1 hαS; linarith
        push_cast; linarith
      refine ⟨ex', hw', vH', by
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hHwUpd]; exact hHw',
        hofE', hofH', hex'0, by dsimp only [B] at hex'B; push_cast; linarith, ?_⟩
      have hm := mul_le_mul_of_nonneg_right (by linarith :
        ((1 + ρ) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) - 1) ≤
          Φk1 * (1 + ρ0.toField) - 1) hex'0
      linarith
  intro t k hk hlt vE hvE
  obtain ⟨ex, hw, vH, hHw, hofE, hofH, hex0, hexB, hErr⟩ := hInd t k hk hlt vE hvE
  have hΦG : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) ≤ G.toField :=
    potValOpt_le_G hPot hk (hmOk t k hk hlt)
  have hkLeN_R : (k : ℝ) ≤ (N_max : ℝ) := Nat.cast_le.mpr hk
  have hB' : ex ≤ B0.toField + (N_max : ℝ) * BStep.toField := by
    have := mul_le_mul_of_nonneg_right hkLeN_R hBS; linarith
  have hRel' : (potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (1 + ρ0.toField) - 1) * ex ≤
      (G.toField * (1 + ρ0.toField) - 1) * ex := by
    have := mul_le_mul_of_nonneg_right hΦG (by linarith : (0 : ℝ) ≤ 1 + ρ0.toField)
    exact mul_le_mul_of_nonneg_right (by linarith) hex0
  have hAbs' : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (α0.toField + (k : ℝ) * αStep.toField) ≤
      G.toField * (α0.toField + (N_max : ℝ) * αStep.toField) := by
    have h1 : α0.toField + (k : ℝ) * αStep.toField ≤ α0.toField + (N_max : ℝ) * αStep.toField := by
      have := mul_le_mul_of_nonneg_right hkLeN_R hαS; linarith
    exact mul_le_mul hΦG h1 (by positivity) (by linarith)
  exact ⟨ex, hw, vH, hHw, hofE, hofH, hex0, hB', by linarith⟩

/-- Nested-loop (`f.depth : ℕ`) call wrapper for `row_sum` fold at `iterPack kInner f.depth`. -/
theorem rule_shift_rowSumFoldCall_dy_pack {S : KernelNumericsSummary} {N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {f : FoldSummary} {tArg kInner : SymTerm} {G ρ0 α0 B0 αStep BStep : Dy} {out : DyEst}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (houtA : EnvOuterAgree f.depth envHw0 envHw)
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kInner.noRounding = true) (hkNe : noExactCallVars kInner = true)
    (hkLe : ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hchk : checkRowSumFoldOut N_max G ρ0 α0 B0 αStep BStep out = true)
    (hFold : (∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi)) →
      ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
        ∃ ex hw : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (hw : ExtReal ℝ) ∧
          0 ≤ ex ∧ ex ≤ B0.toField + (N_max : ℝ) * BStep.toField ∧
          |hw - ex| ≤
            (G.toField * (1 + ρ0.toField) - 1) * ex +
            G.toField * (α0.toField + (N_max : ℝ) * αStep.toField)) :
    ShiftDyHolds S.shiftSites out unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
  simp only [checkRowSumFoldOut, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hVal, hLo0⟩, hρC⟩, hαC⟩, hBC⟩ := hchk
  have hρLe : G.toField * (1 + ρ0.toField) - 1 ≤ (out.rel.toField : ℝ) := by
    simpa only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hρC
  have hαLe : G.toField * (α0.toField + (N_max : ℝ) * αStep.toField) ≤ (out.abs.toField : ℝ) := by
    simpa only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hαC
  have hBLe : B0.toField + (N_max : ℝ) * BStep.toField ≤ (out.hi.toField : ℝ) := by
    simpa only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hBC
  simp only [DyEst.valid, Bool.and_eq_true] at hVal
  have hRel0 : (0 : ℝ) ≤ out.rel.toField := Dy.nonneg_sound hVal.1.1
  have hAbs0 : (0 : ℝ) ≤ out.abs.toField := Dy.nonneg_sound hVal.1.2
  have hLo0' : (out.lo.toField : ℝ) ≤ 0 := by simpa using Dy.le_sound (𝕜 := ℝ) hLo0
  refine ⟨hRel0, hAbs0, fun vE hvE => ?_⟩
  have hkPackNoR := iterPack_noRounding (d := f.depth) hkNoR
  have hkPackNe := iterPack_noExactCallVars (d := f.depth) hkNe
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkPackNoR hkPackNe] at hvk
  cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
  rename_i tv z
  obtain ⟨kv, hkv, hzEq, houtEnv⟩ := evalVal_iterPack hvk
  have hout0 : ∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi) := fun i hi => by
    rw [← houtA i hi]; exact houtEnv i hi
  rw [foldKey_eq_of_outerAgree houtA] at hzEq; subst hzEq
  simp only [Fn2.evalVal] at hf
  rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kv)) rfl] at hf
  obtain ⟨hkv0, hkvN, hltTrips⟩ := hkLe kv hkv
  set kNat : ℕ := kv.toNat
  have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
  have hkLeN : kNat ≤ N_max := by omega
  rw [← hkEq] at hf
  obtain ⟨ex, hw, vH, hHw0, hofE, hofH, hex0, hexB, hErr⟩ :=
    hFold hout0 tv kNat hkLeN (fun j hj => hltTrips tv hvt j (by omega)) vE hf
  have hHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)).hwVal
      unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt,
      hwVal_eq_evalVal _ _ _ _ hkPackNoR, hvk, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kNat)) rfl]
    exact hHw0
  refine ⟨ex, hw, vH, hHw, hofE, hofH, hLo0'.trans hex0, hexB.trans hBLe, ?_⟩
  rw [abs_of_nonneg hex0]
  have hm := mul_le_mul_of_nonneg_right hρLe hex0
  linarith

/-- Nested-loop (`f.depth : ℕ`) `avgMma` potential-method fold induction. -/
theorem rule_shift_avgMmaFold_pack {S : KernelNumericsSummary} {ftz : Bool} {mBound N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ}
    {M0 : Mem ℝ}
    (hsh0 : EnvShiftAgree envS0 envHw0)
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hwRuns : S.DefsRunWeight unspecified envS0 envHw0 envW0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    {mHw : ℤ → ℕ → Option (Val ℝ)}
    {ηStep ηM G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep : Dy}
    (hPot : checkPotGain mBound N_max ηStep ηM G = true)
    (hκ0 : (0 : ℝ) ≤ κ0.toField) (hlam0 : (0 : ℝ) ≤ lam0.toField) (hV0 : (0 : ℝ) ≤ V.toField)
    (hτ0 : (0 : ℝ) ≤ τ0.toField) (hLm0 : (0 : ℝ) ≤ Lm0.toField)
    (hlamS : (0 : ℝ) ≤ lamStep.toField) (hτS : (0 : ℝ) ≤ τStep.toField) (hLmS : (0 : ℝ) ≤ LmStep.toField)
    (hmOk : ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vH, mHw t k = some vH → ∃ xH : ExtReal ℝ, FP.ofVal .fp32 vH = some xH ∧ MaxValOk ftz mBound xH)
    (hmMono : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vP vC, mHw t k = some vP → mHw t (k + 1) = some vC →
        ∃ xP xC : ExtReal ℝ, FP.ofVal .fp32 vP = some xP ∧ FP.ofVal .fp32 vC = some xC ∧ xP ≤ xC)
    (hInit : ∀ (t : ℤ), AvgHolds S.shiftSites κ0 lam0 V τ0 Lm0 unspecified
      (envAt envS0 f.depth t 0) (envAt envHw0 f.depth t 0) envW0 M0 f.init)
    (hStep : ∀ (t : ℤ) (k : ℕ), k < N_max →
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ (κ lam τ Lm : ℝ),
        κ0.toField ≤ κ → κ ≤ G.toField * (1 + κ0.toField) - 1 →
        0 ≤ lam → lam ≤ G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) →
        0 ≤ τ → τ ≤ G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) →
        0 ≤ Lm → Lm ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField →
        (∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
          ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
            envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
            FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
            envW0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some W ∧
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
              (τ * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + τStep.toField)) :
    ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some W ∧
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
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some W ∧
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
      intro hk hlt vE' hvE'
      have hkLt : k < N_max := Nat.lt_of_succ_le hk
      have hltPrev : ∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_succ_of_lt hj)
      have hltLe : ∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
        fun j hj => hlt j (Nat.lt_succ_of_le hj)
      have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k) M0) = some (.int n) → (k : ℤ) < n :=
        hlt k (Nat.lt_succ_self k)
      set Φk := potValOpt mBound ηStep.toField ηM.toField k (mHw t k)
      set Φk1 := potValOpt mBound ηStep.toField ηM.toField (k + 1) (mHw t (k + 1))
      have hΦk1 : 1 ≤ Φk := potValOpt_ge_one hS0' hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      have hΦkG : Φk ≤ G.toField := potValOpt_le_G hPot (Nat.le_of_lt hkLt) (hmOk t k (Nat.le_of_lt hkLt) hltPrev)
      have hΦk1_ge1 : 1 ≤ Φk1 := potValOpt_ge_one hS0' hM0' (k + 1) (hmOk t (k + 1) hk hlt)
      set κ := Φk * (1 + κ0.toField) - 1
      set lam := Φk * (lam0.toField + (k : ℝ) * lamStep.toField)
      set τ := Φk * (τ0.toField + (k : ℝ) * τStep.toField)
      set Lm := Lm0.toField + (k : ℝ) * LmStep.toField
      have hkLeN_R : (k : ℝ) ≤ (N_max : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hkLt)
      have hκ_nn : κ0.toField ≤ κ := by dsimp only [κ]; have := mul_le_mul_of_nonneg_right hΦk1 (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith
      have hκ_le : κ ≤ G.toField * (1 + κ0.toField) - 1 := by
        dsimp only [κ]; have := mul_le_mul_of_nonneg_right hΦkG (by linarith : (0 : ℝ) ≤ 1 + κ0.toField); linarith
      have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
      have hlam_le : lam ≤ G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) := by
        dsimp only [lam]
        have h1 : lam0.toField + (k : ℝ) * lamStep.toField ≤ lam0.toField + (N_max : ℝ) * lamStep.toField := by
          have := mul_le_mul_of_nonneg_right hkLeN_R hlamS; linarith
        exact mul_le_mul hΦkG h1 (by positivity) (by linarith)
      have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
      have hτ_le : τ ≤ G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) := by
        dsimp only [τ]
        have h1 : τ0.toField + (k : ℝ) * τStep.toField ≤ τ0.toField + (N_max : ℝ) * τStep.toField := by
          have := mul_le_mul_of_nonneg_right hkLeN_R hτS; linarith
        exact mul_le_mul hΦkG h1 (by positivity) (by linarith)
      have hLm_nn : 0 ≤ Lm := by dsimp only [Lm]; positivity
      have hLm_le : Lm ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField := by
        dsimp only [Lm]; have := mul_le_mul_of_nonneg_right hkLeN_R hLmS; linarith
      have hShUpd := (hshRuns.2.2.2 f hf hth t).2 k (Nat.cast_nonneg k) hltK
      have hHwUpd := ((hruns.2.2.1 f hf hth t).2.2 k (Nat.cast_nonneg k) hltK).2
      have hWUpd := (hwRuns.2.2 f hf hth t).2 k (Nat.cast_nonneg k) hltK
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hShUpd] at hvE'
      obtain ⟨hNoneBot, oE', oH', W', S_m', vH', hHw', hofE', hofH', hW', hWnn', hWLm', hSnn', hoES', hSVW', hErr'⟩ :=
        hStep t k hkLt hltLe κ lam τ Lm hκ_nn hκ_le hlam_nn hlam_le hτ_nn hτ_le hLm_nn hLm_le
          (ih (Nat.le_of_lt hkLt) hltPrev) vE' hvE'
      have hPotStep : Φk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤ Φk1 :=
        potValOpt_step hM0' k (hmOk t k (Nat.le_of_lt hkLt) hltPrev) (hmOk t (k + 1) hk hlt)
          (fun vP vC xP xC hvP hvC hofP hofC => by
            obtain ⟨xP', xC', hofP', hofC', hle⟩ := hmMono t k hkLt hltLe vP vC hvP hvC
            rw [hofP, Option.some.injEq] at hofP'; rw [hofC, Option.some.injEq] at hofC'
            subst hofP'; subst hofC'; exact hle) hNoneBot
      have h1pκ : 1 + κ = Φk * (1 + κ0.toField) := by dsimp only [κ]; ring
      have hMulκ : (1 + κ) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤
          Φk1 * (1 + κ0.toField) := by
        rw [h1pκ]; calc _ = (Φk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) * (1 + κ0.toField) := by ring
          _ ≤ Φk1 * (1 + κ0.toField) := mul_le_mul_of_nonneg_right hPotStep (by linarith)
      have hMulLam : lam * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + lamStep.toField ≤
          Φk1 * (lam0.toField + ((k + 1 : ℕ) : ℝ) * lamStep.toField) := by
        dsimp only [lam]
        have h1 : Φk * (lam0.toField + (k : ℝ) * lamStep.toField) *
            (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤
            Φk1 * (lam0.toField + (k : ℝ) * lamStep.toField) := by
          calc _ = (Φk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) *
                (lam0.toField + (k : ℝ) * lamStep.toField) := by ring
            _ ≤ Φk1 * (lam0.toField + (k : ℝ) * lamStep.toField) := mul_le_mul_of_nonneg_right hPotStep (by positivity)
        have h2 : lamStep.toField ≤ Φk1 * lamStep.toField := by
          have := mul_le_mul_of_nonneg_right hΦk1_ge1 hlamS; linarith
        push_cast; linarith
      have hMulτ : τ * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) + τStep.toField ≤
          Φk1 * (τ0.toField + ((k + 1 : ℕ) : ℝ) * τStep.toField) := by
        dsimp only [τ]
        have h1 : Φk * (τ0.toField + (k : ℝ) * τStep.toField) *
            (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) ≤
            Φk1 * (τ0.toField + (k : ℝ) * τStep.toField) := by
          calc _ = (Φk * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1)))) *
                (τ0.toField + (k : ℝ) * τStep.toField) := by ring
            _ ≤ Φk1 * (τ0.toField + (k : ℝ) * τStep.toField) := mul_le_mul_of_nonneg_right hPotStep (by positivity)
        have h2 : τStep.toField ≤ Φk1 * τStep.toField := by
          have := mul_le_mul_of_nonneg_right hΦk1_ge1 hτS; linarith
        push_cast; linarith
      refine ⟨oE', oH', W', S_m', vH',
        by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hHwUpd]; exact hHw',
        hofE', hofH',
        by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hWUpd]; exact hW',
        hWnn', by dsimp only [Lm] at hWLm'; push_cast; linarith, hSnn', hoES', hSVW', ?_⟩
      have hm1 := mul_le_mul_of_nonneg_right (by linarith :
        ((1 + κ) * (1 + ηStep.toField + ηM.toField * deltaMaxOpt (mHw t k) (mHw t (k + 1))) - 1) ≤
          Φk1 * (1 + κ0.toField) - 1) hSnn'
      have hm2 := mul_le_mul_of_nonneg_right hMulLam hWnn'
      linarith
  intro t k hk hlt vE hvE
  obtain ⟨oE, oH, W, S_m, vH, hHw, hofE, hofH, hW, hWnn, hWLm, hSnn, hoES, hSVW, hErr⟩ :=
    hInd t k hk hlt vE hvE
  have hΦG : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) ≤ G.toField :=
    potValOpt_le_G hPot hk (hmOk t k hk hlt)
  have hkLeN_R : (k : ℝ) ≤ (N_max : ℝ) := Nat.cast_le.mpr hk
  have hWLm' : W ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField := by
    have := mul_le_mul_of_nonneg_right hkLeN_R hLmS; linarith
  have hm1 : (potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (1 + κ0.toField) - 1) * S_m ≤
      (G.toField * (1 + κ0.toField) - 1) * S_m := by
    have := mul_le_mul_of_nonneg_right hΦG (by linarith : (0 : ℝ) ≤ 1 + κ0.toField)
    exact mul_le_mul_of_nonneg_right (by linarith) hSnn
  have hm2 : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (lam0.toField + (k : ℝ) * lamStep.toField) * W ≤
      G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) * W := by
    have h1 : lam0.toField + (k : ℝ) * lamStep.toField ≤ lam0.toField + (N_max : ℝ) * lamStep.toField := by
      have := mul_le_mul_of_nonneg_right hkLeN_R hlamS; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul hΦG h1 (by positivity) (by linarith)) hWnn
  have hm3 : potValOpt mBound ηStep.toField ηM.toField k (mHw t k) * (τ0.toField + (k : ℝ) * τStep.toField) ≤
      G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) := by
    have h1 : τ0.toField + (k : ℝ) * τStep.toField ≤ τ0.toField + (N_max : ℝ) * τStep.toField := by
      have := mul_le_mul_of_nonneg_right hkLeN_R hτS; linarith
    exact mul_le_mul hΦG h1 (by positivity) (by linarith)
  exact ⟨oE, oH, W, S_m, vH, hHw, hofE, hofH, hW, hWnn, hWLm', hSnn, hoES, hSVW, by linarith⟩

/-- Nested-loop (`f.depth : ℕ`) call wrapper for `avgMma` fold at `iterPack kInner f.depth`. -/
theorem rule_shift_avgMmaFoldCall_dy_pack {S : KernelNumericsSummary} {N_max : ℕ}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {envW0 : Var → Option ℝ}
    {M0 : Mem ℝ}
    {f : FoldSummary} {tArg kInner : SymTerm}
    {G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep κOut lamOut τOut LmOut : Dy}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (houtA : EnvOuterAgree f.depth envHw0 envHw)
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kInner.noRounding = true) (hkNe : noExactCallVars kInner = true)
    (hkLe : ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hchk : checkAvgMmaFoldOut N_max G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep κOut lamOut τOut LmOut = true)
    (hFold : (∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi)) →
      ∀ (t : ℤ) (k : ℕ), k ≤ N_max →
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
        ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
          envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
          FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
          envW0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some W ∧
          0 ≤ W ∧ W ≤ Lm0.toField + (N_max : ℝ) * LmStep.toField ∧
          0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
          |oH - oE| ≤
            (G.toField * (1 + κ0.toField) - 1) * S_m +
            G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) * W +
            G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField)) :
    AvgHolds S.shiftSites κOut lamOut V τOut LmOut unspecified envS envHw envW0 M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
  simp only [checkAvgMmaFoldOut, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hκN, hlamN⟩, hVN⟩, hτN⟩, hLmN⟩, hκC⟩, hlamC⟩, hτC⟩, hLmC⟩ := hchk
  have hκLe : G.toField * (1 + κ0.toField) - 1 ≤ (κOut.toField : ℝ) := by
    simpa only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one] using Dy.le_sound (𝕜 := ℝ) hκC
  have hlamLe : G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) ≤ (lamOut.toField : ℝ) := by
    simpa only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hlamC
  have hτLe : G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) ≤ (τOut.toField : ℝ) := by
    simpa only [Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hτC
  have hLmLe : Lm0.toField + (N_max : ℝ) * LmStep.toField ≤ (LmOut.toField : ℝ) := by
    simpa only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] using Dy.le_sound (𝕜 := ℝ) hLmC
  refine ⟨Dy.nonneg_sound hκN, Dy.nonneg_sound hlamN, Dy.nonneg_sound hVN,
    Dy.nonneg_sound hτN, Dy.nonneg_sound hLmN, fun vE hvE => ?_⟩
  have hkPackNoR := iterPack_noRounding (d := f.depth) hkNoR
  have hkPackNe := iterPack_noExactCallVars (d := f.depth) hkNe
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkPackNoR hkPackNe] at hvk
  cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
  rename_i tv z
  obtain ⟨kv, hkv, hzEq, houtEnv⟩ := evalVal_iterPack hvk
  have hout0 : ∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi) := fun i hi => by
    rw [← houtA i hi]; exact houtEnv i hi
  rw [foldKey_eq_of_outerAgree houtA] at hzEq; subst hzEq
  simp only [Fn2.evalVal] at hf
  rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kv)) rfl] at hf
  obtain ⟨hkv0, hkvN, hltTrips⟩ := hkLe kv hkv
  set kNat : ℕ := kv.toNat
  have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
  have hkLeN : kNat ≤ N_max := by omega
  rw [← hkEq] at hf
  obtain ⟨oE, oH, W, S_m, vH, hHw0, hofE, hofH, hW0, hW0nn, hWLm, hS0, hoES, hSVW, hErr⟩ :=
    hFold hout0 tv kNat hkLeN (fun j hj => hltTrips tv hvt j (by omega)) vE hf
  have hHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)).hwVal
      unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt,
      hwVal_eq_evalVal _ _ _ _ hkPackNoR, hvk, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kNat)) rfl]
    exact hHw0
  have hW : weightSumVal S.shiftSites unspecified envS envHw envW0 M0
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) = some W := by
    have htS : shiftVal S.shiftSites unspecified envS envHw M0 tArg = some (.int tv) := by
      rw [shiftVal_of_noRounding hsh htNoR htNe]; exact hvt
    have hkS : shiftVal S.shiftSites unspecified envS envHw M0 (iterPack kInner f.depth) =
        some (.int (foldKey envHw0 f.depth kv)) := by
      rw [shiftVal_of_noRounding hsh hkPackNoR hkPackNe]; exact hvk
    simp only [weightSumVal, htS, hkS, Option.bind_eq_bind, Option.bind_some, ← hkEq, hW0]
  refine ⟨oE, oH, W, S_m, vH, hHw, hofE, hofH, hW, hW0nn, hWLm.trans hLmLe, hS0, hoES, hSVW, ?_⟩
  have hm1 := mul_le_mul_of_nonneg_right hκLe hS0
  have hm2 := mul_le_mul_of_nonneg_right hlamLe hW0nn
  linarith

/-! ## 5. Commuted Score-Scale Multiplication (`mul(c, S) - mScaled`) -/

private theorem fp_mul_comm (a b : ExtReal ℝ) : FP.mul a b = FP.mul b a := by
  rcases a with _ | _ | x <;> rcases b with _ | _ | y <;> simp [FP.mul, mul_comm] <;> rfl

theorem fbin_mul_f32_evalVal_comm {env : Var → Option (Val ℝ)} {M0 : Mem ℝ} {ftz : Bool}
    (v1 v2 : Val ℝ) :
    Fn2.evalVal env M0 (.fbin .mul { ftz := ftz } .f32) v1 v2 =
    Fn2.evalVal env M0 (.fbin .mul { ftz := ftz } .f32) v2 v1 := by
  rw [evalVal_fbin_exact env M0 .mul { ftz := ftz } rfl .f32 v1 v2,
      evalVal_fbin_exact env M0 .mul { ftz := ftz } rfl .f32 v2 v1,
      exactLanes_scalar _ _ rfl, exactLanes_scalar _ _ rfl]
  cases FP.elem (𝕜 := ℝ) .f32 false v1 <;> cases FP.elem (𝕜 := ℝ) .f32 false v2 <;>
    simp [FP.bin, fp_mul_comm]

theorem fbin_mul_f32_hwEvalWithInf_comm {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ftz : Bool} (v1 v2 : Val ℝ) :
    Fn2.hwEvalWithInf unspecified env M0 (.fbin .mul { ftz := ftz } .f32) v1 v2 =
    Fn2.hwEvalWithInf unspecified env M0 (.fbin .mul { ftz := ftz } .f32) v2 v1 := by
  have hhw : Fn2.hwEval unspecified env M0 (.fbin .mul { ftz := ftz } .f32) v1 v2 =
      Fn2.hwEval unspecified env M0 (.fbin .mul { ftz := ftz } .f32) v2 v1 := by
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl]
    cases FP.elem (𝕜 := ℝ) .f32 false v1 <;> cases FP.elem (𝕜 := ℝ) .f32 false v2 <;>
      simp [FP.bin, fp_mul_comm]
  have hbey : Fn2.hwBeyond unspecified (.fbin .mul { ftz := ftz } .f32) v1 v2 =
      Fn2.hwBeyond unspecified (.fbin .mul { ftz := ftz } .f32) v2 v1 := by
    simp only [Fn2.hwBeyond, FTy.packed, FBin.fixed, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind]
    cases hwScalar .f32 { ftz := ftz } v1 with
    | none => cases hwScalar .f32 { ftz := ftz } v2 <;> rfl
    | some a =>
      cases hwScalar .f32 { ftz := ftz } v2 with
      | none => rfl
      | some b =>
        cases a <;> cases b <;> simp [FP.bin, HwFloat.bin, fp_mul_comm]
  simp only [Fn2.hwEvalWithInf, hhw, hbey]

/-! ## 5. `.reduce .msum` Uniform TensorCore Dot-Product Replay for Forward Attention -/

/-- Allowed integer variables inside a `.reduce .msum` dot-product factor's index expressions,
including outer loop iteration indices `iter 0 .. iter d.depth` for nested loops. -/
def dotAllowedVarsNested (S : KernelNumericsSummary) (d : ReadDefSummary) (k : Nat) : List Var :=
  .bound k :: .tid :: .iter d.depth :: d.indices ++
    (S.intParams.map fun p => .param p.1 p.2.1) ++
    (S.sregRanges.map fun s => .sreg s.1)

/-- Decidable check for `rule_shift_familyDot_reduceMsum` (supports arbitrary loop depth `d.depth`). -/
def checkReduceMsumDotNested (S : KernelNumericsSummary) (d : ReadDefSummary) (k : Nat)
    (lo hi : ℤ) (ty : FTy) (x y : SymTerm) : Bool :=
  let n := (hi - lo).toNat
  let allowed := dotAllowedVarsNested S d k
  decide (0 < n) &&
  decide (lo + (n : ℤ) = hi) &&
  (ty == .bf16 || ty == .f16) &&
  d.indices.all isLocalVar &&
  symTermEq d.body (.app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y)) &&
  (widenedElem? x == some ty) &&
  (widenedElem? y == some ty) &&
  !readsMath x && !readsMath y &&
  isSubstSafe allowed x && isSubstSafe allowed y

section ReduceMsumFwd

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem msumOf_fadd_exact_fwd {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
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

private theorem readExpShift_eq_self_of_isSubstCall_fwd {sites : List Nat} {allowed : List Var}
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
      have hiNr : d.noRounding = true := by
        induction d with
        | const _ => rfl
        | app2 f' x y _ ihy =>
          cases f' with
          | idxCons =>
            simp only [isPureIntIdxList, Bool.and_eq_true] at ht
            simp [SymTerm.noRounding, Fn2.rounds, isPureIntOver_noRounding ht.2.1, ihy ⟨ht.1, ht.2.2⟩]
          | _ => simp [isPureIntIdxList] at ht
        | _ => simp [isPureIntIdxList] at ht
      simp only [readExpShift, readExpShiftChildren,
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.1),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.2),
        readExpShift_eq_self_of_noRounding hiNr]
    | _ => simp [isSubstCall] at ht
  | _ => simp [isSubstCall] at ht

private theorem readExpShift_eq_self_of_isSubstSafe_fwd {sites : List Nat} {allowed : List Var}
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
      have haEq := readExpShift_eq_self_of_isSubstCall_fwd (sites := sites) ht.2
      simp only [readExpShift, haEq]
    | decodeFloat F =>
      simp only [isSubstSafe, Bool.and_eq_true] at ht
      have haEq := readExpShift_eq_self_of_isSubstCall_fwd (sites := sites) ht.2
      simp only [readExpShift, haEq]
    | _ => exact readExpShift_eq_self_of_isSubstCall_fwd (allowed := allowed) ht
  | _ => exact readExpShift_eq_self_of_isSubstCall_fwd (allowed := allowed) ht

/-- Any term whose integer `eval zenv` succeeds (where `zenv` agrees with both `envS` and `envHw`
and maps `initCell` to `none`) evaluates to the same `.int z` under both `hwVal` and `shiftVal`. -/
theorem shiftVal_and_hwVal_of_eval {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {zenv : Var → Option ℤ}
    (hAgreeS : ∀ v z, zenv v = some z → envS v = some (.int z))
    (hAgreeH : ∀ v z, zenv v = some z → envHw v = some (.int z))
    (hNoCellZ : ∀ a w, zenv (.initCell a w) = none) :
    ∀ {t : SymTerm} {z : ℤ},
      t.eval zenv = some z →
      shiftVal sites unspecified envS envHw M0 t = some (.int z) ∧
      t.hwVal unspecified envHw M0 = some (.int z) := by
  intro t
  induction t with
  | const n =>
    intro z h; simp only [SymTerm.eval, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | var v =>
    intro z h
    simp only [SymTerm.eval] at h
    exact ⟨by simp [shiftVal, readExpShift, shiftEvalVal, hAgreeS v z h],
           by simp [SymTerm.hwVal, hAgreeH v z h]⟩
  | unknown => intro z h; simp [SymTerm.eval] at h
  | app1 f a iha =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, hf⟩ := h
    obtain ⟨haSh, haHw⟩ := iha hza
    by_cases hass : ∃ s, f = .assumed s
    · obtain ⟨s, rfl⟩ := hass
      simp only [Fn1.evalIn, Fn1.eval, Option.some.injEq] at hf; subst hf
      constructor
      · simp only [shiftVal, readExpShift]
        split_ifs with hmem
        · simp only [shiftEvalVal, hmem, ↓reduceIte, haHw]
        · simp only [shiftEvalVal, hmem, Bool.false_eq_true, ↓reduceIte]
          exact haSh
      · simp only [SymTerm.hwVal, Option.bind_eq_bind, haHw, Option.bind_some,
          Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal]
    · have hnotAs : ∀ s, f ≠ .assumed s := fun s hc => hass ⟨s, hc⟩
      have hnotEx : ∀ m, f ≠ .fun1 .ex2 m .f32 := by
        intro m hc; subst hc; simp [Fn1.evalIn, Fn1.eval] at hf
      have hre : readExpShift sites (.app1 f a) = .app1 f (readExpShift sites a) := by
        cases f with
        | assumed s => exact absurd rfl (hnotAs s)
        | fun1 op m ty =>
          cases op <;> cases ty <;> try rfl
          exact absurd rfl (hnotEx m)
        | _ => rfl
      have hsh1 : shiftEvalVal sites unspecified envS envHw M0 (.app1 f (readExpShift sites a)) =
          (shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a)).bind (f.evalVal M0) := by
        cases f with
        | assumed s => exact absurd rfl (hnotAs s)
        | _ => rfl
      cases hd : f.isData
      · have hr : f.rounds = false := by cases f <;> simp [Fn1.isData, Fn1.rounds] at hd ⊢
        rw [Fn1.evalIn_of_not_isData _ (by simp [hd])] at hf
        have hev : f.evalVal M0 (.int za) = some (.int z) := by
          rw [Fn1.evalVal_int hd, hf, Option.map_some]
        constructor
        · simp only [shiftVal] at haSh ⊢
          rw [hre, hsh1, haSh, Option.bind_some, hev]
        · simp only [SymTerm.hwVal, Option.bind_eq_bind, haHw, Option.bind_some]
          exact fn1_hwEvalWithInf_of_some (by rw [fn1_hwEval_of_rounds_false unspecified M0 f hr, hev])
      · cases f with
        | initCell w => simp [Fn1.evalIn, hNoCellZ] at hf
        | _ => rw [Fn1.evalIn_of_ne _ (by intro w hc; cases hc), Fn1.eval_of_isData hd] at hf; cases hf
  | app2 f a b iha ihb =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, zb, hzb, hf⟩ := h
    obtain ⟨haSh, haHw⟩ := iha hza
    obtain ⟨hbSh, hbHw⟩ := ihb hzb
    have hnotMul : ∀ m, f ≠ .fbin .mul m .f32 := by intro m hc; subst hc; simp [Fn2.eval] at hf
    have hnotRead : ∀ g s p, f ≠ .readOf g s p := by intro g s p hc; subst hc; simp [Fn2.eval] at hf
    have hnotCar : ∀ s c i, f ≠ .carried s c i := by intro s c i hc; subst hc; simp [Fn2.eval] at hf
    have hnotMma : f ≠ .mmaAcc := by intro hc; subst hc; simp [Fn2.eval] at hf
    have hre : readExpShift sites (.app2 f a b) = .app2 f (readExpShift sites a) (readExpShift sites b) := by
      cases f with
      | fbin op m ty =>
        cases op <;> cases ty <;> try rfl
        exact absurd rfl (hnotMul m)
      | _ => rfl
    have hsh2 : shiftEvalVal sites unspecified envS envHw M0 (.app2 f (readExpShift sites a) (readExpShift sites b)) =
        (shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a)).bind fun va =>
        (shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites b)).bind fun vb =>
          f.evalVal envS M0 va vb := by
      cases f with
      | readOf g s p => exact absurd rfl (hnotRead g s p)
      | carried s c i => exact absurd rfl (hnotCar s c i)
      | _ => rfl
    have hfHw : (SymTerm.app2 f a b).hwVal unspecified envHw M0 =
        (a.hwVal unspecified envHw M0).bind fun vx => (b.hwVal unspecified envHw M0).bind fun vy =>
          f.hwEvalWithInf unspecified envHw M0 vx vy := by
      cases f <;> try (exact absurd rfl hnotMma)
      all_goals rfl
    cases hd : f.isData
    · have hr : f.rounds = false := by cases f <;> simp [Fn2.isData, Fn2.rounds] at hd ⊢
      have hevS : f.evalVal envS M0 (.int za) (.int zb) = some (.int z) := by
        rw [Fn2.evalVal_int hd (fun s w hc => by subst hc; simp [Fn2.eval] at hf), hf, Option.map_some]
      have hevH : f.evalVal envHw M0 (.int za) (.int zb) = some (.int z) := by
        rw [Fn2.evalVal_int hd (fun s w hc => by subst hc; simp [Fn2.eval] at hf), hf, Option.map_some]
      constructor
      · simp only [shiftVal] at haSh hbSh ⊢
        rw [hre, hsh2, haSh, hbSh, Option.bind_some, Option.bind_some, hevS]
      · rw [hfHw, haHw, hbHw]; simp only [Option.bind_some]
        exact fn2_hwEvalWithInf_of_some (by rw [fn2_hwEval_of_rounds_false unspecified envHw M0 f hr, hevH])
    · cases f with
      | zbin op t =>
        simp only [Fn2.eval] at hf
        constructor
        · simp only [shiftVal] at haSh hbSh ⊢
          rw [hre, hsh2, haSh, hbSh, Option.bind_some, Option.bind_some]
          simp [Fn2.evalVal, hf]
        · rw [hfHw, haHw, hbHw]; simp only [Option.bind_some]
          exact fn2_hwEvalWithInf_of_some (by simp [Fn2.hwEval, Fn2.evalVal, hf])
      | zcmp c =>
        simp only [Fn2.eval, Option.some.injEq] at hf; subst hf
        constructor
        · simp only [shiftVal] at haSh hbSh ⊢
          rw [hre, hsh2, haSh, hbSh, Option.bind_some, Option.bind_some]; simp [Fn2.evalVal]
        · rw [hfHw, haHw, hbHw]; simp only [Option.bind_some]
          exact fn2_hwEvalWithInf_of_some (by simp [Fn2.hwEval, Fn2.evalVal])
      | _ => rw [Fn2.eval_of_isData hd rfl] at hf; cases hf
  | app3 f a b c iha ihb ihc =>
    intro z h
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, hbr⟩ := h
      obtain ⟨haSh, haHw⟩ := iha hza
      constructor
      · simp only [shiftVal] at haSh
        simp only [shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind, haSh,
          Option.bind_some, Val.int.injEq]
        split_ifs at hbr ⊢
        · exact (ihb hbr).1
        · exact (ihc hbr).1
      · simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some, Val.int.injEq]
        split_ifs at hbr ⊢
        · exact (ihb hbr).2
        · exact (ihc hbr).2
    · have hfEval : (SymTerm.app3 f a b c).eval zenv =
          (a.eval zenv).bind fun vx => (b.eval zenv).bind fun vy =>
            (c.eval zenv).bind fun vz => f.eval vx vy vz := by
        cases f <;> try (exact absurd rfl hselp)
        all_goals rfl
      rw [hfEval] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, zb, hzb, zc, hzc, hf⟩ := h
      obtain ⟨haSh, haHw⟩ := iha hza
      obtain ⟨hbSh, hbHw⟩ := ihb hzb
      obtain ⟨hcSh, hcHw⟩ := ihc hzc
      have hd : f.isData = false := by cases f <;> simp [Fn3.isData, Fn3.eval] at hf ⊢
      have hr : f.rounds = false := by cases f <;> simp [Fn3.isData, Fn3.rounds] at hd ⊢
      have hre : readExpShift sites (.app3 f a b c) =
          .app3 f (readExpShift sites a) (readExpShift sites b) (readExpShift sites c) := by
        cases f <;> try rfl
        simp [Fn3.eval] at hf
      have hsh3 : shiftEvalVal sites unspecified envS envHw M0
            (.app3 f (readExpShift sites a) (readExpShift sites b) (readExpShift sites c)) =
          (shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a)).bind fun va =>
          (shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites b)).bind fun vb =>
          (shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites c)).bind fun vc =>
            f.evalVal va vb vc := by
        cases f <;> first | exact absurd rfl hselp | (simp [Fn3.eval] at hf; done) | rfl
      have hfHw : (SymTerm.app3 f a b c).hwVal unspecified envHw M0 =
          (a.hwVal unspecified envHw M0).bind fun vx => (b.hwVal unspecified envHw M0).bind fun vy =>
            (c.hwVal unspecified envHw M0).bind fun vz => f.hwEvalWithInf vx vy vz := by
        cases f <;> first | exact absurd rfl hselp | (simp [Fn3.eval] at hf; done) | rfl
      have hev : f.evalVal (.int za : Val 𝕜) (.int zb) (.int zc) = some (.int z) := by
        rw [Fn3.evalVal_int hd, hf, Option.map_some]
      constructor
      · simp only [shiftVal] at haSh hbSh hcSh ⊢
        rw [hre, hsh3, haSh, hbSh, hcSh, Option.bind_some, Option.bind_some, Option.bind_some, hev]
      · rw [hfHw, haHw, hbHw, hcHw]; simp only [Option.bind_some]
        exact fn3_hwEvalWithInf_of_some (by rw [fn3_hwEval_of_rounds_false f hr, hev])

private theorem shiftVal_substBound_pureInt {sites : List Nat} {allowed : List Var}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {k : Nat} {c : ℤ}
    (hsh : EnvShiftAgree envS envHw)
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hNoEx : ∀ v ∈ allowed, isExactCallVar v = false)
    (hIntH : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, envHw v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} (ht : isPureIntOver allowed t = true)
    {z : ℤ} (hev : t.evalVal (fun v => if v == .bound k then some (.int c) else envHw v) M0 = some (.int z)) :
    shiftVal sites unspecified envS envHw M0 (substBound k c t) = some (.int z) := by
  have hIntExt : ∀ v ∈ allowed, ∀ val, (if v == .bound k then some (.int c) else envHw v) = some val →
      ∃ zv : ℤ, val = .int zv := by
    intro v hv val hval
    by_cases hvk : v = .bound k
    · subst hvk; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hval; exact ⟨c, hval.symm⟩
    · simp only [beq_iff_eq, hvk, ↓reduceIte] at hval; exact hIntH v hv hvk val hval
  rw [evalVal_eq_map_eval_of_pureIntOver hNoCell hIntExt ht] at hev
  obtain ⟨z', he, hval⟩ := Option.map_eq_some_iff.mp hev
  cases hval
  let zenv : Var → Option ℤ := fun v => if isExactCallVar v then none else intEnvNoCell envHw v
  have hEvalEq : ∀ {u : SymTerm}, isPureIntOver allowed u = true →
      u.eval (intEnvNoCell (fun v => if v == .bound k then some (.int c) else envHw v)) =
      u.eval (fun v => if v == .bound k then some c else zenv v) := by
    intro u
    induction u with
    | const _ => intro _; rfl
    | var v =>
      intro hu
      simp only [isPureIntOver, List.contains_eq_mem, decide_eq_true_eq] at hu
      have hneEx : isExactCallVar v = false := hNoEx v hu
      simp only [SymTerm.eval, zenv, hneEx, Bool.false_eq_true, ↓reduceIte]
      unfold intEnvNoCell
      split
      · rename_i a w; exact absurd rfl (hNoCell (.initCell a w) hu a w)
      · by_cases hvk : v == .bound k <;> simp [hvk]
    | unknown => intro hu; simp [isPureIntOver] at hu
    | app1 f a iha =>
      intro hu; simp only [isPureIntOver, Bool.and_eq_true] at hu
      simp only [SymTerm.eval, iha hu.2]
      cases f with
      | initCell w => simp [Fn1.isData] at hu
      | _ => rfl
    | app2 f a b iha ihb =>
      intro hu
      cases f <;> simp [isPureIntOver, Fn2.isData] at hu
      all_goals simp only [SymTerm.eval, iha hu.1, ihb hu.2]
    | app3 f a b d iha ihb ihd =>
      intro hu
      cases f <;> simp [isPureIntOver, Fn3.isData] at hu
      all_goals simp only [SymTerm.eval, iha hu.1.1, ihb hu.1.2, ihd hu.2]
  rw [hEvalEq ht] at he
  have hSub := eval_substBound_pureInt (allowed := allowed) (env := zenv) ht he
  refine (shiftVal_and_hwVal_of_eval (sites := sites) (unspecified := unspecified) (M0 := M0)
    (envS := envS) (envHw := envHw) (zenv := zenv) ?_ ?_ ?_ hSub).1
  · intro v zv hv
    simp only [zenv] at hv
    split_ifs at hv with hEx
    have hEq := hsh v (Bool.eq_false_iff.mpr hEx)
    unfold intEnvNoCell at hv
    split at hv
    · cases hv
    · rw [hEq]
      cases h' : envHw v with
      | none => simp [h'] at hv
      | some val => cases val <;> simp_all
  · intro v zv hv
    simp only [zenv] at hv
    split_ifs at hv with hEx
    unfold intEnvNoCell at hv
    split at hv
    · cases hv
    · cases h' : envHw v with
      | none => simp [h'] at hv
      | some val => cases val <;> simp_all
  · intro a w; simp [zenv, isExactCallVar, intEnvNoCell]

/-- Any term whose integer `eval zenv` succeeds has the exact same `eval zenv` after `readExpShift`. -/
private theorem eval_readExpShift_of_eval_some {sites : List Nat} {zenv : Var → Option ℤ} :
    ∀ {t : SymTerm} {z : ℤ}, t.eval zenv = some z → (readExpShift sites t).eval zenv = some z := by
  intro t
  induction t with
  | const n => intro z h; exact h
  | var v => intro z h; exact h
  | unknown => intro z h; simp [SymTerm.eval] at h
  | app1 f a iha =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, hf⟩ := h
    by_cases hass : ∃ s, f = .assumed s
    · obtain ⟨s, rfl⟩ := hass
      simp only [readExpShift]
      split_ifs
      · simpa [SymTerm.eval, hza] using hf
      · simpa [SymTerm.eval, iha hza] using hf
    · have hnotAs : ∀ s, f ≠ .assumed s := fun s hc => hass ⟨s, hc⟩
      have hnotEx : ∀ m, f ≠ .fun1 .ex2 m .f32 := by
        intro m hc; subst hc; simp [Fn1.evalIn, Fn1.eval] at hf
      have hre : readExpShift sites (.app1 f a) = .app1 f (readExpShift sites a) := by
        cases f with
        | assumed s => exact absurd rfl (hnotAs s)
        | fun1 op m ty =>
          cases op <;> cases ty <;> try rfl
          exact absurd rfl (hnotEx m)
        | _ => rfl
      rw [hre]; simp only [SymTerm.eval, Option.bind_eq_bind, iha hza, Option.bind_some, hf]
  | app2 f a b iha ihb =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, zb, hzb, hf⟩ := h
    have hre : readExpShift sites (.app2 f a b) = .app2 f (readExpShift sites a) (readExpShift sites b) := by
      cases f with
      | fbin op m ty =>
        cases op <;> cases ty <;> try rfl
        simp [Fn2.eval] at hf
      | _ => rfl
    rw [hre]; simp only [SymTerm.eval, Option.bind_eq_bind, iha hza, ihb hzb, Option.bind_some, hf]
  | app3 f a b c iha ihb ihc =>
    intro z h
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, hbr⟩ := h
      simp only [readExpShift, SymTerm.eval, Option.bind_eq_bind, iha hza, Option.bind_some]
      split_ifs at hbr ⊢
      · exact ihb hbr
      · exact ihc hbr
    · have hfEval : (SymTerm.app3 f a b c).eval zenv =
          (a.eval zenv).bind fun vx => (b.eval zenv).bind fun vy =>
            (c.eval zenv).bind fun vz => f.eval vx vy vz := by
        cases f <;> try (exact absurd rfl hselp)
        all_goals rfl
      rw [hfEval] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, zb, hzb, zc, hzc, hf⟩ := h
      have hre : readExpShift sites (.app3 f a b c) =
          .app3 f (readExpShift sites a) (readExpShift sites b) (readExpShift sites c) := by
        cases f <;> try rfl
        simp [Fn3.eval] at hf
      rw [hre]
      have hfEval' : (SymTerm.app3 f (readExpShift sites a) (readExpShift sites b) (readExpShift sites c)).eval zenv =
          ((readExpShift sites a).eval zenv).bind fun vx => ((readExpShift sites b).eval zenv).bind fun vy =>
            ((readExpShift sites c).eval zenv).bind fun vz => f.eval vx vy vz := by
        cases f <;> try (exact absurd rfl hselp)
        all_goals rfl
      rw [hfEval', iha hza, ihb hzb, ihc hzc]
      simpa using hf

private theorem isPureIntOver_noExactCallVars {allowed : List Var}
    (hNoEx : ∀ v ∈ allowed, isExactCallVar v = false) :
    ∀ {a : SymTerm}, isPureIntOver allowed a = true → noExactCallVars a = true := by
  intro a
  induction a with
  | const _ => intro _; rfl
  | var v =>
    intro ha
    simp only [isPureIntOver, List.contains_eq_mem, decide_eq_true_eq] at ha
    simp [noExactCallVars, hNoEx v ha]
  | unknown => intro ha; simp [isPureIntOver] at ha
  | app1 f x ih =>
    intro ha
    simp only [isPureIntOver, Bool.and_eq_true] at ha
    exact ih ha.2
  | app2 f x y ihx ihy =>
    intro ha
    cases f <;> simp [isPureIntOver, Fn2.isData, noExactCallVars] at ha ⊢
    all_goals exact ⟨ihx ha.1, ihy ha.2⟩
  | app3 f x y z ihx ihy ihz =>
    intro ha
    cases f <;> simp [isPureIntOver, Fn3.isData, noExactCallVars] at ha ⊢
    all_goals exact ⟨⟨ihx ha.1.1, ihy ha.1.2⟩, ihz ha.2⟩

private theorem shiftVal_substBound_call {sites : List Nat} {allowed : List Var}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {k : Nat} {c : ℤ}
    (hsh : EnvShiftAgree envS envHw)
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hNoEx : ∀ v ∈ allowed, isExactCallVar v = false)
    (hIntS : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, envS v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} {vE : Val 𝕜} (ht : isSubstCall allowed t = true)
    (hv : shiftVal sites unspecified
      (fun v => if v == .bound k then some (.int c) else envS v)
      (fun v => if v == .bound k then some (.int c) else envHw v) M0 t = some vE) :
    shiftVal sites unspecified envS envHw M0 (substBound k c t) = some vE ∧
    (∀ srcTy dw sw, SymTerm.mk1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t) =
      .app1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t)) ∧
    (∀ F, SymTerm.mk1 (.decodeFloat F) (substBound k c t) =
      .app1 (.decodeFloat F) (substBound k c t)) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int c) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int c) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := EnvShiftAgree.setBound hsh k c
  have hPureEq : ∀ a, isPureIntOver allowed a = true →
      shiftEvalVal sites unspecified envS' envH' M0 (readExpShift sites a) = a.evalVal envH' M0 := by
    intro a ha
    have hnr := isPureIntOver_noRounding ha
    have hne := isPureIntOver_noExactCallVars hNoEx ha
    exact shiftVal_of_noRounding (sites := sites) (unspecified := unspecified) (M0 := M0) hsh' hnr hne
  have hIntH : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, envHw v = some val → ∃ z : ℤ, val = .int z := by
    intro v hv hne val hval
    rw [← hsh v (hNoEx v hv)] at hval
    exact hIntS v hv hne val hval
  cases t with
  | app2 f a b =>
    cases f with
    | readOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [shiftVal, readExpShift_eq_self_of_isSubstCall_fwd (allowed := allowed)
        (by simp [isSubstCall, ht.1, ht.2] : isSubstCall allowed (.app2 (.readOf g s p) a b) = true),
        shiftEvalVal, Option.bind_eq_bind] at hv
      rw [← readExpShift_eq_self_of_noRounding (sites := sites) (isPureIntOver_noRounding ht.1),
          hPureEq a ht.1,
          ← readExpShift_eq_self_of_noRounding (sites := sites) (isPureIntOver_noRounding ht.2),
          hPureEq b ht.2] at hv
      cases ha : a.evalVal envH' M0 with
      | none => simp [ha] at hv
      | some va =>
        cases hb : b.evalVal envH' M0 with
        | none => simp [ha, hb] at hv
        | some vb =>
          simp only [ha, hb, Option.bind_some] at hv
          cases va <;> try (simp [Fn2.evalVal] at hv; done)
          cases vb <;> try (simp [Fn2.evalVal] at hv; done)
          rename_i tv kv
          have ha' : shiftVal sites unspecified envS envHw M0 (substBound k c a) = some (.int tv) :=
            shiftVal_substBound_pureInt hsh hNoCell hNoEx hIntH ht.1 ha
          have hb' : shiftVal sites unspecified envS envHw M0 (substBound k c b) = some (.int kv) :=
            shiftVal_substBound_pureInt hsh hNoCell hNoEx hIntH ht.2 hb
          have hna : substBound k c a ≠ .unknown := by
            intro hu; rw [hu] at ha'; simp [shiftVal, readExpShift, shiftEvalVal] at ha'
          have hnb : substBound k c b ≠ .unknown := by
            intro hu; rw [hu] at hb'; simp [shiftVal, readExpShift, shiftEvalVal] at hb'
          have hmk : SymTerm.mk2 (.readOf g s p) (substBound k c a) (substBound k c b) =
              .app2 (.readOf g s p) (substBound k c a) (substBound k c b) := by
            unfold SymTerm.mk2; split <;> simp_all [Fn2.eval, Fn2.isData]
          refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl, fun _ => by simp only [substBound, hmk]; rfl⟩
          simp only [substBound, hmk, shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind]
          simp only [shiftVal] at ha' hb'
          rw [ha', hb', Option.bind_some, Option.bind_some]
          have hne : (Var.readAt g s p tv kv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          simpa [Fn2.evalVal, envS', hne] using hv
    | _ => simp [isSubstCall] at ht
  | app3 f a b d =>
    cases f with
    | wgElemOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [shiftVal, readExpShift_eq_self_of_isSubstCall_fwd (allowed := allowed)
        (by simp [isSubstCall, ht.1.1, ht.1.2, ht.2] : isSubstCall allowed (.app3 (.wgElemOf g s p) a b d) = true),
        shiftEvalVal, Option.bind_eq_bind] at hv
      rw [← readExpShift_eq_self_of_noRounding (sites := sites) (isPureIntOver_noRounding ht.1.1),
          hPureEq a ht.1.1,
          ← readExpShift_eq_self_of_noRounding (sites := sites) (isPureIntOver_noRounding ht.1.2),
          hPureEq b ht.1.2,
          ← readExpShift_eq_self_of_noRounding (sites := sites) (isPureIntOver_noRounding ht.2),
          hPureEq d ht.2] at hv
      cases ha : a.evalVal envH' M0 with
      | none => simp [ha] at hv
      | some va =>
        cases hb : b.evalVal envH' M0 with
        | none => simp [ha, hb] at hv
        | some vb =>
          cases hd : d.evalVal envH' M0 with
          | none => simp [ha, hb, hd] at hv
          | some vd =>
            simp only [ha, hb, hd, Option.bind_some] at hv
            cases va <;> try (simp at hv; done)
            cases vb <;> try (simp at hv; done)
            cases vd <;> try (simp at hv; done)
            rename_i tv kv nv
            have ha' : shiftVal sites unspecified envS envHw M0 (substBound k c a) = some (.int tv) :=
              shiftVal_substBound_pureInt hsh hNoCell hNoEx hIntH ht.1.1 ha
            have hb' : shiftVal sites unspecified envS envHw M0 (substBound k c b) = some (.int kv) :=
              shiftVal_substBound_pureInt hsh hNoCell hNoEx hIntH ht.1.2 hb
            have hd' : shiftVal sites unspecified envS envHw M0 (substBound k c d) = some (.int nv) :=
              shiftVal_substBound_pureInt hsh hNoCell hNoEx hIntH ht.2 hd
            have hna : substBound k c a ≠ .unknown := by
              intro hu; rw [hu] at ha'; simp [shiftVal, readExpShift, shiftEvalVal] at ha'
            have hnb : substBound k c b ≠ .unknown := by
              intro hu; rw [hu] at hb'; simp [shiftVal, readExpShift, shiftEvalVal] at hb'
            have hnd : substBound k c d ≠ .unknown := by
              intro hu; rw [hu] at hd'; simp [shiftVal, readExpShift, shiftEvalVal] at hd'
            have hmk : SymTerm.mk3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) =
                .app3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) := by
              unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl, fun _ => by simp only [substBound, hmk]; rfl⟩
            simp only [substBound, hmk, shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind]
            simp only [shiftVal] at ha' hb' hd'
            rw [ha', hb', hd', Option.bind_some, Option.bind_some, Option.bind_some]
            have hne : (Var.wgElemAt g s p tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
            simpa [envS', hne] using hv
    | familyReadOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [shiftVal, readExpShift_eq_self_of_isSubstCall_fwd (allowed := allowed)
        (by simp [isSubstCall, ht.1.1, ht.1.2, ht.2] : isSubstCall allowed (.app3 (.familyReadOf g s p) a b d) = true),
        shiftEvalVal, Option.bind_eq_bind] at hv
      rw [← readExpShift_eq_self_of_noRounding (sites := sites) (isPureIntOver_noRounding ht.1.1),
          hPureEq a ht.1.1,
          ← readExpShift_eq_self_of_noRounding (sites := sites) (isPureIntOver_noRounding ht.1.2),
          hPureEq b ht.1.2] at hv
      cases ha : a.evalVal envH' M0 with
      | none => simp [ha] at hv
      | some va =>
        cases hb : b.evalVal envH' M0 with
        | none => simp [ha, hb] at hv
        | some vb =>
          cases hd : d.indexInts envS' with
          | none => simp [ha, hb, hd] at hv
          | some isv =>
            simp only [ha, hb, hd, Option.bind_some] at hv
            cases va <;> try (simp at hv; done)
            cases vb <;> try (simp at hv; done)
            rename_i tv kv
            have ha' : shiftVal sites unspecified envS envHw M0 (substBound k c a) = some (.int tv) :=
              shiftVal_substBound_pureInt hsh hNoCell hNoEx hIntH ht.1.1 ha
            have hb' : shiftVal sites unspecified envS envHw M0 (substBound k c b) = some (.int kv) :=
              shiftVal_substBound_pureInt hsh hNoCell hNoEx hIntH ht.1.2 hb
            have hd' : (substBound k c d).indexInts envS = some isv :=
              indexInts_substBound_pureInt (M0 := M0) hNoCell hIntS ht.2 hd
            have hna : substBound k c a ≠ .unknown := by
              intro hu; rw [hu] at ha'; simp [shiftVal, readExpShift, shiftEvalVal] at ha'
            have hnb : substBound k c b ≠ .unknown := by
              intro hu; rw [hu] at hb'; simp [shiftVal, readExpShift, shiftEvalVal] at hb'
            have hnd : substBound k c d ≠ .unknown := by
              intro hu; rw [hu] at hd'; simp [SymTerm.indexInts] at hd'
            have hmk : SymTerm.mk3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) =
                .app3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) := by
              unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl, fun _ => by simp only [substBound, hmk]; rfl⟩
            have hdRe : (readExpShift sites (substBound k c d)).indexInts envS = some isv := by
              have hIdxNr : ∀ t' isv', t'.indexInts envS = some isv' → (readExpShift sites t').indexInts envS = some isv' := by
                intro t'
                induction t' with
                | const z => intro _ hi; exact hi
                | app2 f' x' y' _ ihy =>
                  intro isv' hi
                  cases f' with
                  | idxCons =>
                    simp only [SymTerm.indexInts, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.pure_def, Option.some.injEq] at hi
                    obtain ⟨zx, hzx, zs, hzs, rfl⟩ := hi
                    simp only [readExpShift, SymTerm.indexInts, Option.bind_eq_bind,
                      eval_readExpShift_of_eval_some hzx, ihy _ hzs, Option.bind_some, Option.pure_def]
                  | _ => simp [SymTerm.indexInts] at hi
                | _ => intro _ hi; simp [SymTerm.indexInts] at hi
              exact hIdxNr _ _ hd'
            simp only [substBound, hmk, shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind]
            simp only [shiftVal] at ha' hb'
            rw [ha', hb', hdRe, Option.bind_some, Option.bind_some]
            have hne : (Var.familyAt g s p tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
            simpa [envS', hne] using hv
    | _ => simp [isSubstCall] at ht
  | _ => simp [isSubstCall] at ht

/-- Key `shiftVal` preservation under `substBound` for dot-product factors (`wgElemOf`, `familyReadOf`,
`readOf`, wrapped in `cvt.f32.{bf16,f16}`). -/
theorem shiftVal_substBound_eq {sites : List Nat} {allowed : List Var} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hsh : EnvShiftAgree envS envHw)
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hNoEx : ∀ v ∈ allowed, isExactCallVar v = false)
    (hIntS : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, envS v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} {vE : Val 𝕜} (ht : isSubstSafe allowed t = true)
    (hv : shiftVal sites unspecified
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
              obtain ⟨⟨⟨⟨hm, hty⟩, hdw⟩, hsw⟩, hcall⟩ := ht
              subst hm
              have hreA : readExpShift sites a = a := readExpShift_eq_self_of_isSubstCall_fwd hcall
              simp only [shiftVal, readExpShift, hreA, shiftEvalVal, Option.bind_eq_bind,
                Option.bind_eq_some_iff] at hv
              obtain ⟨va, hva, hfn⟩ := hv
              have hva' : shiftVal sites unspecified
                  (fun v => if v == .bound k then some (.int c) else envS v)
                  (fun v => if v == .bound k then some (.int c) else envHw v) M0 a = some va := by
                simp only [shiftVal, hreA]; exact hva
              obtain ⟨hvaSub, hmk, _⟩ := shiftVal_substBound_call hsh hNoCell hNoEx hIntS hcall hva'
              simp only [substBound, hmk srcTy dw sw, shiftVal, readExpShift, shiftEvalVal,
                Option.bind_eq_bind]
              simp only [shiftVal] at hvaSub
              rw [hvaSub, Option.bind_some, hfn]
            | _ => simp [isSubstSafe, isSubstCall] at ht
          | _ => simp [isSubstSafe, isSubstCall] at ht
        | _ => simp [isSubstSafe, isSubstCall] at ht
    | decodeFloat F =>
      simp only [isSubstSafe, Bool.and_eq_true] at ht
      have hreA : readExpShift sites a = a := readExpShift_eq_self_of_isSubstCall_fwd ht.2
      simp only [shiftVal, readExpShift, hreA, shiftEvalVal, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, hfn⟩ := hv
      have hva' : shiftVal sites unspecified
          (fun v => if v == .bound k then some (.int c) else envS v)
          (fun v => if v == .bound k then some (.int c) else envHw v) M0 a = some va := by
        simp only [shiftVal, hreA]; exact hva
      obtain ⟨hvaSub, _, hmk⟩ := shiftVal_substBound_call hsh hNoCell hNoEx hIntS ht.2 hva'
      simp only [substBound, hmk F, shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind]
      simp only [shiftVal] at hvaSub
      rw [hvaSub, Option.bind_some, hfn]
    | _ => simp [isSubstSafe, isSubstCall] at ht
  | app2 f a b => exact (shiftVal_substBound_call hsh hNoCell hNoEx hIntS ht hv).1
  | app3 f a b d => exact (shiftVal_substBound_call hsh hNoCell hNoEx hIntS ht hv).1
  | _ => simp [isSubstSafe, isSubstCall] at ht

private theorem dotLeftSum_map_range {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (f : ℕ → SymTerm × SymTerm) (r : ℕ → 𝕜) :
    ∀ (n : ℕ),
      (∀ i < n, ∃ vx : Val 𝕜,
        shiftVal sites unspecified envS envHw M0 (f i).1 = some vx ∧
        FP.ofVal .fp32 vx = some ((r i : 𝕜) : ExtReal 𝕜)) →
      dotLeftSum sites unspecified envS envHw M0 ((List.range n).map f) =
        some (((List.finRange n).map fun j => r j.1).sum) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have hprev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨vx, hvx, hof⟩ := h n (Nat.lt_succ_self n)
    have hlast : dotLeftSum sites unspecified envS envHw M0 [f n] = some (r n) := by
      simp only [dotLeftSum, hvx, Option.bind_eq_bind, Option.bind_some, hof,
        ExtReal.toReal?, add_zero, Option.pure_def]
    have hsum : (((List.finRange (n + 1)).map fun j => r j.1).sum) =
        (((List.finRange n).map fun j => r j.1).sum) + r n := by
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      rfl
    rw [hsum]
    have happ : ∀ (l₁ l₂ : List (SymTerm × SymTerm)) (s₁ s₂ : 𝕜),
        dotLeftSum sites unspecified envS envHw M0 l₁ = some s₁ →
        dotLeftSum sites unspecified envS envHw M0 l₂ = some s₂ →
        dotLeftSum sites unspecified envS envHw M0 (l₁ ++ l₂) = some (s₁ + s₂) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ s₁ s₂ h₁ h₂
        simp only [dotLeftSum, Option.some.injEq] at h₁; subst h₁
        simpa [zero_add] using h₂
      | cons p rest ih1 =>
        intro l₂ s₁ s₂ h₁ h₂
        rcases p with ⟨x, y⟩
        simp only [dotLeftSum, Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁
        obtain ⟨vx', hvx', fv, hfv, hrest⟩ := h₁
        cases hrx : fv.toReal? with
        | none => simp [hrx] at hrest
        | some rx =>
          simp only [hrx, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hrest
          obtain ⟨srest, hsrest, rfl⟩ := hrest
          simp only [List.cons_append, dotLeftSum, Option.bind_eq_bind, hvx', Option.bind_some,
            hfv, hrx, ih1 l₂ srest s₂ hsrest h₂, Option.pure_def, Option.some.injEq]
          ring
    exact happ _ _ _ _ hprev hlast

private theorem dotAllowedVarsNested_props {S : KernelNumericsSummary} {d : ReadDefSummary} {k : Nat}
    {envHw0 : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin envHw0 M0)
    (hloc : d.indices.all isLocalVar = true)
    (tv kv : ℤ) (isv : List ℤ) (hlen : isv.length = d.indices.length) :
    (∀ v ∈ dotAllowedVarsNested S d k, ∀ a w, v ≠ .initCell a w) ∧
    (∀ v ∈ dotAllowedVarsNested S d k, isExactCallVar v = false) ∧
    (∀ v ∈ dotAllowedVarsNested S d k, v ≠ .bound k → ∀ val,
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
    simp only [dotAllowedVarsNested, List.mem_append, List.mem_cons, List.mem_map] at hv
    rcases hv with (((h | h | h | hvIdx) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> try (cases h; done)
    have hl := List.all_eq_true.mp hloc _ hvIdx; simp [isLocalVar] at hl
  · intro v hv
    simp only [dotAllowedVarsNested, List.mem_append, List.mem_cons, List.mem_map] at hv
    rcases hv with (((rfl | rfl | rfl | hvIdx) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> try rfl
    have hl := List.all_eq_true.mp hloc _ hvIdx
    cases v <;> simp [isLocalVar, isExactCallVar] at hl ⊢
  · intro v hv hne val hval
    simp only [dotAllowedVarsNested, List.mem_append, List.mem_cons, List.mem_map] at hv
    rcases hv with (((rfl | rfl | rfl | hvIdx) | ⟨p, hp, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact absurd rfl hne
    · cases hl : (d.indices.zip isv).lookup .tid with
      | some z => simp only [envAtIndices, hl, Option.some.injEq] at hval; exact ⟨z, hval.symm⟩
      | none => simp only [envAtIndices, envAt, hl, ↓reduceIte, Option.some.injEq] at hval; exact ⟨tv, hval.symm⟩
    · cases hl : (d.indices.zip isv).lookup (.iter d.depth) with
      | some z => simp only [envAtIndices, hl, Option.some.injEq] at hval; exact ⟨z, hval.symm⟩
      | none =>
        have hneTid : Var.iter d.depth ≠ .tid := by intro h; cases h
        simp only [envAtIndices, envAt, hl, hneTid, ↓reduceIte, Option.some.injEq] at hval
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

/-- Rule: calling a `.reduce .msum` dot-product `familyDef` (`Σmma j ∈ [lo, hi), mul.f32(x, y)`)
yields `UniformDotBoundsHolds` for Forward Attention from ONE quantified bound on `x` and ONE on `y`
(no unrolling, supports arbitrary loop depth `d.depth`). -/
theorem rule_shift_familyDot_reduceMsum_k {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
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
    (hchk : checkReduceMsumDotNested S d k lo hi ty x y = true)
    (heA0 : (0 : 𝕜) ≤ eA.rel.toField ∧ (0 : 𝕜) ≤ eA.abs.toField)
    (P : ℤ → Prop)
    (hP : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) → P kv)
    (hx : ∀ tv kv : ℤ, P kv → ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x)
    (hy : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eB unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 y) :
    UniformDotBoundsHolds S.shiftSites ty (hi - lo).toNat eA eB unspecified envS envHw envW M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  unfold checkReduceMsumDotNested at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnPos, hloHi⟩, htyOr⟩, hloc⟩, hbodyEq⟩, hwx⟩, hwy⟩, hnmX⟩, hnmY⟩, hsafeX⟩, hsafeY⟩ := hchk
  have hbody : d.body = .app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y) :=
    symTermEq_eq hbodyEq
  have h0y := hy 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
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
  refine ⟨htyOr, heA0.1, heA0.2, h0y.1, h0y.2.1, fun vD hvD => ?_⟩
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
        have hrxEq : readExpShift S.shiftSites x = x := readExpShift_eq_self_of_isSubstSafe_fwd hsafeX
        have hryEq : readExpShift S.shiftSites y = y := readExpShift_eq_self_of_isSubstSafe_fwd hsafeY
        set envS' := envAtIndices envS0 d.depth tv kv d.indices isv
        set envH' := envAtIndices envHw0 d.depth tv kv d.indices isv
        have hsh' : EnvShiftAgree envS' envH' := hsh0.envAtIndices d.depth tv kv d.indices isv
        have hnmMul : readsMath (.app2 (.fbin .mul {} .f32) x y) = false := by
          cases x with
          | app1 f _ => cases f <;> simp [widenedElem?] at hwx <;> rfl
          | app3 f _ _ _ => cases f <;> simp [widenedElem?] at hwx <;> rfl
          | _ => simp [widenedElem?] at hwx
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
          rw [readExpShift_of_readsMath_false hnmMul rfl, readExpShiftChildren, hrxEq, hryEq] at heq
          simp only [shiftEvalVal, Bind.bind] at heq
          rw [Option.bind_eq_some_iff] at heq; obtain ⟨vx, hvx, heq⟩ := heq
          rw [Option.bind_eq_some_iff] at heq; obtain ⟨vy, hvy, hmul⟩ := heq
          have hxi := hx tv kv (hP kv hkE) isv hlen (lo + (i : ℤ)) (by omega) (by omega)
          have hyi := hy tv kv isv hlen (lo + (i : ℤ)) (by omega) (by omega)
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
        obtain ⟨rs, hLenRs, hofD, hTerm⟩ := msumOf_fadd_exact_fwd hvD hAllFin
        rw [List.length_map, List.length_range] at hLenRs
        obtain ⟨hNoCell, hNoEx, hIntH⟩ := dotAllowedVarsNested_props hparams hloc tv kv isv hlen
        have hIntS : ∀ v ∈ dotAllowedVarsNested S d k, v ≠ .bound k → ∀ val, envS' v = some val → ∃ z : ℤ, val = .int z := by
          intro v hv hne val hval
          rw [hsh' v (hNoEx v hv)] at hval
          exact hIntH v hv hne val hval
        have hPerIdx : ∀ i (hi' : i < n),
            ∃ (aEx bEx aHw bHw : 𝕜) (vXa vHa vHb : Val 𝕜),
              rs[i]'(by omega) = aEx * bEx ∧
              shiftVal S.shiftSites unspecified envS' envH' M0
                (x.replace fun v => if v == .bound k then some (.const (lo + i)) else none) = some vXa ∧
              FP.ofVal .fp32 vXa = some (aEx : ExtReal 𝕜) ∧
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
          have hxi := hx tv kv (hP kv hkE) isv hlen (lo + i) (by omega) (by omega)
          have hyi := hy tv kv isv hlen (lo + i) (by omega) (by omega)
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
            rw [replace_eq_substBound_of_isSubstSafe hsafeX]
            exact shiftVal_substBound_eq hsh' hNoCell hNoEx hIntS hsafeX hvx'
          have haRepHw : (x.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHa := by
            rw [replace_eq_substBound_of_isSubstSafe hsafeX]
            exact hwVal_substBound_eq hNoCell hIntH hsafeX haHw
          have hbRepHw : (y.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHb := by
            rw [replace_eq_substBound_of_isSubstSafe hsafeY]
            exact hwVal_substBound_eq hNoCell hIntH hsafeY hbHw
          exact ⟨aEx, bEx, aHw, bHw, vx, vHa, vHb, hrsEq, haRepSh, hofAE, haRepHw, hofAH, hbRepHw, hofBH,
            hALo, hAHi, hAErr, hBLo, hBHi, hBErr⟩
        choose fAEx fBEx fAHw fBHw fVXa fVHa fVHb hAll using hPerIdx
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
          rw [hagH (.familyDotLenAt d.group d.site d.part) rfl, hlenEnv]
          simp only [List.length_map, List.length_range, Int.toNat_natCast, Option.bind_some]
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
          · simp [dotTyCode] at hcode; subst hcode
            simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
            convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FTy.bf16, ps)) = some (FTy.bf16, psHw) by
              rw [hMapM]; rfl) using 2
            exact congrArg (fun f => (List.range n).mapM f) hFunEq
          · simp [dotTyCode] at hcode; subst hcode
            simp only [↓reduceIte]
            convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FTy.f16, ps)) = some (FTy.f16, psHw) by
              rw [hMapM]; rfl) using 2
            exact congrArg (fun f => (List.range n).mapM f) hFunEq
        have hLeftSum : dotLeftSum S.shiftSites unspecified envS' envH' M0
            ((List.range n).map fun (i : ℕ) =>
              (x.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none,
               y.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none)) =
            some (psEx.map (·.1)).sum := by
          have hr : (psEx.map (·.1)).sum = ((List.finRange n).map fun j => (if h : j.1 < n then fAEx j.1 h else 0)).sum := by
            congr 1; simp [psEx, List.map_map]
          rw [hr]
          exact dotLeftSum_map_range
            (fun i => (x.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none,
                       y.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none))
            (fun i => if h : i < n then fAEx i h else 0) n
            (fun i hi => by
              have hs := hAll i hi
              exact ⟨fVXa i hi, hs.2.1, by simp [hi, hs.2.2.1]⟩)
        refine ⟨psEx, psHw, hExLen, hHwLen, hHwProds, by rw [hSumEq]; exact hofD, ?_, ?_⟩
        · intro j hj
          have hSpec := hAll j hj
          simpa [psEx, psHw] using hSpec.2.2.2.2.2.2.2
        · intro tv' kv' isv' htv' hkv' hisv'
          rw [shiftVal_of_noRounding hsh htNoR htNe, htE, Option.some.injEq, Val.int.injEq] at htv'; subst htv'
          rw [shiftVal_of_noRounding hsh hkNoR hkNe, hkE, Option.some.injEq, Val.int.injEq] at hkv'; subst hkv'
          rw [hiE, Option.some.injEq] at hisv'; subst hisv'
          rw [hwRuns.2.1 d hd ty _ hdp tv kv isv hlen, hLeftSum]

theorem rule_shift_familyDot_reduceMsum {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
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
    (hchk : checkReduceMsumDotNested S d k lo hi ty x y = true)
    (hx : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x)
    (hy : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eB unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 y) :
    UniformDotBoundsHolds S.shiftSites ty (hi - lo).toNat eA eB unspecified envS envHw envW M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have hloHi : lo < hi := by
    unfold checkReduceMsumDotNested at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have h1 := hchk.1.1.1.1.1.1.1.1.1.1
    have h2 := hchk.1.1.1.1.1.1.1.1.1.2
    omega
  have h0x := hx 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl hloHi
  exact rule_shift_familyDot_reduceMsum_k hparams hruns hshRuns hwRuns hagS hagH hsh0 hsh hd
    htNoR htNe hkNoR hkNe hiNoR hiNe hiLen hchk ⟨h0x.1, h0x.2.1⟩ (fun _ => True) (fun _ _ => trivial)
    (fun tv kv _ => hx tv kv) hy

/-- Rule: `ShiftDyHolds` for `wgElemOf` under a `.bound k ↦ j` extension with predicate `P kv` on `kArg`. -/
theorem rule_shift_wgCall_dy_inBound_k {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {F : FloatFormat} {e : DyEst}
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    (he0 : (0 : 𝕜) ≤ e.rel.toField ∧ (0 : 𝕜) ≤ e.abs.toField)
    (P : ℤ → Prop)
    (hP : ∀ kv : ℤ, kArg.evalVal (fun v => if v == .bound k then some (.int j) else envHw v) M0 = some (.int kv) → P kv)
    (hbody : ∀ tv kv nv : ℤ, P kv →
      ShiftDyHolds S.shiftSites e unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := EnvShiftAgree.setBound hsh k j
  refine ⟨he0.1, he0.2, fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hkNoR hkNe
  have hnEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hnNoR hnNe
  simp only [shiftVal] at htEq hkEq hnEq
  rw [htEq, hkEq, hnEq] at hvE
  cases htE : tArg.evalVal envH' M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envH' M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      cases hnE : nArg.evalVal envH' M0 with
      | none => simp [htE, hkE, hnE] at hvE
      | some vn =>
        simp only [htE, hkE, hnE, Option.bind_some] at hvE
        cases vt <;> try (simp at hvE)
        cases vk <;> try (simp at hvE)
        cases vn <;> try (simp at hvE)
        rename_i tv kv nv
        have hneS : (Var.wgElemAt d.group d.site d.part tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
        have hneH : (Var.wgElemHwAt d.group d.site d.part tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
        simp only [envS', hneS, Bool.false_eq_true, ↓reduceIte] at hvE
        rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl, hshRuns.2.2.1 d hd tv kv nv] at hvE
        obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv nv (hP kv hkE)).2.2 vE hvE
        refine ⟨ex, hw, vH, ?_, rest⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
          Option.bind_eq_bind, Option.bind_some, envH', hneH, Bool.false_eq_true, ↓reduceIte]
        rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl, (hruns.2.2.2.1 d hd tv kv nv).2]
        exact hhw

/-- Rule: `ShiftDyHolds` for `wgElemOf` under a `.bound k ↦ j` extension of `envS`/`envHw`
(used inside `rule_shift_familyDot_reduceMsum`). -/
theorem rule_shift_wgCall_dy_inBound {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {F : FloatFormat} {e : DyEst}
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    (hbody : ∀ tv kv nv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := EnvShiftAgree.setBound hsh k j
  have h0 := hbody 0 0 0
  refine ⟨h0.1, h0.2.1, fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hkNoR hkNe
  have hnEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hnNoR hnNe
  simp only [shiftVal] at htEq hkEq hnEq
  rw [htEq, hkEq, hnEq] at hvE
  cases htE : tArg.evalVal envH' M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envH' M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      cases hnE : nArg.evalVal envH' M0 with
      | none => simp [htE, hkE, hnE] at hvE
      | some vn =>
        simp only [htE, hkE, hnE, Option.bind_some] at hvE
        cases vt <;> try (simp at hvE)
        cases vk <;> try (simp at hvE)
        cases vn <;> try (simp at hvE)
        rename_i tv kv nv
        have hneS : (Var.wgElemAt d.group d.site d.part tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
        have hneH : (Var.wgElemHwAt d.group d.site d.part tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
        simp only [envS', hneS, Bool.false_eq_true, ↓reduceIte] at hvE
        rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl, hshRuns.2.2.1 d hd tv kv nv] at hvE
        obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv nv).2.2 vE hvE
        refine ⟨ex, hw, vH, ?_, rest⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
          Option.bind_eq_bind, Option.bind_some, envH', hneH, Bool.false_eq_true, ↓reduceIte]
        rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl, (hruns.2.2.2.1 d hd tv kv nv).2]
        exact hhw

/-- Rule: `ShiftDyHolds` for `familyReadOf` under a `.bound k ↦ j` extension of `envS`/`envHw`. -/
theorem rule_shift_familyCall_dy_inBound {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {F : FloatFormat} {e : DyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftDyHolds S.shiftSites e unspecified (envAtIndices envS0 d.depth tv kv d.indices isv) (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := EnvShiftAgree.setBound hsh k j
  have h0 := hbody 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  refine ⟨h0.1, h0.2.1, fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvE
  cases htE : tArg.evalVal envH' M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envH' M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      cases hiE : iArg.indexInts envS' with
      | none => simp [htE, hkE, hiE] at hvE
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hvE
        cases vt <;> try (simp at hvE)
        cases vk <;> try (simp at hvE)
        rename_i tv kv
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envH' = some isv := by rwa [← indexInts_of_shiftAgree hsh' hiNe]
        have hneS : (Var.familyAt d.group d.site d.part tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
        have hneH : (Var.familyHwAt d.group d.site d.part tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
        simp only [envS', hneS, Bool.false_eq_true, ↓reduceIte] at hvE
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
        obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv isv hlen).2.2 vE hvE
        refine ⟨ex, hw, vH, ?_, rest⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH,
          Option.bind_eq_bind, Option.bind_some, envH', hneH, Bool.false_eq_true, ↓reduceIte]
        rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
        exact hhw

/-- Rule: `ShiftDyHolds` for `readOf` under a `.bound k ↦ j` extension of `envS`/`envHw`. -/
theorem rule_shift_readCall_dy_inBound {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {F : FloatFormat} {e : DyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hbody : ∀ tv kv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := EnvShiftAgree.setBound hsh k j
  have h0 := hbody 0 0
  refine ⟨h0.1, h0.2.1, fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app2 (.readOf d.group d.site d.part) tArg kArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq] at hvE
  cases htE : tArg.evalVal envH' M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envH' M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      simp only [htE, hkE, Option.bind_some] at hvE
      cases vt <;> try (simp [Fn2.evalVal] at hvE; done)
      cases vk <;> try (simp [Fn2.evalVal] at hvE; done)
      rename_i tv kv
      have hneS : (Var.readAt d.group d.site d.part tv kv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
      have hneH : (Var.readHwAt d.group d.site d.part tv kv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
      simp only [Fn2.evalVal, envS', hneS, Bool.false_eq_true, ↓reduceIte] at hvE
      rw [hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv] at hvE
      obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv).2.2 vE hvE
      refine ⟨ex, hw, vH, ?_, rest⟩
      simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
        hwVal_eq_evalVal _ _ _ _ hkNoR, hkE,
        Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval,
        envH', hneH, Bool.false_eq_true, ↓reduceIte]
      rw [hagH (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2, hhw]

end ReduceMsumFwd

/-! ## 6. Right-Associated Add Chains & Commuted FMA/Mul Row-Sum Steps -/

/-- Directional `fadd{.ftz}.f32` chain: when `rightAcc = false`, equals `mkAddChain ftz acc ps`
(`(((acc + p0) + p1) + ...)`); when `rightAcc = true`, builds `(p_m + ... (p1 + (p0 + acc)))`. -/
def mkAddChainDir (rightAcc ftz : Bool) : SymTerm → List SymTerm → SymTerm
  | acc, [] => acc
  | acc, p :: ps =>
    let step := if rightAcc then .app2 (.fbin .add { ftz := ftz } .f32) p acc
                else .app2 (.fbin .add { ftz := ftz } .f32) acc p
    mkAddChainDir rightAcc ftz step ps

section RowSumComm

private theorem fp_add_comm (a b : ExtReal ℝ) : FP.add a b = FP.add b a := by
  rcases a with _ | _ | x <;> rcases b with _ | _ | y <;> simp [FP.add, add_comm] <;> rfl

theorem fbin_add_f32_evalVal_comm {env : Var → Option (Val ℝ)} {M0 : Mem ℝ} {ftz : Bool}
    (v1 v2 : Val ℝ) :
    Fn2.evalVal env M0 (.fbin .add { ftz := ftz } .f32) v1 v2 =
    Fn2.evalVal env M0 (.fbin .add { ftz := ftz } .f32) v2 v1 := by
  rw [evalVal_fbin_exact env M0 .add { ftz := ftz } rfl .f32 v1 v2,
      evalVal_fbin_exact env M0 .add { ftz := ftz } rfl .f32 v2 v1,
      exactLanes_scalar _ _ rfl, exactLanes_scalar _ _ rfl]
  cases FP.elem (𝕜 := ℝ) .f32 false v1 <;> cases FP.elem (𝕜 := ℝ) .f32 false v2 <;>
    simp [FP.bin, fp_add_comm]

theorem fbin_add_f32_hwEvalWithInf_comm {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} {ftz : Bool} (v1 v2 : Val ℝ) :
    Fn2.hwEvalWithInf unspecified env M0 (.fbin .add { ftz := ftz } .f32) v1 v2 =
    Fn2.hwEvalWithInf unspecified env M0 (.fbin .add { ftz := ftz } .f32) v2 v1 := by
  have hhw : Fn2.hwEval unspecified env M0 (.fbin .add { ftz := ftz } .f32) v1 v2 =
      Fn2.hwEval unspecified env M0 (.fbin .add { ftz := ftz } .f32) v2 v1 := by
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl]
    cases FP.elem (𝕜 := ℝ) .f32 false v1 <;> cases FP.elem (𝕜 := ℝ) .f32 false v2 <;>
      simp [FP.bin, fp_add_comm]
  have hbey : Fn2.hwBeyond unspecified (.fbin .add { ftz := ftz } .f32) v1 v2 =
      Fn2.hwBeyond unspecified (.fbin .add { ftz := ftz } .f32) v2 v1 := by
    simp only [Fn2.hwBeyond, FTy.packed, FBin.fixed, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind]
    cases hwScalar .f32 { ftz := ftz } v1 with
    | none => cases hwScalar .f32 { ftz := ftz } v2 <;> rfl
    | some a =>
      cases hwScalar .f32 { ftz := ftz } v2 with
      | none => rfl
      | some b =>
        cases a <;> cases b <;> simp [FP.bin, HwFloat.bin, fp_add_comm]
  simp only [Fn2.hwEvalWithInf, hhw, hbey]

private theorem fp_fma_comm (a b c : ExtReal ℝ) : FP.fma a b c = FP.fma b a c := by
  simp only [FP.fma, fp_mul_comm]

theorem ffma_f32_evalVal_comm {ftz : Bool} (v1 v2 v3 : Val ℝ) :
    Fn3.evalVal (.ffma { ftz := ftz } .f32) v1 v2 v3 =
    Fn3.evalVal (.ffma { ftz := ftz } .f32) v2 v1 v3 := by
  rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 v1 v2 v3,
      evalVal_ffma_exact { ftz := ftz } rfl .f32 v2 v1 v3,
      exactLanes_scalar _ _ rfl, exactLanes_scalar _ _ rfl]
  cases FP.elem (𝕜 := ℝ) .f32 false v1 <;> cases FP.elem (𝕜 := ℝ) .f32 false v2 <;>
    cases FP.elem (𝕜 := ℝ) .f32 false v3 <;> simp [fp_fma_comm]

private theorem hwFloat_bin_mul_comm (a b : HwFloat ℝ) :
    HwFloat.bin .mul a b = HwFloat.bin .mul b a := by
  cases a <;> cases b <;> simp [HwFloat.bin, FP.bin, fp_mul_comm]

theorem ffma_f32_hwEvalWithInf_comm {ftz : Bool} (v1 v2 v3 : Val ℝ) :
    Fn3.hwEvalWithInf (.ffma { ftz := ftz } .f32) v1 v2 v3 =
    Fn3.hwEvalWithInf (.ffma { ftz := ftz } .f32) v2 v1 v3 := by
  have hhw : Fn3.hwEval (.ffma { ftz := ftz } .f32) v1 v2 v3 =
      Fn3.hwEval (.ffma { ftz := ftz } .f32) v2 v1 v3 := by
    simp only [Fn3.hwEval, hwLanes_scalar .f32 _ _ rfl]
    cases FP.elem (𝕜 := ℝ) .f32 false v1 <;> cases FP.elem (𝕜 := ℝ) .f32 false v2 <;>
      cases FP.elem (𝕜 := ℝ) .f32 false v3 <;> simp [fp_fma_comm]
  have hbey : Fn3.hwBeyond (.ffma { ftz := ftz } .f32) v1 v2 v3 =
      Fn3.hwBeyond (.ffma { ftz := ftz } .f32) v2 v1 v3 := by
    simp only [Fn3.hwBeyond, FTy.packed, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind]
    cases hwScalar .f32 { ftz := ftz } v1 with
    | none => cases hwScalar .f32 { ftz := ftz } v2 <;> rfl
    | some a =>
      cases hwScalar .f32 { ftz := ftz } v2 with
      | none => rfl
      | some b =>
        cases hwScalar .f32 { ftz := ftz } v3 with
        | none => rfl
        | some c =>
          simp only [Option.bind_some]
          cases a <;> cases b <;> cases c <;> dsimp only <;>
            first | rfl | rw [fp_fma_comm] | rw [hwFloat_bin_mul_comm]
  simp only [Fn3.hwEvalWithInf, hhw, hbey]

private theorem checkAddChainNoMath_always (ftz : Bool) :
    ∀ (ps : List SymTerm) (acc : SymTerm), checkAddChainNoMath ftz acc ps = true
  | [], _ => rfl
  | p :: ps, acc => by
    simp only [checkAddChainNoMath, readsMath, Bool.not_false, Bool.true_and]
    exact checkAddChainNoMath_always ftz ps _

private theorem mkAddChainDir_shiftVal_eq {sites : List Nat} {rightAcc ftz : Bool}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} :
    ∀ (ps : List SymTerm) {a₁ a₂ : SymTerm},
      shiftVal sites unspecified envS envHw M0 a₁ = shiftVal sites unspecified envS envHw M0 a₂ →
      shiftVal sites unspecified envS envHw M0 (mkAddChainDir rightAcc ftz a₁ ps) =
      shiftVal sites unspecified envS envHw M0 (mkAddChain ftz a₂ ps)
  | [], _, _, h => h
  | p :: ps, a₁, a₂, h => by
    apply mkAddChainDir_shiftVal_eq ps
    cases rightAcc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, shiftVal, readExpShift, shiftEvalVal,
        Option.bind_eq_bind]
      simp only [shiftVal] at h; rw [h]
    | true =>
      simp only [↓reduceIte, shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind]
      simp only [shiftVal] at h; rw [h]
      cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites p) <;>
        cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a₂) <;>
        simp [fbin_add_f32_evalVal_comm]

private theorem mkAddChainDir_hwVal_eq {rightAcc ftz : Bool}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} :
    ∀ (ps : List SymTerm) {a₁ a₂ : SymTerm},
      a₁.hwVal unspecified envHw M0 = a₂.hwVal unspecified envHw M0 →
      (mkAddChainDir rightAcc ftz a₁ ps).hwVal unspecified envHw M0 =
      (mkAddChain ftz a₂ ps).hwVal unspecified envHw M0
  | [], _, _, h => h
  | p :: ps, a₁, a₂, h => by
    apply mkAddChainDir_hwVal_eq ps
    cases rightAcc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, SymTerm.hwVal, Option.bind_eq_bind, h]
    | true =>
      simp only [↓reduceIte, SymTerm.hwVal, Option.bind_eq_bind, h]
      cases p.hwVal unspecified envHw M0 <;> cases a₂.hwVal unspecified envHw M0 <;>
        simp [fbin_add_f32_hwEvalWithInf_comm]

private theorem readsMath_ffma_comm {ftz : Bool} {a b c : SymTerm}
    (h : readsMath (.app3 (.ffma { ftz := ftz } .f32) a b c) = false) :
    readsMath (.app3 (.ffma { ftz := ftz } .f32) b a c) = false := by
  cases a with
  | const z =>
    cases b with
    | app1 f _ => cases f with
      | fun1 op _ ty => cases op <;> cases ty <;> simp [readsMath] at h ⊢ <;> exact h
      | _ => rfl
    | _ => rfl
  | app1 f _ =>
    cases b with
    | const z => cases f with
      | fun1 op _ ty => cases op <;> cases ty <;> simp [readsMath] at h ⊢ <;> exact h
      | _ => rfl
    | app1 g _ => cases g <;> simp [readsMath]
    | _ => rfl
  | _ =>
    cases b with
    | app1 g _ => cases g <;> simp [readsMath]
    | _ => rfl

private theorem readsMath_mul_comm {ftz : Bool} {a b : SymTerm}
    (h : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) a b) = false) :
    readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) b a) = false := by
  cases a with
  | const z =>
    cases b with
    | app1 f _ => cases f with
      | fun1 op _ ty => cases op <;> cases ty <;> simp [readsMath] at h ⊢ <;> exact h
      | _ => rfl
    | _ => rfl
  | app1 f _ =>
    cases b with
    | const z => cases f with
      | fun1 op _ ty => cases op <;> cases ty <;> simp [readsMath] at h ⊢ <;> exact h
      | _ => rfl
    | app1 g _ => cases g <;> simp [readsMath]
    | _ => rfl
  | _ =>
    cases b with
    | app1 g _ => cases g <;> simp [readsMath]
    | _ => rfl

/-- Generalized `row_sum` FMA + add-chain step supporting right-associated add chains (`rightAcc = true`)
and commuted FMA operands (`commBase = true`: `ffma(sTerm, acc, p0)`). -/
theorem rule_rowSum_step_fmaChain_gen {sites : List Nat} {rightAcc commBase ftz : Bool}
    {mBound N_max : ℕ} {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm p0 : SymTerm} {ps : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G ρ0 α0 B0 αStep BStep : Dy} {eP : DyEst} {ρ α B : ℝ}
    (hnmFma : readsMath (if commBase then .app3 (.ffma { ftz := ftz } .f32) sTerm acc p0
                         else .app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) = false)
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
        (mkAddChainDir rightAcc ftz
          (if commBase then .app3 (.ffma { ftz := ftz } .f32) sTerm acc p0
           else .app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) ps) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ ex' hw' : ℝ, ∃ vH' : Val ℝ,
        (mkAddChainDir rightAcc ftz
          (if commBase then .app3 (.ffma { ftz := ftz } .f32) sTerm acc p0
           else .app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) ps).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (ex' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (hw' : ExtReal ℝ) ∧
        0 ≤ ex' ∧ ex' ≤ B + BStep.toField ∧
        |hw' - ex'| ≤
          ((1 + ρ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * ex' +
          (α * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + αStep.toField) := by
  have hnmStd : readsMath (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) = false := by
    cases commBase <;> simp at hnmFma
    · exact hnmFma
    · exact readsMath_ffma_comm hnmFma
  have hBaseSh :
      shiftVal sites unspecified envS envHw M0
        (if commBase then .app3 (.ffma { ftz := ftz } .f32) sTerm acc p0
         else .app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) =
      shiftVal sites unspecified envS envHw M0 (.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0) := by
    cases commBase with
    | false => rfl
    | true =>
      simp only [↓reduceIte] at hnmFma ⊢
      simp only [shiftVal, readExpShift_of_readsMath_false hnmFma rfl,
        readExpShift_of_readsMath_false hnmStd rfl, readExpShiftChildren, shiftEvalVal,
        Option.bind_eq_bind]
      cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites sTerm) <;>
        cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites acc) <;>
        cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites p0) <;>
        simp [ffma_f32_evalVal_comm]
  have hBaseHw :
      (if commBase then SymTerm.app3 (.ffma { ftz := ftz } .f32) sTerm acc p0
       else SymTerm.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0).hwVal unspecified envHw M0 =
      (SymTerm.app3 (.ffma { ftz := ftz } .f32) acc sTerm p0).hwVal unspecified envHw M0 := by
    cases commBase with
    | false => rfl
    | true =>
      simp only [↓reduceIte, SymTerm.hwVal, Option.bind_eq_bind]
      cases sTerm.hwVal unspecified envHw M0 <;> cases acc.hwVal unspecified envHw M0 <;>
        cases p0.hwVal unspecified envHw M0 <;> simp [ffma_f32_hwEvalWithInf_comm]
  intro vE' hvE'
  rw [mkAddChainDir_shiftVal_eq ps hBaseSh] at hvE'
  rw [mkAddChainDir_hwVal_eq ps hBaseHw]
  exact rule_rowSum_step_fmaChain hnmStd (checkAddChainNoMath_always ftz ps _) hchk
    hρLo hρHi hαLo hαHi hBLo hBHi hRes hAcc hp0 hps vE' hvE'

/-- Generalized `row_sum` mul + add-chain step supporting right-associated add chains (`rightAcc = true`)
and commuted mul operands (`commBase = true`: `mul(sTerm, acc)`). -/
theorem rule_rowSum_step_mulChain_gen {sites : List Nat} {rightAcc commBase ftz : Bool}
    {mBound N_max : ℕ} {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ps : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G ρ0 α0 B0 αStep BStep : Dy} {eP : DyEst} {ρ α B : ℝ}
    (hnmMul : readsMath (if commBase then .app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc
                         else .app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = false)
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
        (mkAddChainDir rightAcc ftz
          (if commBase then .app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc
           else .app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) ps) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ ex' hw' : ℝ, ∃ vH' : Val ℝ,
        (mkAddChainDir rightAcc ftz
          (if commBase then .app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc
           else .app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) ps).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (ex' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (hw' : ExtReal ℝ) ∧
        0 ≤ ex' ∧ ex' ≤ B + BStep.toField ∧
        |hw' - ex'| ≤
          ((1 + ρ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * ex' +
          (α * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + αStep.toField) := by
  have hnmStd : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) = false := by
    cases commBase <;> simp at hnmMul
    · exact hnmMul
    · exact readsMath_mul_comm hnmMul
  have hBaseSh :
      shiftVal sites unspecified envS envHw M0
        (if commBase then .app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc
         else .app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) =
      shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm) := by
    cases commBase with
    | false => rfl
    | true =>
      simp only [↓reduceIte] at hnmMul ⊢
      simp only [shiftVal, readExpShift_of_readsMath_false hnmMul rfl,
        readExpShift_of_readsMath_false hnmStd rfl, readExpShiftChildren, shiftEvalVal,
        Option.bind_eq_bind]
      cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites sTerm) <;>
        cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites acc) <;>
        simp [fbin_mul_f32_evalVal_comm]
  have hBaseHw :
      (if commBase then SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc
       else SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm).hwVal unspecified envHw M0 =
      (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm).hwVal unspecified envHw M0 := by
    cases commBase with
    | false => rfl
    | true =>
      simp only [↓reduceIte, SymTerm.hwVal, Option.bind_eq_bind]
      cases sTerm.hwVal unspecified envHw M0 <;> cases acc.hwVal unspecified envHw M0 <;>
        simp [fbin_mul_f32_hwEvalWithInf_comm]
  intro vE' hvE'
  rw [mkAddChainDir_shiftVal_eq ps hBaseSh] at hvE'
  rw [mkAddChainDir_hwVal_eq ps hBaseHw]
  exact rule_rowSum_step_mulChain hnmStd (checkAddChainNoMath_always ftz ps _) hchk
    hρLo hρHi hαLo hαHi hBLo hBHi hRes hAcc hps vE' hvE'

end RowSumComm

/-! ## 7. Unguarded `mScaled` (`mul(c, ASS(m))`) for Non-Causal Forward Attention -/

section UnguardedMScaled

private theorem fp_mul_bot_pos (c : ℝ) (hc : 0 < c) :
    FP.mul (⊥ : ExtReal ℝ) (c : ExtReal ℝ) = some (⊥ : ExtReal ℝ) := by
  have hne : c ≠ 0 := ne_of_gt hc
  simp [FP.mul, hc, hne, FP.inf]

/-- Unguarded `mScaled = mul(cTerm, ASS@s(mInner))` (or commuted) when `Check_inf = false`
(non-causal FA-3 `FlashAttnFwdSm90`): proves finite `ShiftDyHolds` conditioned on finite `mInner`,
`-∞` propagation when `mInner = -∞` and `c > 0`, exact value `xm * c`, and `mInner.hwVal` existence. -/
theorem rule_shift_unguardedMul {sites : List Nat} {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {s : Nat} {comm : Bool} {mInner cTerm : SymTerm} {eC eMS : DyEst}
    (hs : sites.contains s = true)
    (hm : MaxHwOk ftz mBound unspecified envHw M0 mInner)
    (hC : ShiftDyHolds sites eC unspecified envS envHw M0 .fp32 cTerm)
    (hnmMul : readsMath (if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app1 (.assumed s) mInner)
                         else .app2 (.fbin .mul { ftz := ftz } .f32) (.app1 (.assumed s) mInner) cTerm) = false)
    (hChkMul : checkFbinArith .fp32 .mul ftz false
      (if comm then eC else ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩)
      (if comm then ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩ else eC) eMS = true) :
    let mScaled := if comm then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm (.app1 (.assumed s) mInner)
                   else .app2 (.fbin .mul { ftz := ftz } .f32) (.app1 (.assumed s) mInner) cTerm
    (∀ vM (xm : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (xm : ExtReal ℝ) →
      ShiftDyHolds sites eMS unspecified envS envHw M0 .fp32 mScaled) ∧
    (∀ vM, mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some ⊥ →
      ∀ vC (c : ℝ), 0 < c → shiftVal sites unspecified envS envHw M0 cTerm = some vC →
        FP.ofVal .fp32 vC = some (c : ExtReal ℝ) →
        ∀ vMS, shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
          FP.ofVal .fp32 vMS = some ⊥) ∧
    (∀ vM (xm : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (xm : ExtReal ℝ) →
      ∀ vC (c : ℝ), shiftVal sites unspecified envS envHw M0 cTerm = some vC →
        FP.ofVal .fp32 vC = some (c : ExtReal ℝ) →
        ∀ vMS, shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
          FP.ofVal .fp32 vMS = some ((xm * c : ℝ) : ExtReal ℝ)) ∧
    (∀ (vS vMS : Val ℝ), vS = vS → shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
      ∃ vM, mInner.hwVal unspecified envHw M0 = some vM) ∧
    MaxHwOk ftz mBound unspecified envHw M0 mInner := by
  intro mScaled
  have hShM : shiftVal sites unspecified envS envHw M0 (.app1 (.assumed s) mInner) =
      mInner.hwVal unspecified envHw M0 := by
    simp only [shiftVal, readExpShift_assumed_mem hs, shiftEvalVal, hs, ↓reduceIte]
  have hHwM : (SymTerm.app1 (.assumed s) mInner).hwVal unspecified envHw M0 =
      mInner.hwVal unspecified envHw M0 := by
    simp only [SymTerm.hwVal, Option.bind_eq_bind]
    cases h : mInner.hwVal unspecified envHw M0 with
    | none => rfl
    | some v => simp [Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal, Fn1.isData, Fn1.eval]
  refine ⟨?_, ?_, ?_, ?_, hm⟩
  · intro vM xm hvM hofM
    obtain ⟨xM, hofM2, hokM⟩ := hm vM hvM
    rw [hofM, Option.some.injEq] at hofM2; subst hofM2
    rcases hokM with hbot | ⟨r, hrEq, hle, _⟩
    · cases hbot
    · have hr : r = xm := WithTop.coe_inj.mp (WithBot.coe_inj.mp hrEq.symm)
      rw [hr] at hle
      have hMFin : ShiftDyHolds sites ⟨Dy.zero, Dy.zero, (Dy.ofInt mBound).neg, Dy.ofInt mBound⟩
          unspecified envS envHw M0 .fp32 (.app1 (.assumed s) mInner) := by
        refine ⟨by simp, by simp, fun vE hvE => ?_⟩
        rw [hShM, hvM, Option.some.injEq] at hvE; subst hvE
        obtain ⟨hL, hR⟩ := abs_le.mp hle
        exact ⟨xm, xm, vM, by rw [hHwM, hvM], hofM, hofM,
          by simpa [Dy.toField_neg, Dy.toField_ofInt] using hL,
          by simpa [Dy.toField_ofInt] using hR, by simp⟩
      cases comm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mScaled] at hnmMul hChkMul ⊢
        exact rule_shift_fbinArith rfl rfl rfl hnmMul (fun h => by cases h) hChkMul hMFin hC
      | true =>
        simp only [↓reduceIte, mScaled] at hnmMul hChkMul ⊢
        exact rule_shift_fbinArith rfl rfl rfl hnmMul (fun h => by cases h) hChkMul hC hMFin
  · intro vM hvM hofM vC c hcPos hvC hofC vMS hvMS
    cases comm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mScaled] at hnmMul hvMS
      obtain ⟨v1, v2, hv1, hv2, hf⟩ := shiftVal_app2_some hnmMul hvMS
      rw [hShM, hvM, Option.some.injEq] at hv1; subst hv1
      rw [hvC, Option.some.injEq] at hv2; subst hv2
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vM vC, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofM, elem_of_ofVal (ty := .f32) rfl hofC,
        Option.bind_some, Option.bind_some] at hf
      simp only [FP.bin, fp_mul_bot_pos c hcPos, Option.map_some, Option.some.injEq] at hf; subst hf
      simp [FTy.fmt, FP.ofVal]
    | true =>
      simp only [↓reduceIte, mScaled] at hnmMul hvMS
      obtain ⟨v1, v2, hv1, hv2, hf⟩ := shiftVal_app2_some hnmMul hvMS
      rw [hvC, Option.some.injEq] at hv1; subst hv1
      rw [hShM, hvM, Option.some.injEq] at hv2; subst hv2
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC vM, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofC, elem_of_ofVal (ty := .f32) rfl hofM,
        Option.bind_some, Option.bind_some] at hf
      simp only [FP.bin, fp_mul_comm, fp_mul_bot_pos c hcPos, Option.map_some, Option.some.injEq] at hf; subst hf
      simp [FTy.fmt, FP.ofVal]
  · intro vM xm hvM hofM vC c hvC hofC vMS hvMS
    cases comm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mScaled] at hnmMul hvMS
      obtain ⟨v1, v2, hv1, hv2, hf⟩ := shiftVal_app2_some hnmMul hvMS
      rw [hShM, hvM, Option.some.injEq] at hv1; subst hv1
      rw [hvC, Option.some.injEq] at hv2; subst hv2
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vM vC, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofM, elem_of_ofVal (ty := .f32) rfl hofC,
        Option.bind_some, Option.bind_some] at hf
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
      simp [FTy.fmt, FP.ofVal]
    | true =>
      simp only [↓reduceIte, mScaled] at hnmMul hvMS
      obtain ⟨v1, v2, hv1, hv2, hf⟩ := shiftVal_app2_some hnmMul hvMS
      rw [hvC, Option.some.injEq] at hv1; subst hv1
      rw [hShM, hvM, Option.some.injEq] at hv2; subst hv2
      rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vC vM, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofC, elem_of_ofVal (ty := .f32) rfl hofM,
        Option.bind_some, Option.bind_some] at hf
      simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
      simp [FTy.fmt, FP.ofVal, mul_comm]
  · intro _ vMS _ hvMS
    cases comm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mScaled] at hnmMul hvMS
      obtain ⟨v1, _, hv1, _, _⟩ := shiftVal_app2_some hnmMul hvMS
      rw [hShM] at hv1; exact ⟨v1, hv1⟩
    | true =>
      simp only [↓reduceIte, mScaled] at hnmMul hvMS
      obtain ⟨_, v2, _, hv2, _⟩ := shiftVal_app2_some hnmMul hvMS
      rw [hShM] at hv2; exact ⟨v2, hv2⟩

/-- Unified `sub(mul(S, c), mScaled)` / `sub(mul(c, S), mScaled)` rule for unguarded `mScaled`
(`Check_inf = false`): if `mInner = -∞`, then `S = -∞` by `hDom`, so `sub(-∞, -∞) = none`
(vacuously holds); if `mInner` is finite, delegates directly to `rule_shift_sub_maxDom(_comm)`. -/
theorem rule_shift_sub_maxDom_unguarded {sites : List Nat} {ftz commMul : Bool} {mBound : ℕ}
    (hm : mBound ≤ 2 ^ 24)
    {unspecified : Unspecified ℝ} {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {S_term mInner cTerm mScaled : SymTerm} {ieS out : InfDyEst} {eC eMul eMS eSub : DyEst}
    (hnmSub : readsMath (.app2 (.fbin .sub { ftz := ftz } .f32)
      (if commMul then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term
       else .app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm) mScaled) = false)
    (hnmMul : readsMath (if commMul then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term
                         else .app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm) = false)
    (hchk : checkSubMaxDom ftz mBound ieS eC eMul eMS eSub out = true)
    (hDom : MaxDomHolds ftz mBound unspecified envHw M0 S_term mInner)
    (hS : ShiftInfHolds sites ieS unspecified envS envHw M0 .fp32 S_term)
    (hC : ShiftDyHolds sites eC unspecified envS envHw M0 .fp32 cTerm)
    (hMSFin : ∀ vM (xm : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (xm : ExtReal ℝ) →
      ShiftDyHolds sites eMS unspecified envS envHw M0 .fp32 mScaled)
    (hMSNeg : ∀ vM, mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some ⊥ →
      ∀ vC (c : ℝ), 0 < c → shiftVal sites unspecified envS envHw M0 cTerm = some vC →
        FP.ofVal .fp32 vC = some (c : ExtReal ℝ) →
        ∀ vMS, shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
          FP.ofVal .fp32 vMS = some ⊥)
    (hMSVal : ∀ vM (xm : ℝ), mInner.hwVal unspecified envHw M0 = some vM →
      FP.ofVal .fp32 vM = some (xm : ExtReal ℝ) →
      ∀ vC (c : ℝ), shiftVal sites unspecified envS envHw M0 cTerm = some vC →
        FP.ofVal .fp32 vC = some (c : ExtReal ℝ) →
        ∀ vMS, shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
          FP.ofVal .fp32 vMS = some ((xm * c : ℝ) : ExtReal ℝ))
    (hmSome : ∀ vS vMS, S_term.hwVal unspecified envHw M0 = some vS →
      shiftVal sites unspecified envS envHw M0 mScaled = some vMS →
      ∃ vM, mInner.hwVal unspecified envHw M0 = some vM)
    (hmOk : MaxHwOk ftz mBound unspecified envHw M0 mInner) :
    ShiftInfHolds sites out unspecified envS envHw M0 .fp32
      (.app2 (.fbin .sub { ftz := ftz } .f32)
        (if commMul then .app2 (.fbin .mul { ftz := ftz } .f32) cTerm S_term
         else .app2 (.fbin .mul { ftz := ftz } .f32) S_term cTerm) mScaled) := by
  have hchk' := hchk
  simp only [checkSubMaxDom, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hNoPosS, _⟩, hOutNn⟩, _⟩, hCLoMin⟩, _⟩, _⟩, _⟩, _⟩ := hchk'
  have hOutNn' : ∀ e, out.fin = some e → (0 : ℝ) ≤ e.rel.toField ∧ (0 : ℝ) ≤ e.abs.toField := by
    intro e he
    simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hOutNn
    exact ⟨Dy.nonneg_sound hOutNn.1, Dy.nonneg_sound hOutNn.2⟩
  refine ⟨hOutNn', fun vE hvE => ?_⟩
  obtain ⟨vMul, vMS, hvMul, hvMS, hfSub⟩ := shiftVal_app2_some hnmSub hvE
  have hExtract : ∃ vS vC, shiftVal sites unspecified envS envHw M0 S_term = some vS ∧
      shiftVal sites unspecified envS envHw M0 cTerm = some vC ∧
      Fn2.evalVal envS M0 (.fbin .mul { ftz := ftz } .f32) vS vC = some vMul := by
    cases commMul with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hnmMul hvMul
      exact shiftVal_app2_some hnmMul hvMul
    | true =>
      simp only [↓reduceIte] at hnmMul hvMul
      obtain ⟨vC, vS, hvC, hvS, hf⟩ := shiftVal_app2_some hnmMul hvMul
      rw [fbin_mul_f32_evalVal_comm] at hf
      exact ⟨vS, vC, hvS, hvC, hf⟩
  obtain ⟨vS, vC, hvS, hvC, hfMul⟩ := hExtract
  obtain ⟨c, _, _, _, hofCE, _, hcLo, _, _⟩ := hC.2.2 vC hvC
  have hCLoMin' : (2 : ℝ) ^ (-126 : ℤ) ≤ eC.lo.toField := by
    simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hCLoMin
  have hcPos : 0 < c := lt_of_lt_of_le (zpow_pos (by norm_num) _) (hCLoMin'.trans hcLo)
  obtain ⟨vSH, hsHw, hScase⟩ := hS.2 vS hvS
  obtain ⟨vM, hvM⟩ := hmSome vSH vMS hsHw hvMS
  obtain ⟨xM, hofM, hokM⟩ := hmOk vM hvM
  rcases hokM with rfl | ⟨xm, rfl, _, _⟩
  · -- `mInner.hwVal = -∞`: `mScaled = -∞` and `S = -∞` (by `hDom`), so `sub(-∞, -∞) = none`, contradiction!
    have hMSBot : FP.ofVal .fp32 vMS = some ⊥ := hMSNeg vM hvM hofM vC c hcPos hvC hofCE vMS hvMS
    have hSBot : FP.ofVal .fp32 vS = some ⊥ := by
      rcases hScase with ⟨_, hofSE, _⟩ | ⟨hPosS, _, _⟩ | ⟨_, _, _, xSH, _, hofSH, _, _, _⟩
      · exact hofSE
      · simp [hPosS] at hNoPosS
      · obtain ⟨xS', xM', hofS', hofM', _, hle⟩ := hDom.2 vSH vM hsHw hvM
        rw [hofSH, Option.some.injEq] at hofS'; subst hofS'
        rw [hofM, Option.some.injEq] at hofM'; subst hofM'
        rw [phiExt_coe] at hle
        exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 vS vC, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hSBot, elem_of_ofVal (ty := .f32) rfl hofCE,
      Option.bind_some, Option.bind_some] at hfMul
    simp only [FP.bin, fp_mul_bot_pos c hcPos, Option.map_some, Option.some.injEq] at hfMul; subst hfMul
    have hMulBot : FP.ofVal .fp32 (Val.num FTy.f32.fmt ⊥) = some (⊥ : ExtReal ℝ) := by
      simp [FTy.fmt, FP.ofVal]
    rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 (Val.num FTy.f32.fmt ⊥) vMS,
      exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hMulBot, elem_of_ofVal (ty := .f32) rfl hMSBot,
      Option.bind_some, Option.bind_some] at hfSub
    simp [FP.bin, FP.sub, FP.neg, FP.add] at hfSub
  · -- `mInner.hwVal = xm` (finite): delegate directly to `rule_shift_sub_maxDom(_comm)`!
    have hMS := hMSFin vM xm hvM hofM
    cases commMul with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hnmSub hnmMul hvE ⊢
      exact (rule_shift_sub_maxDom hm hnmSub hnmMul hchk hDom hS hC hMS hMSVal hmSome).2 vE hvE
    | true =>
      simp only [↓reduceIte] at hnmSub hnmMul hvE ⊢
      exact (rule_shift_sub_maxDom_comm hm hnmSub hnmMul hchk hDom hS hC hMS hMSVal hmSome).2 vE hvE

end UnguardedMScaled

/-! ## 8. Butterfly `substTid` Factoring for `MaxHwOk` -/

section ButterflyMaxSubst

/-- `MaxHwOk` is invariant under thread-id substitution `substTid σ base` whenever `base` is
`SubstTidSafe` and holds in `envSetTidVal envHw (σ.hwVal ...)` (collapses warp-butterfly copies). -/
theorem rule_maxHwOk_substTid {ftz : Bool} {mBound : ℕ}
    {unspecified : Unspecified ℝ} {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {σ base : SymTerm}
    (hsafe : SubstTidSafe base)
    (hbase : MaxHwOk ftz mBound unspecified (envSetTidVal envHw (σ.hwVal unspecified envHw M0)) M0 base) :
    MaxHwOk ftz mBound unspecified envHw M0 (substTid σ base) := by
  intro vH hvH
  rw [hwVal_substTid_val rfl base hsafe] at hvH
  exact hbase vH hvH

end ButterflyMaxSubst

/-! ## 9. Non-Unrolled Hardware Dot Bound for `.reduce .msum` over `wgElemOf` -/

section ReduceMsumHw

def checkCvtWgFactor (ty : FTy) (wg : ReadDefSummary) (t : SymTerm) : Bool :=
  match t with
  | .app1 (.cvtData none m (.flt .f32) (.flt st) .w32 sw) (.app3 (.wgElemOf g s p) a b c) =>
    (m == {}) && st == ty && sw == ty.width && g == wg.group && s == wg.site && p == wg.part &&
    !SymTerm.hasReduce a && !SymTerm.hasReduce b && !SymTerm.hasReduce c
  | _ => false

/-- Decidable check that `d.body` is a `.reduce .msum` dot product whose widened factors are
`cvt.f32.{bf16,f16}(wgElemOf wgA ...)` and `cvt.f32.{bf16,f16}(wgElemOf wgB ...)` with
binder-free index expressions (so `SymTerm.replace` preserves the outer `cvtData(wgElemOf)` shape). -/
def checkReduceMsumHwWg (d : ReadDefSummary) (k : Nat) (lo hi : ℤ) (ty : FTy)
    (wgA wgB : ReadDefSummary) (x y : SymTerm) : Bool :=
  decide (lo < hi) &&
  (ty == .f16 || ty == .bf16) &&
  d.indices.all isLocalVar &&
  symTermEq d.body (.app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y)) &&
  (widenedElem? x == some ty) &&
  (widenedElem? y == some ty) &&
  checkCvtWgFactor ty wgA x &&
  checkCvtWgFactor ty wgB y

private theorem hwBound_replace_cvtWg {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {wg : ReadDefSummary} (hwg : wg ∈ S.wgDefs) {ty : FTy} (hty : ty = .f16 ∨ ty = .bf16)
    {Bw BOut : Dy} (hFit : checkHwFitBound .fp32 false Bw BOut = true)
    (hBOut0 : (0 : ℝ) ≤ BOut.toField)
    (hWg : ∀ tv kv nv : ℤ, HwBoundHolds Bw unspecified (envAtElem env0 wg.depth tv kv nv) M0 ty.fmt wg.body)
    {t : SymTerm} (hfac : checkCvtWgFactor ty wg t = true)
    (f : Var → Option SymTerm) :
    HwBoundHolds BOut unspecified envHw M0 .fp32 (t.replace f) := by
  cases t with
  | app1 f1 sub =>
    cases f1 with
    | cvtData ir m dt st dw sw =>
      cases ir <;> try (simp [checkCvtWgFactor] at hfac)
      cases dt <;> try (simp [checkCvtWgFactor] at hfac)
      rename_i dtF; cases dtF <;> try (simp [checkCvtWgFactor] at hfac)
      cases st <;> try (simp [checkCvtWgFactor] at hfac)
      rename_i stF; cases dw <;> try (simp [checkCvtWgFactor] at hfac)
      cases sub with
      | app3 f3 a b c =>
        cases f3 with
        | wgElemOf g s pr =>
          simp only [checkCvtWgFactor, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfac
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hst⟩, hsw⟩, hg⟩, hs⟩, hp⟩, ha⟩, hb⟩, hc⟩ := hfac
          rw [hm, hst, hsw, hg, hs, hp]
          have hnoRed : SymTerm.hasReduce
              (.app1 (.cvtData none {} (.flt .f32) (.flt ty) .w32 ty.width)
                (.app3 (.wgElemOf wg.group wg.site wg.part) a b c)) = false := by
            simp [SymTerm.hasReduce, ha, hb, hc]
          have hnoRed3 : SymTerm.hasReduce (.app3 (.wgElemOf wg.group wg.site wg.part) a b c) = false := by
            simp [SymTerm.hasReduce, ha, hb, hc]
          rw [SymTerm.replace_eq_of_not_hasReduce hnoRed]
          dsimp only
          rw [SymTerm.replace_eq_of_not_hasReduce hnoRed3]
          dsimp only
          set a' := a.replace f; set b' := b.replace f; set c' := c.replace f
          by_cases hU : a' = .unknown ∨ b' = .unknown ∨ c' = .unknown
          · have hmk3 : SymTerm.mk3 (.wgElemOf wg.group wg.site wg.part) a' b' c' = .unknown := by
              unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
            rw [hmk3]
            have hmk1 : SymTerm.mk1 (.cvtData none {} (.flt .f32) (.flt ty) .w32 ty.width) .unknown = .unknown := rfl
            rw [hmk1]
            exact ⟨hBOut0, fun _ hv => by simp [SymTerm.hwVal] at hv⟩
          · push_neg at hU
            obtain ⟨hna, hnb, hnc⟩ := hU
            have hmk3 : SymTerm.mk3 (.wgElemOf wg.group wg.site wg.part) a' b' c' =
                .app3 (.wgElemOf wg.group wg.site wg.part) a' b' c' := by
              unfold SymTerm.mk3
              split <;> simp_all [Fn3.eval, Fn3.isData]
            rw [hmk3]
            have hmk1 : SymTerm.mk1 (.cvtData none {} (.flt .f32) (.flt ty) .w32 ty.width)
                (.app3 (.wgElemOf wg.group wg.site wg.part) a' b' c') =
                .app1 (.cvtData none {} (.flt .f32) (.flt ty) .w32 ty.width)
                  (.app3 (.wgElemOf wg.group wg.site wg.part) a' b' c') := rfl
            rw [hmk1]
            have hBw0 : (0 : ℝ) ≤ Bw.toField := by
              simp only [checkHwFitBound, Bool.and_eq_true] at hFit
              exact Dy.nonneg_sound hFit.1.1
            have hsrcP : ty.packed = false := by rcases hty with rfl | rfl <;> rfl
            exact rule_hw_cvtFloat (dst := .f32) (src := ty) rfl hsrcP (Or.inl rfl) hFit
              (rule_hw_wgCall hruns hag hwg hBw0 hWg)
        | _ => simp [checkCvtWgFactor] at hfac
      | _ => simp [checkCvtWgFactor] at hfac
    | _ => simp [checkCvtWgFactor] at hfac
  | _ => simp [checkCvtWgFactor] at hfac

/-- Non-unrolled `HwDotBoundHolds` rule for `.reduce .msum` dot products over `wgElemOf` factors:
discharges `HwDotBoundHolds` directly from `wg_hw_*_holds` without emitting `dot_ps_*` or reducing
`SymTerm.replace` in the kernel. -/
theorem rule_hw_familyDot_reduceMsum_wg {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified env0 M0) (hag : EnvGlobalAgree env0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {k : Nat} {lo hi : ℤ} {ty : FTy} {x y : SymTerm}
    {wgA wgB : ReadDefSummary} (hwgA : wgA ∈ S.wgDefs) (hwgB : wgB ∈ S.wgDefs)
    {BwA BwB BA BB : Dy}
    (hBA0 : (0 : ℝ) ≤ BA.toField) (hBB0 : (0 : ℝ) ≤ BB.toField)
    {tArg kArg iArg : SymTerm} (hiLen : idxTermLen iArg = some d.indices.length)
    (hchk : checkReduceMsumHwWg d k lo hi ty wgA wgB x y = true)
    (hFitA : checkHwFitBound .fp32 false BwA BA = true)
    (hFitB : checkHwFitBound .fp32 false BwB BB = true)
    (hA : ∀ tv kv nv : ℤ, HwBoundHolds BwA unspecified (envAtElem env0 wgA.depth tv kv nv) M0 ty.fmt wgA.body)
    (hB : ∀ tv kv nv : ℤ, HwBoundHolds BwB unspecified (envAtElem env0 wgB.depth tv kv nv) M0 ty.fmt wgB.body) :
    HwDotBoundHolds ty (hi - lo).toNat BA BB unspecified envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  unfold checkReduceMsumHwWg at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨_, htyOr⟩, hloc⟩, hbodyEq⟩, hwx⟩, hwy⟩, hfacX⟩, hfacY⟩ := hchk
  have hbody : d.body = .app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y) :=
    symTermEq_eq hbodyEq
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
  refine rule_hw_familyDot_uniform hruns hag hd htyOr hdp hBA0 hBB0 hiLen fun tv kv isv _ p hp => ?_
  rw [List.mem_map] at hp
  obtain ⟨i, _, rfl⟩ := hp
  have hagI : EnvGlobalAgree env0 (envAtIndices env0 d.depth tv kv d.indices isv) :=
    (EnvGlobalAgree.refl env0).envAtIndices d.depth tv kv hloc isv
  exact ⟨hwBound_replace_cvtWg hruns hagI hwgA htyOr hFitA hBA0 hA hfacX _,
         hwBound_replace_cvtWg hruns hagI hwgB htyOr hFitB hBB0 hB hfacY _⟩

end ReduceMsumHw

/-! ## 10. Commuted Average Normalization / Multiply & Post-MMA Rescale (`IntraWGOverlap`) -/

section CommutedAvgAndPostRescale

private theorem readsMath_mul_f32_comm {ftz : Bool} {a b : SymTerm}
    (h : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) a b) = false) :
    readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) b a) = false := by
  cases a with
  | const c =>
    cases b with
    | app1 f x =>
      cases f with
      | fun1 op m t => cases op <;> cases t <;> simp [readsMath] at h ⊢ <;> exact h
      | _ => rfl
    | _ => rfl
  | app1 f x =>
    cases b with
    | const c =>
      cases f with
      | fun1 op m t => cases op <;> cases t <;> simp [readsMath] at h ⊢ <;> exact h
      | _ => rfl
    | app1 g y => cases g <;> simp [readsMath]
    | _ => rfl
  | _ =>
    cases b with
    | app1 g y => cases g <;> simp [readsMath]
    | _ => rfl

/-- Exact `shiftVal` commutativity for scalar `fbin .mul { ftz } .f32` when `readsMath = false`. -/
theorem shiftVal_mul_f32_comm {sites : List Nat} {ftz : Bool} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {a b : SymTerm}
    (hnm : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) a b) = false) :
    shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) a b) =
    shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .mul { ftz := ftz } .f32) b a) := by
  have hnm' := readsMath_mul_f32_comm hnm
  simp only [shiftVal, readExpShift_of_readsMath_false hnm rfl,
    readExpShift_of_readsMath_false hnm' rfl, readExpShiftChildren, shiftEvalVal,
    Option.bind_eq_bind]
  cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a) <;>
    cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites b) <;>
    simp [fbin_mul_f32_evalVal_comm]

/-- Hardware `hwVal` commutativity for scalar `fbin .mul { ftz } .f32`. -/
theorem hwVal_mul_f32_comm {ftz : Bool} {unspecified : Unspecified ℝ}
    {envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {a b : SymTerm} :
    (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) a b).hwVal unspecified envHw M0 =
    (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) b a).hwVal unspecified envHw M0 := by
  simp only [SymTerm.hwVal, Option.bind_eq_bind]
  cases a.hwVal unspecified envHw M0 <;> cases b.hwVal unspecified envHw M0 <;>
    simp [fbin_mul_f32_hwEvalWithInf_comm]

/-- Decidable check that `weightSumVal` returns `none` on scalar/rescale terms (no `mmaAcc`/`mul`/`carried`/`assumed`/`const 0`). -/
def noWeightSum : SymTerm → Bool
  | .app1 (.assumed _) a => noWeightSum a
  | .app2 .mmaAcc _ _ => false
  | .app2 (.fbin .mul _ .f32) _ _ => false
  | .app3 .selp _ a b => noWeightSum a && noWeightSum b
  | .app2 (.carried _ _ _) _ _ => false
  | .const 0 => false
  | _ => true

theorem weightSumVal_eq_none_of_noWeightSum {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ} :
    ∀ {t : SymTerm}, noWeightSum t = true →
      weightSumVal sites unspecified envS envHw envW M0 t = none
  | .var _, _ => rfl
  | .unknown, _ => rfl
  | .const c, h => by
    cases c with
    | ofNat n =>
      cases n with
      | zero => simp [noWeightSum] at h
      | succ k => rfl
    | negSucc k => rfl
  | .app1 f a, h => by
    cases f with
    | assumed _ =>
      simp only [noWeightSum] at h
      simpa only [weightSumVal] using weightSumVal_eq_none_of_noWeightSum h
    | _ => rfl
  | .app2 f a b, h => by
    cases f with
    | mmaAcc => simp [noWeightSum] at h
    | carried _ _ _ => simp [noWeightSum] at h
    | fbin op m ty =>
      cases op <;> cases ty <;> simp [noWeightSum, weightSumVal] at h ⊢
    | _ => rfl
  | .app3 f c a b, h => by
    cases f with
    | selp =>
      simp only [noWeightSum, Bool.and_eq_true] at h
      simp only [weightSumVal, Option.bind_eq_bind]
      cases shiftVal sites unspecified envS envHw M0 c with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        split_ifs
        · exact weightSumVal_eq_none_of_noWeightSum h.1
        · exact weightSumVal_eq_none_of_noWeightSum h.2
    | _ => rfl

theorem weightSumVal_mul_f32_comm {sites : List Nat} {ftz : Bool} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ} {o s : SymTerm}
    (hs : noWeightSum s = true) :
    weightSumVal sites unspecified envS envHw envW M0 (.app2 (.fbin .mul { ftz := ftz } .f32) s o) =
    weightSumVal sites unspecified envS envHw envW M0 (.app2 (.fbin .mul { ftz := ftz } .f32) o s) := by
  have hnone := weightSumVal_eq_none_of_noWeightSum (sites := sites) (unspecified := unspecified)
    (envS := envS) (envHw := envHw) (envW := envW) (M0 := M0) hs
  simp only [weightSumVal, hnone, Option.bind_eq_bind]
  cases weightSumVal sites unspecified envS envHw envW M0 o with
  | none => rfl
  | some wo =>
    cases shiftVal sites unspecified envS envHw M0 s with
    | none => simp
    | some vs =>
      simp only [Option.bind_some]
      congr 1; funext a
      cases a.toReal? <;> simp [mul_comm]

/-- Commuted variant of `rule_shift_avgNormalize` for `ASS@sA(mul(ik.term ftz L, o))` (e.g. FA-3 `FlashAttnFwdSm90`). -/
theorem rule_shift_avgNormalize_comm {S : KernelNumericsSummary} {ftz : Bool}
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
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) (ik.term ftz (.app1 (.assumed sL) xL)) o) = false)
    (hnmRcp : readsMath (.app1 (.fun1 .rcp { ftz := ftz, approx := true } .f32) (.app1 (.assumed sL) xL)) = false)
    {κ lam V τ Lm : Dy} {eL outDy : DyEst} {outMag : MagDyEst}
    (hchk : checkAvgNormalize cL κ lam V τ eL outDy outMag = true)
    (ho : AvgHolds S.shiftSites κ lam V τ Lm unspecified envS envHw envW0 M0 o)
    (hL : ShiftDyHolds S.shiftSites eL unspecified envS envHw M0 .fp32 (.app1 (.assumed sL) xL)) :
    ShiftDyHolds S.shiftSites outDy unspecified envS envHw M0 .fp32
      (.app1 (.assumed sA) (.app2 (.fbin .mul { ftz := ftz } .f32) (ik.term ftz (.app1 (.assumed sL) xL)) o)) ∧
    ShiftMagHolds S.shiftSites outMag unspecified envS envHw M0 .fp32
      (.app1 (.assumed sA) (.app2 (.fbin .mul { ftz := ftz } .f32) (ik.term ftz (.app1 (.assumed sL) xL)) o)) := by
  have hnm' := readsMath_mul_f32_comm hnmMul
  obtain ⟨hDy, hMag⟩ := rule_shift_avgNormalize hisa hZ hAvgS hagS hagH hsh hth hsANotShift hmemAvg hmemZ
    hnm' hnmRcp hchk ho hL
  have hShEq :
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app1 (.assumed sA) (.app2 (.fbin .mul { ftz := ftz } .f32) (ik.term ftz (.app1 (.assumed sL) xL)) o)) =
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app1 (.assumed sA) (.app2 (.fbin .mul { ftz := ftz } .f32) o (ik.term ftz (.app1 (.assumed sL) xL)))) := by
    simp only [shiftVal, readExpShift_assumed_notMem hsANotShift, shiftEvalVal, hsANotShift,
      Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
    exact shiftVal_mul_f32_comm hnmMul
  have hHwEq :
      (SymTerm.app1 (.assumed sA) (.app2 (.fbin .mul { ftz := ftz } .f32) (ik.term ftz (.app1 (.assumed sL) xL)) o)).hwVal
        unspecified envHw M0 =
      (SymTerm.app1 (.assumed sA) (.app2 (.fbin .mul { ftz := ftz } .f32) o (ik.term ftz (.app1 (.assumed sL) xL)))).hwVal
        unspecified envHw M0 := by
    rw [SymTerm.hwVal, SymTerm.hwVal, hwVal_mul_f32_comm]
  refine ⟨⟨hDy.1, hDy.2.1, fun vE hvE => ?_⟩, ⟨hMag.1, hMag.2.1, hMag.2.2.1, fun vE hvE => ?_⟩⟩
  · rw [hShEq] at hvE; rw [hHwEq]; exact hDy.2.2 vE hvE
  · rw [hShEq] at hvE; rw [hHwEq]; exact hMag.2.2.2 vE hvE

/-- Commuted variant of `rule_shift_avgMul` for `mul(s, o)` when `noWeightSum s = true`. -/
theorem rule_shift_avgMul_comm {sites : List Nat} {ftz : Bool} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {s o : SymTerm} (hnm : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) s o) = false)
    (hsNoW : noWeightSum s = true)
    {κ lam V τ Lm : Dy} {es : DyEst} {κo lamo Vo τo Lmo : Dy}
    (hchk : checkAvgMul ftz κ lam V τ Lm es κo lamo Vo τo Lmo = true)
    (ho : AvgHolds sites κ lam V τ Lm unspecified envS envHw envW M0 o)
    (hs : ShiftDyHolds sites es unspecified envS envHw M0 .fp32 s) :
    AvgHolds sites κo lamo Vo τo Lmo unspecified envS envHw envW M0
      (.app2 (.fbin .mul { ftz := ftz } .f32) s o) := by
  have hnm' := readsMath_mul_f32_comm hnm
  have hBase := rule_shift_avgMul (m := { ftz := ftz }) rfl rfl hnm' hchk ho hs
  refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, fun vE hvE => ?_⟩
  rw [shiftVal_mul_f32_comm hnm] at hvE
  rw [hwVal_mul_f32_comm, weightSumVal_mul_f32_comm hsNoW]
  exact hBase.2.2.2.2.2 vE hvE

/-- `.const 0` satisfies `AvgHolds` for any nonnegative `(κ0, 0, V, 0, 0)` (needed when an `acc_o` fold
starts at `0` with `κ0 ≥ eP.rel*(1+eV.rel) + eV.rel`). -/
theorem rule_avg_constZero_of_nonneg {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {κ0 V : Dy} (hκ0 : (0 : ℝ) ≤ κ0.toField) (hV0 : (0 : ℝ) ≤ V.toField) :
    AvgHolds sites κ0 Dy.zero V Dy.zero Dy.zero unspecified envS envHw envW M0 (.const 0) := by
  refine ⟨hκ0, by simp, hV0, by simp, by simp, fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE
  subst hvE
  refine ⟨0, 0, 0, 0, .int 0, rfl, ofVal_fp32_zero, ofVal_fp32_zero, rfl,
    le_rfl, by simp, le_rfl, by simp, by simp, by simp⟩

/-- Commuted variant of `rule_avgMma_step_mulChain` for `mkMmaChain (mul(sTerm, acc)) ds`. -/
theorem rule_avgMma_step_mulChain_comm {sites : List Nat} {ftz : Bool} {ty : FTy} {mBound N_max n : ℕ}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ds : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep : Dy} {eP eV : DyEst}
    {κ lam τ Lm : ℝ}
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc) = false)
    (hsNoW : noWeightSum sTerm = true)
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
        (mkMmaChain (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc) ds) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ oE' oH' W' S_m' : ℝ, ∃ vH' : Val ℝ,
        (mkMmaChain (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc) ds).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (oE' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (oH' : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0
          (mkMmaChain (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc) ds) = some W' ∧
        0 ≤ W' ∧ W' ≤ Lm + LmStep.toField ∧ 0 ≤ S_m' ∧ |oE'| ≤ S_m' ∧ S_m' ≤ V.toField * W' ∧
        |oH' - oE'| ≤
          ((1 + κ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * S_m' +
          (lam * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + lamStep.toField) * W' +
          (τ * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + τStep.toField) := by
  have hnm' := readsMath_mul_f32_comm hnmMul
  have hBase := rule_avgMma_step_mulChain htc hnm' hchk hκLo hκHi hlamLo hlamHi hτLo hτHi hLmLo hLmHi hRes hAcc hds
  have hChainEq : ∀ (ls : List SymTerm) (b1 b2 : SymTerm),
      b1 ≠ .const 0 → b2 ≠ .const 0 →
      shiftVal sites unspecified envS envHw M0 b1 = shiftVal sites unspecified envS envHw M0 b2 →
      b1.hwVal unspecified envHw M0 = b2.hwVal unspecified envHw M0 →
      weightSumVal sites unspecified envS envHw envW M0 b1 = weightSumVal sites unspecified envS envHw envW M0 b2 →
      shiftVal sites unspecified envS envHw M0 (mkMmaChain b1 ls) = shiftVal sites unspecified envS envHw M0 (mkMmaChain b2 ls) ∧
      (mkMmaChain b1 ls).hwVal unspecified envHw M0 = (mkMmaChain b2 ls).hwVal unspecified envHw M0 ∧
      weightSumVal sites unspecified envS envHw envW M0 (mkMmaChain b1 ls) = weightSumVal sites unspecified envS envHw envW M0 (mkMmaChain b2 ls) := by
    intro ls
    induction ls with
    | nil => intro b1 b2 _ _ h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons d rest ih =>
      intro b1 b2 hb1 hb2 h1 h2 h3
      apply ih (.app2 .mmaAcc b1 d) (.app2 .mmaAcc b2 d) (by simp) (by simp)
      · simp only [shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind]
        have : shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites b1) =
               shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites b2) := h1
        rw [this]
      · simp only [SymTerm.hwVal, h2]
      · have hMatch : ∀ b : SymTerm, b ≠ .const 0 →
            (match b with | .const 0 => some (0 : ℝ) | _ => weightSumVal sites unspecified envS envHw envW M0 b) =
            weightSumVal sites unspecified envS envHw envW M0 b := by
          intro b hb
          cases b with
          | const z =>
            cases z with
            | ofNat n => cases n with | zero => exact absurd rfl hb | succ _ => rfl
            | negSucc _ => rfl
          | _ => rfl
        simp only [weightSumVal, hMatch b1 hb1, hMatch b2 hb2, h3]
  obtain ⟨hShC, hHwC, hWC⟩ := hChainEq ds
    (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm acc)
    (.app2 (.fbin .mul { ftz := ftz } .f32) acc sTerm)
    (by simp) (by simp)
    (shiftVal_mul_f32_comm hnmMul) hwVal_mul_f32_comm (weightSumVal_mul_f32_comm hsNoW)
  intro vE' hvE'
  rw [hShC] at hvE'
  rw [hHwC, hWC]
  exact hBase vE' hvE'

/-- Decidable check for post-MMA rescale `avgMma` step (`IntraWGOverlap`: `update = mul(mkMmaChain acc ds, sTerm)`). -/
def checkAvgMmaStepPost (ty : FTy) (mBound N_max n mU : ℕ)
    (ηRes ηMRes ηStep ηMPot G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep : Dy)
    (eP eV : DyEst) : Bool :=
  let errP := (eP.rel.mul eP.size).add eP.abs
  let errV := (eV.rel.mul eV.size).add eV.abs
  let hwSzP := eP.size.add errP
  let hwSzV := eV.size.add errV
  let minE := Dy.pow2 ty.fmt.emin
  let pad := (Dy.pow2 FloatFormat.fp32.emin).max ((minE.mul (hwSzP.add hwSzV)).add (minE.mul minE))
  let u23 := Dy.pow2 (-23)
  let step := ((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add u23)
  let su := step.add u23
  let gMma := dyPowUpFuel 16 (Dy.one.add su) mU
  let gTot := (Dy.one.add (Dy.pow2 (-24))).mul gMma
  let lamP := eV.abs.mul (Dy.one.add eP.rel)
  let τAdd := (((Dy.ofInt n).mul (eP.abs.mul hwSzV)).add (step.mul pad)).add (Dy.pow2 (-148))
  let κMax := (G.mul (Dy.one.add κ0)).sub Dy.one
  let lamMax := G.mul (lam0.add ((Dy.ofInt N_max).mul lamStep))
  let τMax := G.mul (τ0.add ((Dy.ofInt N_max).mul τStep))
  let LmMax := Lm0.add ((Dy.ofInt N_max).mul LmStep)
  let LmMidMax := LmMax.add ((Dy.ofInt mU).mul ((Dy.ofInt n).mul eP.hi))
  let midBound :=
    ((((Dy.one.add κMax).mul gMma).mul V).add
      ((lamMax.add ((Dy.ofInt mU).mul lamP)).mul gMma)).mul LmMidMax |>.add
    ((τMax.add ((Dy.ofInt mU).mul τAdd)).mul gMma)
  decide (mU < 2 ^ 16) && eP.valid && eV.valid && Dy.zero.le eP.lo &&
  eV.size.le V &&
  ((eP.rel.mul (Dy.one.add eV.rel)).add eV.rel).le κ0 &&
  ηRes.nonneg && ηMRes.nonneg && ηStep.nonneg && ηMPot.nonneg &&
  κ0.nonneg && lam0.nonneg && V.nonneg && τ0.nonneg && Lm0.nonneg &&
  lamStep.nonneg && τStep.nonneg && LmStep.nonneg && Dy.one.le G &&
  (ηRes.add (ηMRes.mul (Dy.ofInt (2 * mBound)))).le Dy.one &&
  ((Dy.one.add ηRes).mul gTot).le (Dy.one.add ηStep) &&
  (ηMRes.mul gTot).le ηMPot &&
  ((((Dy.ofInt 2).mul (Dy.ofInt mU)).mul lamP).mul gTot).le lamStep &&
  (((((Dy.ofInt 2).mul (Dy.ofInt mU)).mul τAdd).mul gTot).add (Dy.pow2 (-90))).le τStep &&
  ((Dy.ofInt mU).mul ((Dy.ofInt n).mul eP.hi)).le LmStep &&
  midBound.le (Dy.pow2 30)

/-- Prove `acc_o` `hStep` for post-MMA rescale `mul(mkMmaChain acc ds, sTerm)` (`IntraWGOverlap`)
by composing `rule_avgMma_mmaChain` first and `rule_avgMma_rescaleMul` second. -/
theorem rule_avgMma_step_postRescale {sites : List Nat} {ftz : Bool} {ty : FTy} {mBound N_max n : ℕ}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ds : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep : Dy} {eP eV : DyEst}
    {κ lam τ Lm : ℝ}
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) (mkMmaChain acc ds) sTerm) = false)
    (hchk : checkAvgMmaStepPost ty mBound N_max n ds.length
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
        (.app2 (.fbin .mul { ftz := ftz } .f32) (mkMmaChain acc ds) sTerm) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ oE' oH' W' S_m' : ℝ, ∃ vH' : Val ℝ,
        (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) (mkMmaChain acc ds) sTerm).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (oE' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (oH' : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0
          (.app2 (.fbin .mul { ftz := ftz } .f32) (mkMmaChain acc ds) sTerm) = some W' ∧
        0 ≤ W' ∧ W' ≤ Lm + LmStep.toField ∧ 0 ≤ S_m' ∧ |oE'| ≤ S_m' ∧ S_m' ≤ V.toField * W' ∧
        |oH' - oE'| ≤
          ((1 + κ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * S_m' +
          (lam * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + lamStep.toField) * W' +
          (τ * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + τStep.toField) := by
  simp only [checkAvgMmaStepPost, Bool.and_eq_true, DyEst.valid, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmLt, ⟨⟨hPRel0, hPAbs0⟩, hPLoHi⟩⟩, ⟨⟨hVRel0, hVAbs0⟩, _⟩⟩,
    hPLo0⟩, hVLe⟩, hκPC⟩, hηRes0⟩, hηM0⟩, _⟩, _⟩, hκ0_0⟩, _⟩, hV0⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    hδCapC⟩, hηStepC⟩, hηMC⟩, hlamAddC⟩, hτAddC⟩, hLmAddC⟩, hMidC⟩ := hchk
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
  have hDeltaBounds : 0 ≤ deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0) ∧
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
  obtain ⟨hDelta0, hDeltaLe⟩ := hDeltaBounds
  set δs : ℝ := ηRes.toField + ηMRes.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)
  have hδs0 : 0 ≤ δs := add_nonneg hηRes0' (mul_nonneg hηM0' hDelta0)
  have hδsCapMax : (ηRes.toField : ℝ) + ηMRes.toField * ((2 * mBound : ℕ) : ℝ) ≤ 1 := by
    have hC := Dy.le_sound (𝕜 := ℝ) hδCapC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hC
    push_cast; linarith
  have hδsCap : δs ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hDeltaLe hηM0'
    dsimp only [δs]; linarith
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
  have h1su : (1 : ℝ) ≤ 1 + su := by linarith only [hsu0]
  have hPowMma1 : (1 : ℝ) ≤ (1 + su) ^ ds.length := one_le_pow₀ h1su
  have hPowMma0 : (0 : ℝ) ≤ (1 + su) ^ ds.length := by linarith only [hPowMma1]
  have hPowMmaLe : (1 + su) ^ ds.length ≤ gMmaDy.toField := by
    have h := dyPowUpFuel_sound (𝕜 := ℝ) (base := Dy.one.add suDy)
      (by rw [Dy.toField_add, Dy.toField_one, hsuDyEq]; linarith only [hsu0]) 16 ds.length hmLt
    simpa only [Dy.toField_add, Dy.toField_one, hsuDyEq] using h
  have hgMma0 : (0 : ℝ) ≤ gMmaDy.toField := hPowMma0.trans hPowMmaLe
  have hPowTotLe : (1 + u24) * (1 + su) ^ ds.length ≤ gTotDy.toField := by
    rw [show gTotDy.toField = (1 + u24) * gMmaDy.toField by
      simp only [gTotDy, u24, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_pow2]]
    exact mul_le_mul_of_nonneg_left hPowMmaLe (by linarith only [h1u24])
  have hlamP0 : 0 ≤ lamP := mul_nonneg hVAbs0' (by linarith only [hPRel0'])
  have hSzP0 : (0 : ℝ) ≤ eP.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hSzV0 : (0 : ℝ) ≤ eV.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hτAdd0 : 0 ≤ τAdd := by
    have hp0 : 0 ≤ pad := le_max_of_le_left (by positivity)
    dsimp only [τAdd, hwSzV, errV, step, u23]; positivity
  set κ1 : ℝ := (1 + κ) * (1 + su) ^ ds.length - 1
  set lam1 : ℝ := (lam + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length
  set τ1 : ℝ := (τ + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length
  set Lm1 : ℝ := Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)
  have hκ1_0 : 0 ≤ κ1 := by
    have := one_le_mul_of_one_le_of_one_le (by linarith only [hκ0] : (1 : ℝ) ≤ 1 + κ) hPowMma1
    dsimp only [κ1]; linarith only [this]
  have hlam1_0 : 0 ≤ lam1 := mul_nonneg (add_nonneg hlamLo (mul_nonneg (Nat.cast_nonneg _) hlamP0)) hPowMma0
  have hτ1_0 : 0 ≤ τ1 := mul_nonneg (add_nonneg hτLo (mul_nonneg (Nat.cast_nonneg _) hτAdd0)) hPowMma0
  have hLm1_0 : 0 ≤ Lm1 := add_nonneg hLmLo (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hPHi0'))
  have hMidSmall : ((1 + κ1) * V.toField + lam1) * Lm1 + τ1 ≤ (2 : ℝ) ^ (30 : ℤ) := by
    have hC := Dy.le_sound (𝕜 := ℝ) hMidC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_max, Dy.toField_one,
      Dy.toField_ofInt, Dy.toField_pow2, Int.cast_add, Int.cast_natCast, Int.cast_one] at hC
    have h1 : (1 + κ1) * V.toField ≤ (1 + (G.toField * (1 + κ0.toField) - 1)) * gMmaDy.toField * V.toField := by
      rw [show 1 + κ1 = (1 + κ) * (1 + su) ^ ds.length by dsimp only [κ1]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith only [hκHi]) hPowMmaLe hPowMma0 (by linarith only [hκ0, hκHi])) hV0'
    have h2 : lam1 ≤ (G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) + (ds.length : ℝ) * lamP) * gMmaDy.toField :=
      mul_le_mul (add_le_add hlamHi le_rfl) hPowMmaLe hPowMma0
        (add_nonneg (by linarith only [hlamLo, hlamHi]) (mul_nonneg (Nat.cast_nonneg _) hlamP0))
    have h3 : τ1 ≤ (G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) + (ds.length : ℝ) * τAdd) * gMmaDy.toField :=
      mul_le_mul (add_le_add hτHi le_rfl) hPowMmaLe hPowMma0
        (add_nonneg (by linarith only [hτLo, hτHi]) (mul_nonneg (Nat.cast_nonneg _) hτAdd0))
    have hLmLe' : Lm1 ≤ (Lm0.toField + (N_max : ℝ) * LmStep.toField) + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField) :=
      add_le_add hLmHi le_rfl
    have hR0 : 0 ≤ (1 + (G.toField * (1 + κ0.toField) - 1)) * gMmaDy.toField * V.toField +
        (G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) + (ds.length : ℝ) * lamP) * gMmaDy.toField :=
      add_nonneg
        (mul_nonneg (mul_nonneg (by linarith only [hκ0, hκHi]) hgMma0) hV0')
        (mul_nonneg (add_nonneg (by linarith only [hlamLo, hlamHi]) (mul_nonneg (Nat.cast_nonneg _) hlamP0)) hgMma0)
    have hProd := mul_le_mul (add_le_add h1 h2) hLmLe' hLm1_0 hR0
    have hBoundEq : ((1 + (G.toField * (1 + κ0.toField) - 1)) * gMmaDy.toField * V.toField +
        (G.toField * (lam0.toField + (N_max : ℝ) * lamStep.toField) + (ds.length : ℝ) * lamP) * gMmaDy.toField) *
        ((Lm0.toField + (N_max : ℝ) * LmStep.toField) + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (G.toField * (τ0.toField + (N_max : ℝ) * τStep.toField) + (ds.length : ℝ) * τAdd) * gMmaDy.toField ≤ (2 : ℝ) ^ (30 : ℤ) := by
      simpa only [gMmaDy, suDy, lamP, τAdd, step, pad, hwSzV, hwSzP, errV, errP, u23,
        Dy.toField_add, Dy.toField_mul, Dy.toField_max, Dy.toField_one, Dy.toField_ofInt, Dy.toField_pow2,
        Int.cast_add, Int.cast_natCast, Int.cast_one] using hC
    linarith only [hProd, h3, hBoundEq]
  have hMaxChain : (((1 + κ) * (1 + su) ^ ds.length) * V.toField +
      (lam + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length) *
      (Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
      (τ + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length ≤ FloatFormat.fp32.maxFinite := by
    have h30 : ((2 : ℝ) ^ (30 : ℤ)) ≤ FloatFormat.fp32.maxFinite := by
      have h1 : (2 : ℝ) ^ (30 : ℤ) ≤ (2 : ℝ) ^ (127 : ℤ) := by norm_num
      exact h1.trans (by simpa using two_zpow_le_fp32_maxFinite (kPow := 127) le_rfl)
    have hEq : (((1 + κ) * (1 + su) ^ ds.length) * V.toField +
        (lam + (ds.length : ℝ) * lamP) * (1 + su) ^ ds.length) *
        (Lm + (ds.length : ℝ) * ((n : ℝ) * eP.hi.toField)) +
        (τ + (ds.length : ℝ) * τAdd) * (1 + su) ^ ds.length =
        ((1 + κ1) * V.toField + lam1) * Lm1 + τ1 := by dsimp only [κ1, lam1, τ1, Lm1]; ring
    rw [hEq]; exact hMidSmall.trans h30
  have hChain : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (mkMmaChain acc ds) = some vE →
      ∃ oE oH W S_m : ℝ, ∃ vH : Val ℝ,
        (mkMmaChain acc ds).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (oE : ExtReal ℝ) ∧ FP.ofVal .fp32 vH = some (oH : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0 (mkMmaChain acc ds) = some W ∧
        0 ≤ W ∧ W ≤ Lm1 ∧ 0 ≤ S_m ∧ |oE| ≤ S_m ∧ S_m ≤ V.toField * W ∧
        |oH - oE| ≤ κ1 * S_m + lam1 * W + τ1 :=
    rule_avgMma_mmaChain htc hV0' hPLo0' hPHi0' hPRel0' hPAbs0' hVRel0' hVAbs0' hVLe'
      ds acc κ lam τ Lm hκ0 hlamLo hτLo hLmLo hκP hAcc hds hMaxChain
  have hResAll := rule_avgMma_rescaleMul hnmMul hκ1_0 hlam1_0 hV0' hτ1_0 hLm1_0 hRes hδsCapMax hChain hMidSmall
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
  have h2Tot : (1 + δs) * ((1 + u24) * (1 + su) ^ ds.length) ≤ 2 * gTotDy.toField := by
    exact mul_le_mul (by linarith only [hδsCap]) hPowTotLe (mul_nonneg (by linarith only [h1u24]) hPowMma0) (by norm_num)
  intro vE' hvE'
  obtain ⟨hNoDrop, oE', oH', W', S_m', vH', hHw, hE, hH, hW, hW0, hWLm1, hS0, hoS, hSV, herr⟩ := hResAll vE' hvE'
  refine ⟨hNoDrop, oE', oH', W', S_m', vH', hHw, hE, hH, hW, hW0, ?_, hS0, hoS, hSV, ?_⟩
  · have hLmC := Dy.le_sound (𝕜 := ℝ) hLmAddC
    simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] at hLmC
    dsimp only [Lm1] at hWLm1; linarith only [hWLm1, hLmC]
  · have hlamC := Dy.le_sound (𝕜 := ℝ) hlamAddC
    have hτC := Dy.le_sound (𝕜 := ℝ) hτAddC
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_max, Dy.toField_one, Dy.toField_ofInt,
      Dy.toField_pow2, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hlamC hτC
    have hκEq : ((1 + κ1) * (1 + δs) * (1 + u24) - 1) =
        (1 + κ) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) - 1 := by dsimp only [κ1]; ring
    have hlamEq : lam1 * (1 + δs) * (1 + u24) =
        lam * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) +
        ((ds.length : ℝ) * lamP) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) := by dsimp only [lam1]; ring
    have hτEq : τ1 * (1 + δs) * (1 + u24) + (2 : ℝ) ^ (-90 : ℤ) =
        τ * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) +
        (((ds.length : ℝ) * τAdd) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) + (2 : ℝ) ^ (-90 : ℤ)) := by
      dsimp only [τ1]; ring
    have hm1 := mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hFactorLe (by linarith only [hκ0] : 0 ≤ 1 + κ)] :
        (1 + κ) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) - 1 ≤
        (1 + κ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) hS0
    have hm3 := mul_le_mul_of_nonneg_left hFactorLe hlamLo
    have hm4 : ((ds.length : ℝ) * lamP) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) ≤ lamStep.toField := by
      have ha := mul_le_mul_of_nonneg_left h2Tot (mul_nonneg (Nat.cast_nonneg ds.length) hlamP0)
      have hb : ((ds.length : ℝ) * lamP) * (2 * gTotDy.toField) = (2 * (ds.length : ℝ) * lamP) * gTotDy.toField := by ring
      rw [hb] at ha
      have hc : (2 * (ds.length : ℝ) * lamP) * gTotDy.toField ≤ lamStep.toField := by
        simpa only [gTotDy, gMmaDy, suDy, lamP, Dy.toField_add, Dy.toField_mul, Dy.toField_one,
          Dy.toField_ofInt, Dy.toField_pow2, Int.cast_natCast, Int.cast_ofNat] using hlamC
      exact ha.trans hc
    have hm5 := mul_le_mul_of_nonneg_right (add_le_add hm3 hm4) hW0
    have hm6 := mul_le_mul_of_nonneg_left hFactorLe hτLo
    have hm7 : ((ds.length : ℝ) * τAdd) * ((1 + δs) * ((1 + u24) * (1 + su) ^ ds.length)) + (2 : ℝ) ^ (-90 : ℤ) ≤ τStep.toField := by
      have ha := mul_le_mul_of_nonneg_left h2Tot (mul_nonneg (Nat.cast_nonneg ds.length) hτAdd0)
      have hb : ((ds.length : ℝ) * τAdd) * (2 * gTotDy.toField) = (2 * (ds.length : ℝ) * τAdd) * gTotDy.toField := by ring
      rw [hb] at ha
      have hc : (2 * (ds.length : ℝ) * τAdd) * gTotDy.toField + (2 : ℝ) ^ (-90 : ℤ) ≤ τStep.toField := by
        simpa only [gTotDy, gMmaDy, suDy, τAdd, step, pad, hwSzV, hwSzP, errV, errP, u23,
          Dy.toField_add, Dy.toField_mul, Dy.toField_max, Dy.toField_one, Dy.toField_ofInt,
          Dy.toField_pow2, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using hτC
      linarith only [ha, hc]
    have herr' : |oH' - oE'| ≤
        ((1 + κ1) * (1 + δs) * (1 + u24) - 1) * S_m' +
        (lam1 * (1 + δs) * (1 + u24)) * W' +
        (τ1 * (1 + δs) * (1 + u24) + (2 : ℝ) ^ (-90 : ℤ)) := by
      simpa only [δs, u24, add_assoc] using herr
    rw [hκEq, hlamEq, hτEq] at herr'
    linarith only [herr', hm1, hm5, hm6, hm7]

/-- Commuted variant of `rule_avgMma_step_postRescale` for `mul(sTerm, mkMmaChain acc ds)`. -/
theorem rule_avgMma_step_postRescale_comm {sites : List Nat} {ftz : Bool} {ty : FTy} {mBound N_max n : ℕ}
    {unspecified : Unspecified ℝ} (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val ℝ)} {envW : Var → Option ℝ} {M0 : Mem ℝ}
    {mPrev mCur acc sTerm : SymTerm} {ds : List SymTerm}
    {ηRes ηMRes ηStep ηMPot G κ0 lam0 V τ0 Lm0 lamStep τStep LmStep : Dy} {eP eV : DyEst}
    {κ lam τ Lm : ℝ}
    (hnmMul : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm (mkMmaChain acc ds)) = false)
    (hsNoW : noWeightSum sTerm = true)
    (hchk : checkAvgMmaStepPost ty mBound N_max n ds.length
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
        (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm (mkMmaChain acc ds)) = some vE' →
      (mCur.hwVal unspecified envHw M0 = none →
        ∀ vP, mPrev.hwVal unspecified envHw M0 = some vP → FP.ofVal .fp32 vP = some ⊥) ∧
      ∃ oE' oH' W' S_m' : ℝ, ∃ vH' : Val ℝ,
        (SymTerm.app2 (.fbin .mul { ftz := ftz } .f32) sTerm (mkMmaChain acc ds)).hwVal unspecified envHw M0 = some vH' ∧
        FP.ofVal .fp32 vE' = some (oE' : ExtReal ℝ) ∧ FP.ofVal .fp32 vH' = some (oH' : ExtReal ℝ) ∧
        weightSumVal sites unspecified envS envHw envW M0
          (.app2 (.fbin .mul { ftz := ftz } .f32) sTerm (mkMmaChain acc ds)) = some W' ∧
        0 ≤ W' ∧ W' ≤ Lm + LmStep.toField ∧ 0 ≤ S_m' ∧ |oE'| ≤ S_m' ∧ S_m' ≤ V.toField * W' ∧
        |oH' - oE'| ≤
          ((1 + κ) * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) - 1) * S_m' +
          (lam * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + lamStep.toField) * W' +
          (τ * (1 + ηStep.toField + ηMPot.toField * deltaMaxOpt (mPrev.hwVal unspecified envHw M0) (mCur.hwVal unspecified envHw M0)) + τStep.toField) := by
  have hnm' := readsMath_mul_f32_comm hnmMul
  have hBase := rule_avgMma_step_postRescale htc hnm' hchk hκLo hκHi hlamLo hlamHi hτLo hτHi hLmLo hLmHi hRes hAcc hds
  intro vE' hvE'
  rw [shiftVal_mul_f32_comm hnmMul] at hvE'
  rw [hwVal_mul_f32_comm, weightSumVal_mul_f32_comm hsNoW]
  exact hBase vE' hvE'

end CommutedAvgAndPostRescale

/-! ## 11. 1-Step Delay Packed-Lane Folds (`IntraWGOverlap` Carried `P` Registers) -/

section DelayLaneFold

private theorem selpHull_weaken_left {e1 e2 eo : DyEst}
    (hchk : checkSelpHull e1 e2 eo = true) {ex hw : ℝ}
    (hlo : e1.lo.toField ≤ ex) (hhi : ex ≤ e1.hi.toField)
    (herr : |hw - ex| ≤ e1.rel.toField * |ex| + e1.abs.toField) :
    eo.lo.toField ≤ ex ∧ ex ≤ eo.hi.toField ∧
    |hw - ex| ≤ eo.rel.toField * |ex| + eo.abs.toField := by
  simp only [checkSelpHull, DyEst.leWeaken, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨_, hrel⟩, habs⟩, hloL⟩, hhiL⟩ := hchk
  have hrel' : (e1.rel.toField : ℝ) ≤ eo.rel.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) hrel; simp [Dy.toField_max] at h; exact h.1
  have habs' : (e1.abs.toField : ℝ) ≤ eo.abs.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) habs; simp [Dy.toField_max] at h; exact h.1
  have hlo' : (eo.lo.toField : ℝ) ≤ e1.lo.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) hloL; simp [Dy.toField_min] at h; exact h.1
  have hhi' : (e1.hi.toField : ℝ) ≤ eo.hi.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) hhiL; simp [Dy.toField_max] at h; exact h.1
  exact ⟨hlo'.trans hlo, hhi.trans hhi', herr.trans (add_le_add (mul_le_mul_of_nonneg_right hrel' (abs_nonneg _)) habs')⟩

private theorem selpHull_weaken_right {e1 e2 eo : DyEst}
    (hchk : checkSelpHull e1 e2 eo = true) {ex hw : ℝ}
    (hlo : e2.lo.toField ≤ ex) (hhi : ex ≤ e2.hi.toField)
    (herr : |hw - ex| ≤ e2.rel.toField * |ex| + e2.abs.toField) :
    eo.lo.toField ≤ ex ∧ ex ≤ eo.hi.toField ∧
    |hw - ex| ≤ eo.rel.toField * |ex| + eo.abs.toField := by
  simp only [checkSelpHull, DyEst.leWeaken, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨_, hrel⟩, habs⟩, hloL⟩, hhiL⟩ := hchk
  have hrel' : (e2.rel.toField : ℝ) ≤ eo.rel.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) hrel; simp [Dy.toField_max] at h; exact h.2
  have habs' : (e2.abs.toField : ℝ) ≤ eo.abs.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) habs; simp [Dy.toField_max] at h; exact h.2
  have hlo' : (eo.lo.toField : ℝ) ≤ e2.lo.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) hloL; simp [Dy.toField_min] at h; exact h.2
  have hhi' : (e2.hi.toField : ℝ) ≤ eo.hi.toField := by
    have h := Dy.le_sound (𝕜 := ℝ) hhiL; simp [Dy.toField_max] at h; exact h.2
  exact ⟨hlo'.trans hlo, hhi.trans hhi', herr.trans (add_le_add (mul_le_mul_of_nonneg_right hrel' (abs_nonneg _)) habs')⟩

/-- 1-step delay packed-lane fold rule for nested loops (`f.depth > 0`):
if `f.init` and `f.update` both satisfy `ShiftLaneHolds` (with no self-reference needed in `f.update`),
then `envS0 (.carriedAt ... (foldKey envHw0 f.depth k))` satisfies their hull for every `k : ℕ` by `cases k`. -/
theorem rule_shift_delayLaneFold_pack {S : KernelNumericsSummary} {ty : FTy}
    {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    {eInitL eInitH eUpdL eUpdH eOutL eOutH : DyEst}
    (hChkL : checkSelpHull eInitL eUpdL eOutL = true)
    (hChkH : checkSelpHull eInitH eUpdH eOutH = true)
    (hInit : ∀ (t : ℤ),
      ShiftLaneHolds S.shiftSites (eInitL, eInitH) unspecified
        (envAt envS0 f.depth t 0) (envAt envHw0 f.depth t 0) M0 ty f.init)
    (hUpd : ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j ≤ k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ShiftLaneHolds S.shiftSites (eUpdL, eUpdH) unspecified
        (envAt envS0 f.depth t k) (envAt envHw0 f.depth t k) M0 ty f.update) :
    ∀ (t : ℤ) (k : ℕ),
      (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
      ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
        ∃ vH : Val ℝ, envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
          ∀ hi : Bool, ∃ exact hw : ℝ,
            FP.elem ty hi vE = some (exact : ExtReal ℝ) ∧
            FP.elem ty hi vH = some (hw : ExtReal ℝ) ∧
            (LaneDyEst.lane (eOutL, eOutH) hi).lo.toField ≤ exact ∧
            exact ≤ (LaneDyEst.lane (eOutL, eOutH) hi).hi.toField ∧
            |hw - exact| ≤ (LaneDyEst.lane (eOutL, eOutH) hi).rel.toField * |exact| +
              (LaneDyEst.lane (eOutL, eOutH) hi).abs.toField := by
  intro t k hlt vE hvE
  cases k with
  | zero =>
    simp only [Nat.cast_zero] at hvE ⊢
    have hS0 := (hshRuns.2.2.2 f hf hth t).1
    have hH0 := (hruns.2.2.1 f hf hth t).2.1
    rw [hS0] at hvE
    obtain ⟨vH, hHw0, hLanes⟩ := (hInit t).2 vE hvE
    refine ⟨vH, by rw [hH0]; exact hHw0, fun hi => ?_⟩
    obtain ⟨ex, hw, hE, hH, hlo, hhi, herr⟩ := hLanes hi
    cases hi
    · exact ⟨ex, hw, hE, hH, selpHull_weaken_left hChkL hlo hhi herr⟩
    · exact ⟨ex, hw, hE, hH, selpHull_weaken_left hChkH hlo hhi herr⟩
  | succ k' =>
    have hltLe : ∀ j : ℕ, j ≤ k' → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n :=
      fun j hj => hlt j (Nat.lt_succ_of_le hj)
    have hltK : ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t k') M0) = some (.int n) → (k' : ℤ) < n :=
      hlt k' (Nat.lt_succ_self k')
    have hShUpd := (hshRuns.2.2.2 f hf hth t).2 k' (Nat.cast_nonneg k') hltK
    have hHwUpd := ((hruns.2.2.1 f hf hth t).2.2 k' (Nat.cast_nonneg k') hltK).2
    rw [show ((k' + 1 : ℕ) : ℤ) = (k' : ℤ) + 1 by push_cast; ring, hShUpd] at hvE
    obtain ⟨vH, hHw0, hLanes⟩ := (hUpd t k' hltLe).2 vE hvE
    refine ⟨vH, by rw [show ((k' + 1 : ℕ) : ℤ) = (k' : ℤ) + 1 by push_cast; ring, hHwUpd]; exact hHw0, fun hi => ?_⟩
    obtain ⟨ex, hw, hE, hH, hlo, hhi, herr⟩ := hLanes hi
    cases hi
    · exact ⟨ex, hw, hE, hH, selpHull_weaken_right hChkL hlo hhi herr⟩
    · exact ⟨ex, hw, hE, hH, selpHull_weaken_right hChkH hlo hhi herr⟩

/-- Nested-loop (`f.depth > 0`) call wrapper for 1-step delay packed-lane fold at `iterPack kInner f.depth`. -/
theorem rule_shift_delayLaneFoldCall_pack {S : KernelNumericsSummary} {ty : FTy}
    {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kInner : SymTerm}
    (houtA : EnvOuterAgree f.depth envHw0 envHw)
    {eOutL eOutH : DyEst}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kInner.noRounding = true) (hkNe : noExactCallVars kInner = true)
    (hOutNN : (eOutL.rel.nonneg && eOutL.abs.nonneg && eOutH.rel.nonneg && eOutH.abs.nonneg) = true)
    (hkNonneg : ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n)
    (hFold : (∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi)) →
      ∀ (t : ℤ) (k : ℕ),
        (∀ j : ℕ, j < k → ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth t j) M0) = some (.int n) → (j : ℤ) < n) →
        ∀ vE : Val ℝ, envS0 (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vE →
          ∃ vH : Val ℝ, envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey envHw0 f.depth k)) = some vH ∧
            ∀ hi : Bool, ∃ exact hw : ℝ,
              FP.elem ty hi vE = some (exact : ExtReal ℝ) ∧
              FP.elem ty hi vH = some (hw : ExtReal ℝ) ∧
              (LaneDyEst.lane (eOutL, eOutH) hi).lo.toField ≤ exact ∧
              exact ≤ (LaneDyEst.lane (eOutL, eOutH) hi).hi.toField ∧
              |hw - exact| ≤ (LaneDyEst.lane (eOutL, eOutH) hi).rel.toField * |exact| +
                (LaneDyEst.lane (eOutL, eOutH) hi).abs.toField) :
    ShiftLaneHolds S.shiftSites (eOutL, eOutH) unspecified envS envHw M0 ty
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
  simp only [Bool.and_eq_true] at hOutNN
  refine ⟨fun hi => by cases hi <;> exact ⟨Dy.nonneg_sound (by tauto), Dy.nonneg_sound (by tauto)⟩, fun vE hvE => ?_⟩
  have hkPackNoR := iterPack_noRounding (d := f.depth) hkNoR
  have hkPackNe := iterPack_noExactCallVars (d := f.depth) hkNe
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkPackNoR hkPackNe] at hvk
  cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hf; done)
  rename_i tv z
  obtain ⟨kv, hkv, hzEq, houtEnv⟩ := evalVal_iterPack hvk
  have hout0 : ∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi) := fun i hi => by
    rw [← houtA i hi]; exact houtEnv i hi
  rw [foldKey_eq_of_outerAgree houtA] at hzEq; subst hzEq
  simp only [Fn2.evalVal] at hf
  rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kv)) rfl] at hf
  obtain ⟨hkv0, hltTrips⟩ := hkNonneg kv hkv
  set kNat : ℕ := kv.toNat
  have hkEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
  rw [← hkEq] at hf
  obtain ⟨vH, hHw0, hLanes⟩ := hFold hout0 tv kNat (fun j hj => hltTrips tv hvt j (by omega)) vE hf
  have hHw : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)).hwVal
      unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt,
      hwVal_eq_evalVal _ _ _ _ hkPackNoR, hvk, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    rw [← hkEq, hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kNat)) rfl]
    exact hHw0
  exact ⟨vH, hHw, hLanes⟩

/-- When a depth-0 familyDef is invoked at `kv` with `env0 (.iter 0) = some (.int kv)`,
`envAtIndices env0 0 tv kv indices isv` agrees with `env0` on all outer loop variables `< 1`. -/
theorem envOuterAgree_one_of_envAtIndices_zero {𝕜 : Type} {env0 : Var → Option (Val 𝕜)}
    {tv kv : ℤ} {indices : List Var} {isv : List ℤ}
    (hno0 : indices.all (fun v => v != .iter 0) = true)
    (hkv : env0 (.iter 0) = some (.int kv)) :
    EnvOuterAgree 1 env0 (envAtIndices env0 0 tv kv indices isv) := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  unfold envAtIndices
  have hLookupNone : ∀ (xs : List Var) (vs : List ℤ),
      xs.all (fun v => v != .iter 0) = true →
      List.lookup (.iter 0) (xs.zip vs) = none := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro vs hall
      simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hall
      cases vs with
      | nil => rfl
      | cons v vs' =>
        simp only [List.zip_cons_cons, List.lookup_cons]
        have hne : (Var.iter 0 == x) = false := beq_false_of_ne (Ne.symm hall.1)
        rw [hne]; exact ih vs' hall.2
  rw [hLookupNone indices isv hno0]
  simp [envAt, hkv]

/-- When a depth-0 `wgDef` is invoked at `kv` with `env0 (.iter 0) = some (.int kv)`,
`envAtElem env0 0 tv kv nv` agrees with `env0` on all outer loop variables `< 1`. -/
theorem envOuterAgree_one_of_envAtElem_zero {𝕜 : Type} {env0 : Var → Option (Val 𝕜)}
    {tv kv nv : ℤ} (hkv : env0 (.iter 0) = some (.int kv)) :
    EnvOuterAgree 1 env0 (envAtElem env0 0 tv kv nv) := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [envAtElem, envAt, hkv]

end DelayLaneFold

end PtxSem.Symbolic.Reconstruct.Numerics
