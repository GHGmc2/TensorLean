import Reconstruct.Denote
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Soundness lemmas for the rewriting and folding rules against `SymTerm.denote`.

Each rewrite or fold step emitted by the backend (`KernelToSpec`, `SpecEquivalence`,
`Check/Rewrite/Rules/*`, `Reductions.rollAll`, `Egglog.flattenReductions`, `BlockReductionFolds`)
corresponds to a theorem proved once here over `SymTerm.denote`. Reconstructing a kernel proof
then composes these certified steps with Lean's own decision procedures (`omega`, `grind`,
`bv_decide`, `ring`, `field_simp`, `smt`) for side conditions and integer leaves. -/

namespace PtxSem.Symbolic.Reconstruct
open PtxSem.Semantics PtxSem.Symbolic SymValue

/-! ## 1. Finite-real and extended-real evaluation lemmas on `SymValue` -/

@[simp] theorem negE_ofReal (r : ℝ) : negE (ofReal r) = ofReal (-r) := rfl
@[simp] theorem addE_ofReal (r s : ℝ) : addE (ofReal r) (ofReal s) = some (ofReal (r + s)) := rfl
@[simp] theorem mulE_ofReal (r s : ℝ) : mulE (ofReal r) (ofReal s) = some (ofReal (r * s)) := rfl
@[simp] theorem divE_ofReal (r s : ℝ) : divE (ofReal r) (ofReal s) = some (ofReal (r / s)) := rfl

@[simp] theorem realUnary_neg_ofReal (r : ℝ) : realUnary .neg (ofReal r) = some (ofReal (-r)) := rfl
@[simp] theorem realUnary_abs_ofReal (r : ℝ) : realUnary .abs (ofReal r) = some (ofReal |r|) := rfl
@[simp] theorem realUnary_exp_ofReal (r : ℝ) : realUnary .exp (ofReal r) = some (ofReal (Real.exp r)) := rfl
@[simp] theorem realUnary_tanh_ofReal (r : ℝ) : realUnary .tanh (ofReal r) = some (ofReal (Real.tanh r)) := rfl
@[simp] theorem realUnary_ofInt_ofReal (r : ℝ) : realUnary .ofInt (ofReal r) = some (ofReal r) := rfl

theorem realUnary_sqrt_ofReal {r : ℝ} (hr : 0 ≤ r) :
    realUnary .sqrt (ofReal r) = some (ofReal (Real.sqrt r)) := by
  simp [realUnary, not_lt.mpr hr]

theorem realUnary_log_ofReal {r : ℝ} (hr : 0 < r) :
    realUnary .log (ofReal r) = some (ofReal (Real.log r)) := by
  simp [realUnary, not_lt.mpr hr.le, ne_of_gt hr]

theorem realUnary_pow_ofReal (n : Nat) (r : ℝ) :
    realUnary (.pow n) (ofReal r) = some (ofReal (r ^ n)) := by
  cases n with
  | zero => simp [realUnary]
  | succ k => simp [realUnary]

@[simp] theorem realBinary_add_ofReal (r s : ℝ) :
    realBinary .add (ofReal r) (ofReal s) = some (ofReal (r + s)) := rfl
@[simp] theorem realBinary_sub_ofReal (r s : ℝ) :
    realBinary .sub (ofReal r) (ofReal s) = some (ofReal (r - s)) := by
  simp [realBinary, sub_eq_add_neg]
@[simp] theorem realBinary_mul_ofReal (r s : ℝ) :
    realBinary .mul (ofReal r) (ofReal s) = some (ofReal (r * s)) := rfl
@[simp] theorem realBinary_div_ofReal (r s : ℝ) :
    realBinary .div (ofReal r) (ofReal s) = some (ofReal (r / s)) := rfl

theorem sumE_ofReal (keys : Finset ℤ) (g : ℤ → ℝ) :
    sumE keys (fun j => ofReal (g j)) = some (ofReal (∑ j ∈ keys, g j)) := by
  unfold sumE
  simp

theorem everyValued_some {α : Type} [Inhabited α] (keys : Finset ℤ) (g : ℤ → α) :
    everyValued keys (fun j => some (g j)) = some g := by
  unfold everyValued
  simp

/-! ## 2. Structural congruence for `SymTerm.denote` -/

theorem denote_app1_congr (I : SymInterp) (s : List ℤ) (f : Fn1) {a a' : SymTerm}
    (ha : a.denote I s = a'.denote I s) :
    (SymTerm.app1 f a).denote I s = (SymTerm.app1 f a').denote I s := by
  simp [SymTerm.denote, ha]

theorem denote_app2_congr (I : SymInterp) (s : List ℤ) (f : Fn2) {a a' b b' : SymTerm}
    (ha : a.denote I s = a'.denote I s) (hb : b.denote I s = b'.denote I s) :
    (SymTerm.app2 f a b).denote I s = (SymTerm.app2 f a' b').denote I s := by
  simp [SymTerm.denote, ha, hb]

theorem denote_selp_congr (I : SymInterp) (s : List ℤ) {c c' a a' b b' : SymTerm}
    (hc : c.denote I s = c'.denote I s)
    (ha : c.denote I s = some (.int 1) → a.denote I s = a'.denote I s)
    (hb : (∀ k, c.denote I s = some (.int k) → k ≠ 1) → b.denote I s = b'.denote I s) :
    (SymTerm.app3 .selp c a b).denote I s = (SymTerm.app3 .selp c' a' b').denote I s := by
  simp only [SymTerm.denote, ← hc]
  cases hcd : c.denote I s with
  | none => rfl
  | some v =>
    cases v with
    | int k =>
      simp only [Option.bind_some, asInt]
      by_cases hk : k = 1
      · subst hk; simp [ha hcd]
      · simp only [hk, ↓reduceIte]
        exact hb (fun k' hk' => by rw [hcd] at hk'; cases hk'; exact hk)
    | real _ => rfl
    | idx _ => rfl
    | pair _ _ => rfl

theorem denote_selp_true (I : SymInterp) (s : List ℤ) {c a b : SymTerm}
    (hc : c.denote I s = some (.int 1)) :
    (SymTerm.app3 .selp c a b).denote I s = a.denote I s := by
  simp [SymTerm.denote, hc, asInt]

theorem denote_selp_false (I : SymInterp) (s : List ℤ) {c a b : SymTerm} {k : ℤ}
    (hc : c.denote I s = some (.int k)) (hk : k ≠ 1) :
    (SymTerm.app3 .selp c a b).denote I s = b.denote I s := by
  simp [SymTerm.denote, hc, asInt, hk]

theorem denote_reduce_radd_ofReal (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi body : SymTerm} {l h : ℤ} (f : ℤ → ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hbody : ∀ j ∈ Finset.Ico l h, body.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app3 (.reduce .radd k) lo hi body).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l h, f j))) := by
  simp only [SymTerm.denote, hlo, hhi, Option.bind_some, asInt, reduceValues]
  have hev : everyValued (Finset.Ico l h) (fun j => (body.denote I (j :: s)).bind asReal) =
      some (fun j => ((body.denote I (j :: s)).bind asReal).getD default) := by
    unfold everyValued
    have hall : ∀ j ∈ Finset.Ico l h, ((body.denote I (j :: s)).bind asReal).isSome = true := by
      intro j hj; simp [hbody j hj, asReal]
    exact ite_eq_left_iff.mpr fun h => (h hall).elim
  rw [hev]
  simp only [Option.bind_some]
  have hsum : sumE (Finset.Ico l h) (fun j => ((body.denote I (j :: s)).bind asReal).getD default) =
      some (ofReal (∑ j ∈ Finset.Ico l h, f j)) := by
    unfold sumE
    have hval : ∀ j ∈ Finset.Ico l h,
        ((body.denote I (j :: s)).bind asReal).getD default = ofReal (f j) := by
      intro j hj; simp [hbody j hj, asReal]
    have hbot : ¬ ∃ j ∈ Finset.Ico l h, ((body.denote I (j :: s)).bind asReal).getD default = ⊥ := by
      rintro ⟨j, hj, hb⟩; rw [hval j hj] at hb; exact ofReal_ne_bot _ hb
    have htop : ¬ ∃ j ∈ Finset.Ico l h, ((body.denote I (j :: s)).bind asReal).getD default = ⊤ := by
      rintro ⟨j, hj, ht⟩; rw [hval j hj] at ht; exact ofReal_ne_top _ ht
    simp only [hbot, htop, and_self, ↓reduceIte, Option.some.injEq, ofReal_inj]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hval j hj, realOf_ofReal]
  rw [hsum]
  rfl

/-! ## 3. Direct finite-real evaluation helpers on `SymTerm.denote` -/

theorem denote_const (I : SymInterp) (s : List ℤ) (z : ℤ) :
    (SymTerm.const z).denote I s = some (.int z) := rfl

theorem denote_bound0 (I : SymInterp) (j : ℤ) (s : List ℤ) :
    (SymTerm.var (.bound 0)).denote I (j :: s) = some (.int j) := by
  simp [SymTerm.denote]

theorem denote_bound1 (I : SymInterp) (j₁ j₂ : ℤ) (s : List ℤ) :
    (SymTerm.var (.bound 1)).denote I (j₁ :: j₂ :: s) = some (.int j₂) := by
  simp [SymTerm.denote]

theorem denote_real_ofInt (I : SymInterp) (s : List ℤ) {a : SymTerm} {z : ℤ}
    (ha : a.denote I s = some (.int z)) :
    (SymTerm.app1 (.real .ofInt) a).denote I s = some (.real (ofReal z)) := by
  simp [SymTerm.denote, ha, app1, asInt]

theorem denote_real_one (I : SymInterp) (s : List ℤ) :
    (SymTerm.app1 (.real .ofInt) (.const 1)).denote I s = some (.real (ofReal 1)) := by
  simpa using denote_real_ofInt I s (denote_const I s 1)

theorem denote_real_zero (I : SymInterp) (s : List ℤ) :
    (SymTerm.app1 (.real .ofInt) (.const 0)).denote I s = some (.real (ofReal 0)) := by
  simpa using denote_real_ofInt I s (denote_const I s 0)

theorem denote_initCell (I : SymInterp) (s : List ℤ) (w : Width) {a : SymTerm} {addr z : ℤ}
    (ha : a.denote I s = some (.int addr)) (hcell : I.var (.initCell addr w) = some (.int z)) :
    (SymTerm.app1 (.initCell w) a).denote I s = some (.int z) := by
  simp only [SymTerm.denote, ha, app1, asInt, Option.bind_some, hcell]

theorem denote_ofReal_eq {I : SymInterp} {s : List ℤ} {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb)))
    (h : ra = rb) : a.denote I s = b.denote I s := by
  rw [ha, hb, h]

theorem denote_real_neg (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) :
    (SymTerm.app1 (.real .neg) a).denote I s = some (.real (ofReal (-r))) := by
  simp [SymTerm.denote, ha, app1, asReal]

theorem denote_real_exp (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) :
    (SymTerm.app1 (.real .exp) a).denote I s = some (.real (ofReal (Real.exp r))) := by
  simp [SymTerm.denote, ha, app1, asReal]

theorem denote_real_sqrt (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) (hr : 0 ≤ r) :
    (SymTerm.app1 (.real .sqrt) a).denote I s = some (.real (ofReal (Real.sqrt r))) := by
  simp [SymTerm.denote, ha, app1, asReal, realUnary_sqrt_ofReal hr]

theorem denote_real_pow (I : SymInterp) (s : List ℤ) (n : Nat) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) :
    (SymTerm.app1 (.real (.pow n)) a).denote I s = some (.real (ofReal (r ^ n))) := by
  simp [SymTerm.denote, ha, app1, asReal, realUnary_pow_ofReal]

theorem denote_real_add (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .add) a b).denote I s = some (.real (ofReal (ra + rb))) := by
  simp [SymTerm.denote, ha, hb, app2, asReal]

theorem denote_real_sub (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .sub) a b).denote I s = some (.real (ofReal (ra - rb))) := by
  simp [SymTerm.denote, ha, hb, app2, asReal, realBinary_sub_ofReal]

theorem denote_real_mul (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .mul) a b).denote I s = some (.real (ofReal (ra * rb))) := by
  simp [SymTerm.denote, ha, hb, app2, asReal]

theorem denote_real_div (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .div) a b).denote I s = some (.real (ofReal (ra / rb))) := by
  simp [SymTerm.denote, ha, hb, app2, asReal]

theorem denote_realCmp_eq_false (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) (hne : ra ≠ rb) :
    (SymTerm.app2 (.realCmp .eq) a b).denote I s = some (.int 0) := by
  simp [SymTerm.denote, ha, hb, app2, asReal, Cmp.eval, hne]

theorem denote_realCmp_lt_true (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) (hlt : ra < rb) :
    (SymTerm.app2 (.realCmp .lt) a b).denote I s = some (.int 1) := by
  have hltE : ofReal ra < ofReal rb := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hlt)
  simp [SymTerm.denote, ha, hb, app2, asReal, Cmp.eval, hltE]

theorem denote_idxCons_nil (I : SymInterp) (s : List ℤ) {a : SymTerm} {i : ℤ}
    (ha : a.denote I s = some (.int i)) :
    (SymTerm.app2 .idxCons a (.const 0)).denote I s = some (.idx [i]) := by
  simp [SymTerm.denote, ha, app2, asInt, asIdx]

theorem denote_idxCons_cons (I : SymInterp) (s : List ℤ) {a b : SymTerm} {i : ℤ} {is : List ℤ}
    (ha : a.denote I s = some (.int i)) (hb : b.denote I s = some (.idx is)) :
    (SymTerm.app2 .idxCons a b).denote I s = some (.idx (i :: is)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, asIdx]

theorem denote_specElem_nil (I : SymInterp) (s : List ℤ) (name : String) (ty : SpecElemTy) :
    (SymTerm.app1 (.specElem name ty) (.const 0)).denote I s = some (I.elem name ty []) := by
  simp [SymTerm.denote, app1, asIdx]

theorem denote_specElem (I : SymInterp) (s : List ℤ) (name : String) (ty : SpecElemTy)
    {a : SymTerm} {is : List ℤ} (ha : a.denote I s = some (.idx is)) :
    (SymTerm.app1 (.specElem name ty) a).denote I s = some (I.elem name ty is) := by
  simp [SymTerm.denote, ha, app1, asIdx]

/-! ## 4. Exact integer and machine-integer rules (`lowBitsBelow`, `exactOperation`, `cvt`, `setp`) -/

theorem denote_zbin_add (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zbin .add .int) a b).denote I s = some (.int (va + vb)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, ZBin.evalInt, ZTy.holds]

theorem denote_zbin_sub (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zbin .sub .int) a b).denote I s = some (.int (va - vb)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, ZBin.evalInt, ZTy.holds]

theorem denote_zbin_mul (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zbin .mul .int) a b).denote I s = some (.int (va * vb)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, ZBin.evalInt, ZTy.holds]

theorem denote_zbin_min (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zbin .min .int) a b).denote I s = some (.int (min va vb)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, ZBin.evalInt, ZTy.holds]

theorem denote_zcmp_lt (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zcmp .lt) a b).denote I s = some (.int (if va < vb then 1 else 0)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, Cmp.eval]

/-- `Rules.lowBitsBelow`: `(a & (2^k - 1)) = a` when `0 ≤ a < 2^k` and `k ≤ w`. -/
theorem rule_lowBitsBelow (I : SymInterp) (s : List ℤ) {t : ITy} {a : SymTerm} {va : ℤ} {k : Nat}
    (ht : t.basic ≠ .s) (hk : k ≤ t.width.bits)
    (ha : a.denote I s = some (.int va)) (h0 : 0 ≤ va) (hlt : va < (2 : ℤ) ^ k) :
    (SymTerm.app2 (.ibin .and t) a (.const ((2 : ℤ) ^ k - 1))).denote I s = some (.int va) := by
  have hw : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ t.width.bits :=
    pow_le_pow_right₀ (by norm_num) hk
  have hread_a : t.read va = va := by simp [ITy.read, ht]
  have hread_m : t.read ((2 : ℤ) ^ k - 1) = (2 : ℤ) ^ k - 1 := by simp [ITy.read, ht]
  have hm0 : 0 ≤ (2 : ℤ) ^ k - 1 := by
    have : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
    omega
  have hmlt : (2 : ℤ) ^ k - 1 < (2 : ℤ) ^ t.width.bits := by omega
  have hba : bitsOf t.width va = va.toNat := by
    simp [bitsOf, Int.emod_eq_of_lt h0 (lt_of_lt_of_le hlt hw)]
  have h2k : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hbm : bitsOf t.width ((2 : ℤ) ^ k - 1) = 2 ^ k - 1 := by
    rw [bitsOf, Int.emod_eq_of_lt hm0 hmlt]
    omega
  have hand : va.toNat &&& (2 ^ k - 1) = va.toNat := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [SymTerm.denote, ha, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    hread_a, hread_m, hba, hbm, hand, Option.map_some]
  congr 2
  have hva_nat : (va.toNat : ℤ) = va := Int.toNat_of_nonneg h0
  rw [hva_nat, Int.emod_eq_of_lt h0 (lt_of_lt_of_le hlt hw)]

/-- `Rules.exactOperation` (unsigned `add`): machine `add.u_w` = exact `a + b` when it fits in `[0, 2^w)`. -/
theorem rule_ibin_add_exact (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm} {va vb : ℤ}
    (ht : t.basic ≠ .s)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (h0 : 0 ≤ va + vb) (hlt : va + vb < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.ibin .add t) a b).denote I s = some (.int (va + vb)) := by
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ht, ↓reduceIte, Option.map_some]
  rw [Int.emod_eq_of_lt h0 hlt]

/-- `Rules.exactOperation` (unsigned `mulLo`): machine `mul.lo.u_w` = exact `a * b` when it fits in `[0, 2^w)`. -/
theorem rule_ibin_mulLo_exact (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm} {va vb : ℤ}
    (ht : t.basic ≠ .s)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (h0 : 0 ≤ va * vb) (hlt : va * vb < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.ibin .mulLo t) a b).denote I s = some (.int (va * vb)) := by
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ht, ↓reduceIte, Option.map_some]
  rw [Int.emod_eq_of_lt h0 hlt]

/-- `Rules.exactOperation` (`shl` by constant `k`): `a << k = a * 2^k` when it fits in `[0, 2^w)`. -/
theorem rule_shl_exact (I : SymInterp) (s : List ℤ) {t : ITy} {a : SymTerm} {va : ℤ} {k : Nat}
    (hk : k ≤ t.width.bits)
    (ha : a.denote I s = some (.int va))
    (h0 : 0 ≤ va * (2 : ℤ) ^ k) (hlt : va * (2 : ℤ) ^ k < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.shl t) a (.const k)).denote I s = some (.int (va * (2 : ℤ) ^ k)) := by
  simp only [SymTerm.denote, ha, app2, asInt, Option.bind_some, Fn2.eval, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some]
  rw [Int.emod_eq_of_lt h0 hlt]

/-- `cvt.s64.s32` (sign-extending a non-negative 32-bit signed integer) is the identity. -/
theorem rule_cvt_sext_nonneg (I : SymInterp) (s : List ℤ) {st dt : Width} {a : SymTerm} {va : ℤ}
    (hle : st.bits ≤ dt.bits)
    (ha : a.denote I s = some (.int va)) (h0 : 0 ≤ va) (hlt : va < (2 : ℤ) ^ (st.bits - 1)) :
    (SymTerm.app1 (.cvt true st true dt dt) a).denote I s = some (.int va) := by
  have hst : (2 : ℤ) ^ (st.bits - 1) ≤ (2 : ℤ) ^ st.bits :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hdt : (2 : ℤ) ^ st.bits ≤ (2 : ℤ) ^ dt.bits :=
    pow_le_pow_right₀ (by norm_num) hle
  simp only [SymTerm.denote, ha, app1, asInt, Option.bind_some, Fn1.eval,
    Int.emod_eq_of_lt h0 (lt_of_lt_of_le hlt hst), toSigned, not_le.mpr hlt, ↓reduceIte,
    Int.emod_eq_of_lt h0 (lt_of_lt_of_le (lt_of_lt_of_le hlt hst) hdt), ne_eq, not_true_eq_false,
    and_false, Option.map_some]

/-- Signed `setp.lt.s_w a b` agrees with exact integer `a < b` when both operands lie below `2^(w-1)`. -/
theorem rule_setp_lt_s_nonneg (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha_lt : va < (2 : ℤ) ^ (w.bits - 1)) (hb_lt : vb < (2 : ℤ) ^ (w.bits - 1)) :
    (SymTerm.app2 (.setp .lt ⟨.s, w⟩) a b).denote I s = some (.int (if va < vb then 1 else 0)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, toSigned,
    not_le.mpr ha_lt, not_le.mpr hb_lt, Cmp.eval]

/-! ## 5. Certified rewrite rules on reals (`expNeg`, `powUnroll`, `commonDivisor`, etc.) -/

/-- `SpecEquivalence.expNeg` (C14): `exp (-a) = 1 / exp a` for finite `a`. -/
theorem rule_expNeg (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) :
    (SymTerm.app1 (.real .exp) (.app1 (.real .neg) a)).denote I s =
      (SymTerm.app2 (.real .div) (.app1 (.real .ofInt) (.const 1)) (.app1 (.real .exp) a)).denote I s := by
  rw [denote_real_exp I s (denote_real_neg I s ha),
    denote_real_div I s (denote_real_ofInt I s rfl) (denote_real_exp I s ha)]
  simp [Real.exp_neg, one_div]

/-- `SpecEquivalence.expSub` (C14): `exp (a - b) = exp a / exp b` for finite `a, b`. -/
theorem rule_expSub (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app1 (.real .exp) (.app2 (.real .sub) a b)).denote I s =
      (SymTerm.app2 (.real .div) (.app1 (.real .exp) a) (.app1 (.real .exp) b)).denote I s := by
  rw [denote_real_exp I s (denote_real_sub I s ha hb),
    denote_real_div I s (denote_real_exp I s ha) (denote_real_exp I s hb)]
  simp [Real.exp_sub]

/-- `SpecEquivalence.powUnroll` (C17): `a ^ 2 = a * a` for finite `a`. -/
theorem rule_powUnroll_two (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) :
    (SymTerm.app1 (.real (.pow 2)) a).denote I s =
      (SymTerm.app2 (.real .mul) a a).denote I s := by
  rw [denote_real_pow I s 2 ha, denote_real_mul I s ha ha]
  simp [sq]

/-- `SpecEquivalence.commonDivisor`: `a / d + b / d = (a + b) / d` for finite `a, b, d`. -/
theorem rule_commonDivisor (I : SymInterp) (s : List ℤ) {a b d : SymTerm} {ra rb rd : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb)))
    (hd : d.denote I s = some (.real (ofReal rd))) :
    (SymTerm.app2 (.real .add) (.app2 (.real .div) a d) (.app2 (.real .div) b d)).denote I s =
      (SymTerm.app2 (.real .div) (.app2 (.real .add) a b) d).denote I s := by
  rw [denote_real_add I s (denote_real_div I s ha hd) (denote_real_div I s hb hd),
    denote_real_div I s (denote_real_add I s ha hb) hd]
  simp [add_div]

/-! ## 6. Certified reduction & fold rules (`maskedPrefix`, `flattenNestedSums`, `xorPerm`, `foldInduction`) -/

/-- `SpecEquivalence.maskedPrefix` (C19):
`Σ_{j ∈ [lo, hi)} (j < D ? f j : 0) = Σ_{j ∈ [lo, min hi D)} f j` (exact over `Finset.Ico`). -/
theorem finset_sum_Ico_ite_lt (l h D : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, if j < D then f j else 0) =
      ∑ j ∈ Finset.Ico l (min h D), f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
  tauto

/-- `SpecEquivalence.maskedPrefix` lifted to `SymTerm.denote`: works for ANY condition `cond`
that evaluates to `(if j < D then 1 else 0)` on `[lo, hi)` (covering both `zcmp.lt` and exact
`setp.lt.s32` / `setp.lt.s64`). -/
theorem rule_maskedPrefix_radd (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi D cond body : SymTerm} {l h d : ℤ} (f : ℤ → ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hD : D.denote I s = some (.int d))
    (hcond : ∀ j ∈ Finset.Ico l h, cond.denote I (j :: s) = some (.int (if j < d then 1 else 0)))
    (hbody : ∀ j ∈ Finset.Ico l (min h d), body.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app3 (.reduce .radd k) lo hi
        (.app3 .selp cond body (.app1 (.real .ofInt) (.const 0)))).denote I s =
      (SymTerm.app3 (.reduce .radd k) lo (.app2 (.zbin .min .int) hi D) body).denote I s := by
  have h_lhs : (SymTerm.app3 (.reduce .radd k) lo hi
      (.app3 .selp cond body (.app1 (.real .ofInt) (.const 0)))).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l h, if j < d then f j else 0))) := by
    apply denote_reduce_radd_ofReal I s k (fun j => if j < d then f j else 0) hlo hhi
    intro j hj
    have hc := hcond j hj
    by_cases hlt : j < d
    · simp only [hlt, ↓reduceIte] at hc ⊢
      rw [denote_selp_true I (j :: s) hc]
      exact hbody j (by
        simp only [Finset.mem_Ico] at hj ⊢
        exact ⟨hj.1, lt_min hj.2 hlt⟩)
    · simp only [hlt, ↓reduceIte] at hc ⊢
      rw [denote_selp_false I (j :: s) hc (by omega)]
      simpa using denote_real_ofInt I (j :: s) (denote_const I (j :: s) 0)
  have h_rhs : (SymTerm.app3 (.reduce .radd k) lo (.app2 (.zbin .min .int) hi D) body).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l (min h d), f j))) := by
    exact denote_reduce_radd_ofReal I s k f hlo (denote_zbin_min I s hhi hD) hbody
  rw [h_lhs, h_rhs, finset_sum_Ico_ite_lt]

/-- `Egglog.flattenReductions` / `BlockReductionFolds`:
Flattening a 2D constant-extent sum `Σ_{i ∈ [0, M)} Σ_{j ∈ [0, N)} f(i, j) = Σ_{k ∈ [0, M*N)} f(k / N, k % N)`
for `0 ≤ M` and `0 < N`. -/
theorem finset_sum_Ico_flatten {M N : ℤ} (_hM : 0 ≤ M) (hN : 0 < N) (f : ℤ → ℤ → ℝ) :
    (∑ i ∈ Finset.Ico 0 M, ∑ j ∈ Finset.Ico 0 N, f i j) =
      ∑ k ∈ Finset.Ico 0 (M * N), f (k / N) (k % N) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p : ℤ × ℤ => p.1 * N + p.2) (fun k => (k / N, k % N))
    ?hi ?hj ?left ?right ?h
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp ⊢
    constructor
    · nlinarith
    · nlinarith
  · intro k hk
    simp only [Finset.mem_product, Finset.mem_Ico] at hk ⊢
    refine ⟨⟨Int.ediv_nonneg hk.1 hN.le, ?_⟩, ⟨Int.emod_nonneg k (ne_of_gt hN), Int.emod_lt_of_pos k hN⟩⟩
    have hdiv := Int.emod_add_mul_ediv k N
    have hmod0 := Int.emod_nonneg k (ne_of_gt hN)
    nlinarith
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp
    ext
    · simp only
      rw [mul_comm p.1 N, Int.mul_add_ediv_left _ _ (ne_of_gt hN), Int.ediv_eq_zero_of_lt hp.2.1 hp.2.2, add_zero]
    · simp only
      rw [mul_comm p.1 N, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hp.2.1 hp.2.2]
  · intro k _
    simp only
    have hdiv := Int.emod_add_mul_ediv k N
    linarith
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp
    rw [mul_comm p.1 N, Int.mul_add_ediv_left _ _ (ne_of_gt hN), Int.ediv_eq_zero_of_lt hp.2.1 hp.2.2, add_zero,
      Int.mul_add_emod_self_left, Int.emod_eq_of_lt hp.2.1 hp.2.2]

/-- `NORMAL_FORM.md` R1 Orientation / Warp-shuffle XOR butterfly:
XOR by `c < 2^b` permutes `[0, 2^b)`, leaving any `Finset.Ico 0 (2^b)` sum invariant. -/
theorem finset_sum_Ico_xor_perm (b : Nat) {c : Nat} (hc : c < 2 ^ b) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ b), f ((j.toNat ^^^ c : Nat) : ℤ)) =
      ∑ j ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ b), f j := by
  have h2b : ((2 ^ b : ℕ) : ℤ) = (2 : ℤ) ^ b := by push_cast; rfl
  refine Finset.sum_nbij' (fun j => ((j.toNat ^^^ c : Nat) : ℤ)) (fun j => ((j.toNat ^^^ c : Nat) : ℤ))
    ?hi ?hj ?left ?right ?h
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hj_lt : j.toNat < 2 ^ b := by omega
    have hxor : j.toNat ^^^ c < 2 ^ b := Nat.xor_lt_two_pow hj_lt hc
    exact_mod_cast hxor
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hj_lt : j.toNat < 2 ^ b := by omega
    have hxor : j.toNat ^^^ c < 2 ^ b := Nat.xor_lt_two_pow hj_lt hc
    exact_mod_cast hxor
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    simp [Int.toNat_natCast, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Int.toNat_of_nonneg hj.1]
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    simp [Int.toNat_natCast, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Int.toNat_of_nonneg hj.1]
  · intro j _; rfl

/-- `FoldInvariant` inductive sum rule: any loop recurrence `F 0 = 0`, `F (k + 1) = F k + step k`
evaluates to `∑ j ∈ Finset.Ico 0 n, step j`. -/
theorem fold_radd_induction (F : ℕ → ℝ) (step : ℤ → ℝ)
    (h0 : F 0 = 0) (hstep : ∀ k : ℕ, F (k + 1) = F k + step (k : ℤ)) (n : ℕ) :
    F n = ∑ j ∈ Finset.Ico (0 : ℤ) (n : ℤ), step j := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [hstep k, ih, Nat.cast_add, Nat.cast_one]
    have hIco : Finset.Ico (0 : ℤ) ((k : ℤ) + 1) = insert (k : ℤ) (Finset.Ico (0 : ℤ) (k : ℤ)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : (k : ℤ) ∉ Finset.Ico (0 : ℤ) (k : ℤ) := by simp
    rw [hIco, Finset.sum_insert hnot, add_comm]

/-! ## 7. Extended-real (`rmax` / `-∞`), Softmax, GeGLU, DyT, and additional integer/reduction rules -/

theorem denote_int_eq {I : SymInterp} {s : List ℤ} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (h : va = vb) : a.denote I s = b.denote I s := by
  rw [ha, hb, h]

theorem denote_real_abs (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) :
    (SymTerm.app1 (.real .abs) a).denote I s = some (.real (ofReal |r|)) := by
  simp [SymTerm.denote, ha, app1, asReal]

theorem denote_real_tanh (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) :
    (SymTerm.app1 (.real .tanh) a).denote I s = some (.real (ofReal (Real.tanh r))) := by
  simp [SymTerm.denote, ha, app1, asReal]

theorem denote_real_log (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) (hr : 0 < r) :
    (SymTerm.app1 (.real .log) a).denote I s = some (.real (ofReal (Real.log r))) := by
  simp [SymTerm.denote, ha, app1, asReal, realUnary_log_ofReal hr]

theorem denote_real_pi (I : SymInterp) (s : List ℤ) (a : SymTerm) :
    (SymTerm.app1 (.real .pi) a).denote I s = some (.real (ofReal Real.pi)) := by
  simp [SymTerm.denote, app1]

theorem denote_real_negInf (I : SymInterp) (s : List ℤ) (a : SymTerm) :
    (SymTerm.app1 (.real .negInf) a).denote I s = some (.real ⊥) := by
  simp [SymTerm.denote, app1]

theorem denote_real_posInf (I : SymInterp) (s : List ℤ) (a : SymTerm) :
    (SymTerm.app1 (.real .posInf) a).denote I s = some (.real ⊤) := by
  simp [SymTerm.denote, app1]

theorem denote_real_sub_negInf_ofReal (I : SymInterp) (s : List ℤ) {a b : SymTerm} {rb : ℝ}
    (ha : a.denote I s = some (.real ⊥))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .sub) a b).denote I s = some (.real ⊥) := by
  simp [SymTerm.denote, ha, hb, app2, asReal, realBinary, addE]

theorem denote_real_exp_negInf (I : SymInterp) (s : List ℤ) {a : SymTerm}
    (ha : a.denote I s = some (.real ⊥)) :
    (SymTerm.app1 (.real .exp) a).denote I s = some (.real (ofReal 0)) := by
  simp [SymTerm.denote, ha, app1, asReal, realUnary]

theorem denote_real_sub_ite_ofReal_bot (I : SymInterp) (s : List ℤ) {a b : SymTerm}
    {P : Prop} [Decidable P] {ra rb : ℝ}
    (ha : a.denote I s = some (.real (if P then ofReal ra else ⊥)))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .sub) a b).denote I s =
      some (.real (if P then ofReal (ra - rb) else ⊥)) := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at ha ⊢
    exact denote_real_sub I s ha hb
  · simp only [hP, ↓reduceIte] at ha ⊢
    exact denote_real_sub_negInf_ofReal I s ha hb

theorem denote_real_exp_ite_ofReal_bot (I : SymInterp) (s : List ℤ) {a : SymTerm}
    {P : Prop} [Decidable P] {r : ℝ}
    (ha : a.denote I s = some (.real (if P then ofReal r else ⊥))) :
    (SymTerm.app1 (.real .exp) a).denote I s =
      some (.real (ofReal (if P then Real.exp r else 0))) := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at ha ⊢
    exact denote_real_exp I s ha
  · simp only [hP, ↓reduceIte] at ha ⊢
    exact denote_real_exp_negInf I s ha

/-- General masked-prefix collapse for `reduce .radd`: any body denoting `if j < d then f j else 0`
over `[l, h)` collapses to `∑ j ∈ Finset.Ico l (min h d), f j`. -/
theorem denote_reduce_radd_ite_lt (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi body : SymTerm} {l h d : ℤ} (f : ℤ → ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hbody : ∀ j ∈ Finset.Ico l h,
      body.denote I (j :: s) = some (.real (ofReal (if j < d then f j else 0)))) :
    (SymTerm.app3 (.reduce .radd k) lo hi body).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l (min h d), f j))) := by
  rw [← finset_sum_Ico_ite_lt l h d f]
  exact denote_reduce_radd_ofReal I s k (fun j => if j < d then f j else 0) hlo hhi hbody

theorem denote_real_max (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .max) a b).denote I s = some (.real (ofReal (max ra rb))) := by
  simp only [SymTerm.denote, ha, hb, app2, asReal, Option.bind_some, realBinary, Option.map_some]
  congr 2

theorem denote_real_min (I : SymInterp) (s : List ℤ) {a b : SymTerm} {ra rb : ℝ}
    (ha : a.denote I s = some (.real (ofReal ra)))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .min) a b).denote I s = some (.real (ofReal (min ra rb))) := by
  simp only [SymTerm.denote, ha, hb, app2, asReal, Option.bind_some, realBinary, Option.map_some]
  congr 2

theorem denote_zbin_max (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zbin .max .int) a b).denote I s = some (.int (max va vb)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, ZBin.evalInt, ZTy.holds]

theorem denote_zbin_ediv (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zbin .ediv .int) a b).denote I s = some (.int (va / vb)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, ZBin.evalInt, ZTy.holds]

theorem denote_zbin_emod (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zbin .emod .int) a b).denote I s = some (.int (va % vb)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, ZBin.evalInt, ZTy.holds]

theorem denote_pnot (I : SymInterp) (s : List ℤ) {a : SymTerm} {va : ℤ}
    (ha : a.denote I s = some (.int va)) :
    (SymTerm.app1 .pnot a).denote I s = some (.int (1 - va)) := by
  simp [SymTerm.denote, ha, app1, asInt, Fn1.eval]

theorem denote_pbin_and (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.pbin .and) a b).denote I s = some (.int (if va = 1 ∧ vb = 1 then 1 else 0)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, pbinKleene, Fn2.eval]

theorem denote_pbin_or (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.pbin .or) a b).denote I s = some (.int (if va = 1 ∨ vb = 1 then 1 else 0)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, pbinKleene, Fn2.eval]

/-- `Rules.exactOperation` (unsigned `sub`): machine `sub.u_w` = exact `a - b` when it fits in `[0, 2^w)`. -/
theorem rule_ibin_sub_exact (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm} {va vb : ℤ}
    (ht : t.basic ≠ .s)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (h0 : 0 ≤ va - vb) (hlt : va - vb < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.ibin .sub t) a b).denote I s = some (.int (va - vb)) := by
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ht, ↓reduceIte, Option.map_some]
  rw [Int.emod_eq_of_lt h0 hlt]

/-- `Rules.exactOperation` (`mul.wide.u_w`): `mul.wide` = exact `va * vb` when `w ≠ w64` and it fits in `[0, 2^(2w))`. -/
theorem rule_mulWide_exact (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm} {va vb : ℤ}
    (ht : t.basic ≠ .s) (hw : t.width ≠ .w64)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (h0 : 0 ≤ va * vb) (hlt : va * vb < (2 : ℤ) ^ t.width.dbl.bits) :
    (SymTerm.app2 (.mulWide t) a b).denote I s = some (.int (va * vb)) := by
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval,
    ITy.read, ht, hw, ↓reduceIte, Option.map_some]
  rw [Int.emod_eq_of_lt h0 hlt]

/-- `cvt.u_dt.u_st` (unsigned zero-extension) is the identity when `0 ≤ va < 2^st` and `st ≤ dt`. -/
theorem rule_cvt_zext (I : SymInterp) (s : List ℤ) {st dt : Width} {a : SymTerm} {va : ℤ}
    (hle : st.bits ≤ dt.bits)
    (ha : a.denote I s = some (.int va)) (h0 : 0 ≤ va) (hlt : va < (2 : ℤ) ^ st.bits) :
    (SymTerm.app1 (.cvt false st false dt dt) a).denote I s = some (.int va) := by
  have hdt : (2 : ℤ) ^ st.bits ≤ (2 : ℤ) ^ dt.bits := pow_le_pow_right₀ (by norm_num) hle
  simp only [SymTerm.denote, ha, app1, asInt, Option.bind_some, Fn1.eval,
    Int.emod_eq_of_lt h0 hlt, Int.emod_eq_of_lt h0 (lt_of_lt_of_le hlt hdt),
    Bool.false_eq_true, false_and, ↓reduceIte, Option.map_some]

/-- Unsigned `setp.lt.u_w a b` agrees with exact integer `a < b`. -/
theorem rule_setp_lt_u_exact (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.setp .lt ⟨.u, w⟩) a b).denote I s = some (.int (if va < vb then 1 else 0)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, Cmp.eval]

/-- `reduce .rmax` evaluates to `Finset.sup` over `ExtReal ℝ`. -/
theorem denote_reduce_rmax (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi body : SymTerm} {l h : ℤ} (f : ℤ → ExtReal ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hbody : ∀ j ∈ Finset.Ico l h, body.denote I (j :: s) = some (.real (f j))) :
    (SymTerm.app3 (.reduce .rmax k) lo hi body).denote I s =
      some (.real ((Finset.Ico l h).sup f)) := by
  simp only [SymTerm.denote, hlo, hhi, Option.bind_some, asInt, reduceValues]
  have hev : everyValued (Finset.Ico l h) (fun j => (body.denote I (j :: s)).bind asReal) =
      some (fun j => ((body.denote I (j :: s)).bind asReal).getD default) := by
    unfold everyValued
    have hall : ∀ j ∈ Finset.Ico l h, ((body.denote I (j :: s)).bind asReal).isSome = true := by
      intro j hj; simp [hbody j hj, asReal]
    exact ite_eq_left_iff.mpr fun h => (h hall).elim
  rw [hev]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  refine Finset.sup_congr rfl fun j hj => ?_
  simp [hbody j hj, asReal]

private theorem finset_sup'_ofReal (S : Finset ℤ) (hne : S.Nonempty) (f : ℤ → ℝ) :
    S.sup' hne (fun j => ofReal (f j)) = ofReal (S.sup' hne f) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, ih]
    rfl

/-- On a nonempty range `[l, h)`, `reduce .rmax` of finite reals `f j` denotes the finite real `sup' f`. -/
theorem denote_reduce_rmax_ofReal (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi body : SymTerm} {l h : ℤ} (f : ℤ → ℝ) (hlh : l < h)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hbody : ∀ j ∈ Finset.Ico l h, body.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app3 (.reduce .rmax k) lo hi body).denote I s =
      some (.real (ofReal ((Finset.Ico l h).sup' (Finset.nonempty_Ico.mpr hlh) f))) := by
  rw [denote_reduce_rmax I s k (fun j => ofReal (f j)) hlo hhi hbody]
  congr 2
  have hne : (Finset.Ico l h).Nonempty := Finset.nonempty_Ico.mpr hlh
  rw [← Finset.sup'_eq_sup hne]
  exact finset_sup'_ofReal (Finset.Ico l h) hne f

/-- `SpecEquivalence.maskedPrefix` for `rmax` over `ExtReal ℝ` (`⊥ = -∞` is the identity of `sup`):
`sup_{j ∈ [l, h)} (j < D ? f j : -∞) = sup_{j ∈ [l, min h D)} f j`. -/
theorem finset_sup_Ico_ite_lt (l h D : ℤ) (f : ℤ → ExtReal ℝ) :
    ((Finset.Ico l h).sup fun j => if j < D then f j else ⊥) =
      (Finset.Ico l (min h D)).sup f := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    by_cases hlt : j < D
    · simp only [hlt, ↓reduceIte]
      refine Finset.le_sup (f := f) ?_
      simp only [Finset.mem_Ico, lt_min_iff] at hj ⊢
      exact ⟨hj.1, hj.2, hlt⟩
    · simp [hlt]
  · refine Finset.sup_le fun j hj => ?_
    simp only [Finset.mem_Ico, lt_min_iff] at hj
    have hmem : j ∈ Finset.Ico l h := Finset.mem_Ico.mpr ⟨hj.1, hj.2.1⟩
    calc f j = (if j < D then f j else ⊥) := by simp [hj.2.2]
      _ ≤ (Finset.Ico l h).sup (fun j => if j < D then f j else ⊥) :=
        Finset.le_sup (f := fun j => if j < D then f j else ⊥) hmem

/-- `SpecEquivalence.maskedPrefix` for `reduce .rmax` lifted to `SymTerm.denote`. -/
theorem rule_maskedPrefix_rmax (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi D cond body negArg : SymTerm} {l h d : ℤ} (f : ℤ → ExtReal ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hD : D.denote I s = some (.int d))
    (hcond : ∀ j ∈ Finset.Ico l h, cond.denote I (j :: s) = some (.int (if j < d then 1 else 0)))
    (hbody : ∀ j ∈ Finset.Ico l (min h d), body.denote I (j :: s) = some (.real (f j))) :
    (SymTerm.app3 (.reduce .rmax k) lo hi
        (.app3 .selp cond body (.app1 (.real .negInf) negArg))).denote I s =
      (SymTerm.app3 (.reduce .rmax k) lo (.app2 (.zbin .min .int) hi D) body).denote I s := by
  have h_lhs : (SymTerm.app3 (.reduce .rmax k) lo hi
      (.app3 .selp cond body (.app1 (.real .negInf) negArg))).denote I s =
      some (.real ((Finset.Ico l h).sup fun j => if j < d then f j else ⊥)) := by
    apply denote_reduce_rmax I s k (fun j => if j < d then f j else ⊥) hlo hhi
    intro j hj
    have hc := hcond j hj
    by_cases hlt : j < d
    · simp only [hlt, ↓reduceIte] at hc ⊢
      rw [denote_selp_true I (j :: s) hc]
      exact hbody j (by
        simp only [Finset.mem_Ico] at hj ⊢
        exact ⟨hj.1, lt_min hj.2 hlt⟩)
    · simp only [hlt, ↓reduceIte] at hc ⊢
      rw [denote_selp_false I (j :: s) hc (by omega)]
      exact denote_real_negInf I (j :: s) negArg
  have h_rhs : (SymTerm.app3 (.reduce .rmax k) lo (.app2 (.zbin .min .int) hi D) body).denote I s =
      some (.real ((Finset.Ico l (min h d)).sup f)) :=
    denote_reduce_rmax I s k f hlo (denote_zbin_min I s hhi hD) hbody
  rw [h_lhs, h_rhs, finset_sup_Ico_ite_lt]

/-- Safe-softmax / online-softmax shift cancellation:
`exp (x - m) / (∑ j ∈ keys, exp (f j - m)) = exp x / (∑ j ∈ keys, exp (f j))`. -/
theorem softmax_shift_cancel (keys : Finset ℤ) (x m : ℝ) (f : ℤ → ℝ) :
    Real.exp (x - m) / (∑ j ∈ keys, Real.exp (f j - m)) =
      Real.exp x / (∑ j ∈ keys, Real.exp (f j)) := by
  have hsum : (∑ j ∈ keys, Real.exp (f j - m)) = (∑ j ∈ keys, Real.exp (f j)) / Real.exp m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => Real.exp_sub (f j) m
  rw [Real.exp_sub x m, hsum]
  have hm : Real.exp m ≠ 0 := ne_of_gt (Real.exp_pos m)
  rw [div_div_div_cancel_right₀ hm]

/-- `Egglog.flattenReductions` / `BlockReductionFolds` for `rmax` over `ExtReal ℝ`. -/
theorem finset_sup_Ico_flatten {M N : ℤ} (_hM : 0 ≤ M) (hN : 0 < N) (f : ℤ → ℤ → ExtReal ℝ) :
    ((Finset.Ico 0 M).sup fun i => (Finset.Ico 0 N).sup fun j => f i j) =
      (Finset.Ico 0 (M * N)).sup fun k => f (k / N) (k % N) := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi => Finset.sup_le fun j hj => ?_
    simp only [Finset.mem_Ico] at hi hj
    have hmem : i * N + j ∈ Finset.Ico 0 (M * N) := by
      simp only [Finset.mem_Ico]; constructor <;> nlinarith
    have hdiv : (i * N + j) / N = i := by
      rw [mul_comm i N, Int.mul_add_ediv_left _ _ (ne_of_gt hN), Int.ediv_eq_zero_of_lt hj.1 hj.2, add_zero]
    have hmod : (i * N + j) % N = j := by
      rw [mul_comm i N, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hj.1 hj.2]
    calc f i j = f ((i * N + j) / N) ((i * N + j) % N) := by rw [hdiv, hmod]
      _ ≤ (Finset.Ico 0 (M * N)).sup (fun k => f (k / N) (k % N)) :=
        Finset.le_sup (f := fun k => f (k / N) (k % N)) hmem
  · refine Finset.sup_le fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hdiv_eq := Int.emod_add_mul_ediv k N
    have hmod0 := Int.emod_nonneg k (ne_of_gt hN)
    have hmodlt := Int.emod_lt_of_pos k hN
    have hi : k / N ∈ Finset.Ico 0 M := by
      simp only [Finset.mem_Ico]
      refine ⟨Int.ediv_nonneg hk.1 hN.le, ?_⟩
      nlinarith
    have hj : k % N ∈ Finset.Ico 0 N := Finset.mem_Ico.mpr ⟨hmod0, hmodlt⟩
    exact le_trans (Finset.le_sup (f := fun j => f (k / N) j) hj)
      (Finset.le_sup (f := fun i => (Finset.Ico 0 N).sup fun j => f i j) hi)

/-- `NORMAL_FORM.md` R1 Orientation / Warp-shuffle XOR butterfly for `rmax` over `ExtReal ℝ`. -/
theorem finset_sup_Ico_xor_perm (b : Nat) {c : Nat} (hc : c < 2 ^ b) (f : ℤ → ExtReal ℝ) :
    ((Finset.Ico (0 : ℤ) ((2 : ℤ) ^ b)).sup fun j => f ((j.toNat ^^^ c : Nat) : ℤ)) =
      (Finset.Ico (0 : ℤ) ((2 : ℤ) ^ b)).sup f := by
  have h2b : ((2 ^ b : ℕ) : ℤ) = (2 : ℤ) ^ b := by push_cast; rfl
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have hj_lt : j.toNat < 2 ^ b := by omega
    have hxor : j.toNat ^^^ c < 2 ^ b := Nat.xor_lt_two_pow hj_lt hc
    have hmem : ((j.toNat ^^^ c : Nat) : ℤ) ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ b) :=
      Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast hxor⟩
    exact Finset.le_sup (f := f) hmem
  · refine Finset.sup_le fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have hj_lt : j.toNat < 2 ^ b := by omega
    have hxor : j.toNat ^^^ c < 2 ^ b := Nat.xor_lt_two_pow hj_lt hc
    have hmem : ((j.toNat ^^^ c : Nat) : ℤ) ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ b) :=
      Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast hxor⟩
    have hinv : (((((j.toNat ^^^ c : Nat) : ℤ).toNat ^^^ c) : Nat) : ℤ) = j := by
      simp [Int.toNat_natCast, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Int.toNat_of_nonneg hj.1]
    calc f j = f (((((j.toNat ^^^ c : Nat) : ℤ).toNat ^^^ c) : Nat) : ℤ) := by rw [hinv]
      _ ≤ (Finset.Ico (0 : ℤ) ((2 : ℤ) ^ b)).sup (fun j => f ((j.toNat ^^^ c : Nat) : ℤ)) :=
        Finset.le_sup (f := fun j => f ((j.toNat ^^^ c : Nat) : ℤ)) hmem

/-- `FoldInvariant` inductive running-max rule over `ExtReal ℝ`. -/
theorem fold_rmax_induction (F : ℕ → ExtReal ℝ) (step : ℤ → ExtReal ℝ)
    (h0 : F 0 = ⊥) (hstep : ∀ k : ℕ, F (k + 1) = max (F k) (step (k : ℤ))) (n : ℕ) :
    F n = (Finset.Ico (0 : ℤ) (n : ℤ)).sup step := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [hstep k, ih, Nat.cast_add, Nat.cast_one]
    have hIco : Finset.Ico (0 : ℤ) ((k : ℤ) + 1) = insert (k : ℤ) (Finset.Ico (0 : ℤ) (k : ℤ)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sup_insert]
    exact max_comm _ _

/-- General inductive rolling steps for `Finset.Ico` sums of arbitrary arity. -/
theorem finset_sum_Ico_singleton (l : ℤ) (f : ℤ → ℝ) :
    f l = ∑ j ∈ Finset.Ico l (l + 1), f j := by
  have hIco : Finset.Ico l (l + 1) = {l} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hIco, Finset.sum_singleton]

theorem finset_sum_Ico_step_top {l h : ℤ} (hle : l ≤ h) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, f j) + f h = ∑ j ∈ Finset.Ico l (h + 1), f j := by
  have hIco : Finset.Ico l (h + 1) = insert h (Finset.Ico l h) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp), add_comm]

theorem finset_sum_Ico_shift (l h d : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, f (j + d)) = ∑ j ∈ Finset.Ico (l + d) (h + d), f j := by
  refine Finset.sum_nbij' (· + d) (· - d) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro j _; omega
  · intro j _; omega
  · intro j _; rfl

/-! ## 10. Raw PTX-memory view lifting & signed exact machine-integer rules -/

/-- Memory cell `(addr, w)` in `I` holds raw bits whose IEEE decode under `fmt` is finite real `r`. -/
def CellDecodesTo (I : SymInterp) (w : Width) (fmt : Spec.Numerics.FloatFormat) (addr : ℤ) (r : ℝ) : Prop :=
  ∃ z : ℤ, I.var (.initCell addr w) = some (.int z) ∧ FP.ofBits (𝕜 := ℝ) fmt z = some (ofReal r)

/-- Certified memory-view lifting rule (`norm.lift`): replaces raw `decodeFloat fmt (initCell w a)`
with its decoded real tensor value once `a` evaluates to an address covered by a `CellDecodesTo` view. -/
theorem denote_decodeFloat_initCell_view (I : SymInterp) (s : List ℤ)
    (fmt : Spec.Numerics.FloatFormat) (w : Width) {a : SymTerm} {addr : ℤ} {r : ℝ}
    (ha : a.denote I s = some (.int addr))
    (hview : CellDecodesTo I w fmt addr r) :
    (SymTerm.app1 (.decodeFloat fmt) (SymTerm.app1 (.initCell w) a)).denote I s =
      some (.real (ofReal r)) := by
  rcases hview with ⟨z, hcell, hdec⟩
  simp [SymTerm.denote, ha, app1, asInt, hcell, hdec]

/-- `cvt.{u,s}dt.sst` on a non-negative signed value `< 2^(st.bits - 1)` is the identity for any `sd`. -/
theorem rule_cvt_sext_nonneg_any (I : SymInterp) (s : List ℤ) {st dt : Width} {sd : Bool}
    {a : SymTerm} {va : ℤ}
    (hle : st.bits ≤ dt.bits)
    (ha : a.denote I s = some (.int va)) (h0 : 0 ≤ va) (hlt : va < (2 : ℤ) ^ (st.bits - 1)) :
    (SymTerm.app1 (.cvt true st sd dt dt) a).denote I s = some (.int va) := by
  have hst : (2 : ℤ) ^ (st.bits - 1) ≤ (2 : ℤ) ^ st.bits :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hdt : (2 : ℤ) ^ st.bits ≤ (2 : ℤ) ^ dt.bits :=
    pow_le_pow_right₀ (by norm_num) hle
  simp only [SymTerm.denote, ha, app1, asInt, Option.bind_some, Fn1.eval,
    Int.emod_eq_of_lt h0 (lt_of_lt_of_le hlt hst), toSigned, not_le.mpr hlt, ↓reduceIte,
    Int.emod_eq_of_lt h0 (lt_of_lt_of_le (lt_of_lt_of_le hlt hst) hdt), ne_eq, not_true_eq_false,
    and_false, Option.map_some]

/-- Signed `add.s_w` = exact `va + vb` when operands lie in `[0, 2^(w-1))` and sum fits in `[0, 2^w)`. -/
theorem rule_ibin_add_s_exact (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha0 : 0 ≤ va) (haLt : va < (2 : ℤ) ^ (w.bits - 1))
    (hb0 : 0 ≤ vb) (hbLt : vb < (2 : ℤ) ^ (w.bits - 1))
    (hsum : va + vb < (2 : ℤ) ^ w.bits) :
    (SymTerm.app2 (.ibin .add ⟨.s, w⟩) a b).denote I s = some (.int (va + vb)) := by
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ↓reduceIte, toSigned, not_le.mpr haLt, not_le.mpr hbLt, Option.map_some]
  rw [Int.emod_eq_of_lt (by omega) hsum]

/-- Signed `sub.s_w` = exact `va - vb` when operands lie in `[0, 2^(w-1))` and `0 ≤ va - vb < 2^w`. -/
theorem rule_ibin_sub_s_exact (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (haLt : va < (2 : ℤ) ^ (w.bits - 1)) (hbLt : vb < (2 : ℤ) ^ (w.bits - 1))
    (h0 : 0 ≤ va - vb) (hdiff : va - vb < (2 : ℤ) ^ w.bits) :
    (SymTerm.app2 (.ibin .sub ⟨.s, w⟩) a b).denote I s = some (.int (va - vb)) := by
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ↓reduceIte, toSigned, not_le.mpr haLt, not_le.mpr hbLt, Option.map_some]
  rw [Int.emod_eq_of_lt h0 hdiff]

/-- Signed `mul.lo.s_w` = exact `va * vb` when operands lie in `[0, 2^(w-1))` and product fits in `[0, 2^w)`. -/
theorem rule_ibin_mulLo_s_exact (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha0 : 0 ≤ va) (haLt : va < (2 : ℤ) ^ (w.bits - 1))
    (hb0 : 0 ≤ vb) (hbLt : vb < (2 : ℤ) ^ (w.bits - 1))
    (hprod : va * vb < (2 : ℤ) ^ w.bits) :
    (SymTerm.app2 (.ibin .mulLo ⟨.s, w⟩) a b).denote I s = some (.int (va * vb)) := by
  have h0 : 0 ≤ va * vb := mul_nonneg ha0 hb0
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ↓reduceIte, toSigned, not_le.mpr haLt, not_le.mpr hbLt, Option.map_some]
  rw [Int.emod_eq_of_lt h0 hprod]

/-- Signed `div.s_w` = exact `va / vb` when `0 ≤ va < 2^(w-1)` and `0 < vb < 2^(w-1)`. -/
theorem rule_ibin_div_s_exact (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha0 : 0 ≤ va) (haLt : va < (2 : ℤ) ^ (w.bits - 1))
    (hbPos : 0 < vb) (hbLt : vb < (2 : ℤ) ^ (w.bits - 1)) :
    (SymTerm.app2 (.ibin .div ⟨.s, w⟩) a b).denote I s = some (.int (va / vb)) := by
  have hw : (2 : ℤ) ^ (w.bits - 1) ≤ (2 : ℤ) ^ w.bits :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hvb0 : vb ≠ 0 := ne_of_gt hbPos
  have hvb1 : vb ≠ -1 := by omega
  have hq0 : 0 ≤ va / vb := Int.ediv_nonneg ha0 hbPos.le
  have hqLt : va / vb < (2 : ℤ) ^ w.bits :=
    lt_of_le_of_lt (Int.ediv_le_self vb ha0) (lt_of_lt_of_le haLt hw)
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ↓reduceIte, toSigned, not_le.mpr haLt, not_le.mpr hbLt, hvb0, hvb1, and_false,
    or_self, Int.tdiv_eq_ediv_of_nonneg ha0, Option.map_some]
  rw [Int.emod_eq_of_lt hq0 hqLt]

/-- Signed `rem.s_w` = exact `va % vb` when `0 ≤ va < 2^(w-1)` and `0 < vb < 2^(w-1)`. -/
theorem rule_ibin_rem_s_exact (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha0 : 0 ≤ va) (haLt : va < (2 : ℤ) ^ (w.bits - 1))
    (hbPos : 0 < vb) (hbLt : vb < (2 : ℤ) ^ (w.bits - 1)) :
    (SymTerm.app2 (.ibin .rem ⟨.s, w⟩) a b).denote I s = some (.int (va % vb)) := by
  have hw : (2 : ℤ) ^ (w.bits - 1) ≤ (2 : ℤ) ^ w.bits :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hvb0 : vb ≠ 0 := ne_of_gt hbPos
  have hvb1 : vb ≠ -1 := by omega
  have hr0 : 0 ≤ va % vb := Int.emod_nonneg va hvb0
  have hrLt : va % vb < (2 : ℤ) ^ w.bits :=
    lt_trans (Int.emod_lt_of_pos va hbPos) (lt_of_lt_of_le hbLt hw)
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ↓reduceIte, toSigned, not_le.mpr haLt, not_le.mpr hbLt, hvb0, hvb1, and_false,
    or_self, reduceCtorEq, Int.tmod_eq_emod_of_nonneg ha0, Option.map_some]
  rw [Int.emod_eq_of_lt hr0 hrLt]

/-- Unsigned `mad.wide.u_w` = exact `va * vb + vc` when it fits in `[0, 2^(2w))`. -/
theorem rule_madWide_exact (I : SymInterp) (s : List ℤ) {t : ITy} {a b c : SymTerm} {va vb vc : ℤ}
    (ht : t.basic ≠ .s) (hw : t.width ≠ .w64)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (hc : c.denote I s = some (.int vc))
    (h0 : 0 ≤ va * vb + vc) (hlt : va * vb + vc < (2 : ℤ) ^ t.width.dbl.bits) :
    (SymTerm.app3 (.madWide t) a b c).denote I s = some (.int (va * vb + vc)) := by
  simp only [SymTerm.denote, ha, hb, hc, app3, asInt, Option.bind_some, Fn3.eval,
    hw, ↓reduceIte, ITy.read, ht, Option.map_some]
  rw [Int.emod_eq_of_lt h0 hlt]

private theorem nat_mul_two_pow_or_eq_add (q k : Nat) :
    ∀ n : Nat, n < 2 ^ k → (q * 2 ^ k) ||| n = q * 2 ^ k + n := by
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; simp
  | succ k ih =>
    intro n hn
    have hq : q * 2 ^ (k + 1) = (q * 2 ^ k) * 2 := by ring
    have hdiv : n / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
      omega
    have hrec := ih (n / 2) hdiv
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hq]
      have h1 : (q * 2 ^ k * 2) % 2 = 0 := by omega
      have h2 : (q * 2 ^ k * 2 + n) % 2 = n % 2 := by omega
      rw [h1, h2]
      simp
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hd1 : (q * 2 ^ (k + 1)) / 2 = q * 2 ^ k := by rw [hq]; omega
      have hd2 : (q * 2 ^ (k + 1) + n) / 2 = q * 2 ^ k + n / 2 := by rw [hq]; omega
      rw [hd1, hd2, ← hrec, Nat.testBit_or]

/-- `Rules.disjointOr`: `a | b = a + b` when `2^k ∣ a` and `0 ≤ b < 2^k` and `a + b < 2^w`. -/
theorem rule_ibin_or_disjoint (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm} {va vb : ℤ} {k : Nat}
    (ht : t.basic ≠ .s)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha0 : 0 ≤ va) (hb0 : 0 ≤ vb) (hblt : vb < (2 : ℤ) ^ k)
    (hdiv : va % (2 : ℤ) ^ k = 0)
    (hsum : va + vb < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.ibin .or t) a b).denote I s = some (.int (va + vb)) := by
  have halt : va < (2 : ℤ) ^ t.width.bits := by omega
  have hbltw : vb < (2 : ℤ) ^ t.width.bits := by omega
  have hba : bitsOf t.width va = va.toNat := by
    simp [bitsOf, Int.emod_eq_of_lt ha0 halt]
  have hbb : bitsOf t.width vb = vb.toNat := by
    simp [bitsOf, Int.emod_eq_of_lt hb0 hbltw]
  have h2k : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hq : va.toNat = (va.toNat / 2 ^ k) * 2 ^ k := by
    have : (va.toNat : ℤ) % ((2 ^ k : ℕ) : ℤ) = 0 := by rw [Int.toNat_of_nonneg ha0, h2k]; exact hdiv
    have hmod : va.toNat % 2 ^ k = 0 := by omega
    have hdm := Nat.div_add_mod va.toNat (2 ^ k)
    rw [hmod, add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  have hbn : vb.toNat < 2 ^ k := by omega
  have hor : va.toNat ||| vb.toNat = va.toNat + vb.toNat := by
    conv_lhs => rw [hq]
    rw [nat_mul_two_pow_or_eq_add _ k vb.toNat hbn, ← hq]
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ht, ↓reduceIte, hba, hbb, hor, Option.map_some]
  congr 2
  have hcast : ((va.toNat + vb.toNat : ℕ) : ℤ) = va + vb := by omega
  rw [hcast, Int.emod_eq_of_lt (by omega) hsum]

/-! ## 11. Scalable FA2–FA4 laws: Online-Softmax monoid fold, general disjoint-OR / BitVec bridge,
congruence & case-splitting -/

private theorem nat_or_eq_add_of_and_zero : ∀ a b : Nat, a &&& b = 0 → a ||| b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hand
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hhalf : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by decide)
      have hand_div : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]
        have := congrArg (fun n => n.testBit (i + 1)) hand
        simpa [Nat.testBit_and] using this
      have hand_bit0 : a.testBit 0 = false ∨ b.testBit 0 = false := by
        have := congrArg (fun n => n.testBit 0) hand
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at this
        exact this
      have hrec := ih (a / 2) hhalf (b / 2) hand_div
      have hmod0 : a % 2 = 0 ∨ b % 2 = 0 := by
        rcases hand_bit0 with h | h <;> simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h <;> omega
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases hmod0 with h | h <;> simp [h, Nat.add_mod]
      | succ i =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by rcases hmod0 with h | h <;> omega
        rw [hdiv_add, ← hrec, Nat.testBit_or]

/-- General disjoint-bit `or`: `a | b = a + b` for ANY disjoint bit patterns (`a &&& b = 0`),
generalizing `rule_ibin_or_disjoint` to arbitrary masks, swizzles, and `bv_decide` witnesses. -/
theorem rule_ibin_or_eq_add_of_and_zero (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm}
    {va vb : ℤ} (ht : t.basic ≠ .s)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha0 : 0 ≤ va) (hb0 : 0 ≤ vb) (hsum : va + vb < (2 : ℤ) ^ t.width.bits)
    (hdisj : BitVec.ofNat t.width.bits va.toNat &&& BitVec.ofNat t.width.bits vb.toNat = 0) :
    (SymTerm.app2 (.ibin .or t) a b).denote I s = some (.int (va + vb)) := by
  have halt : va < (2 : ℤ) ^ t.width.bits := by omega
  have hblt : vb < (2 : ℤ) ^ t.width.bits := by omega
  have hba : bitsOf t.width va = va.toNat := by simp [bitsOf, Int.emod_eq_of_lt ha0 halt]
  have hbb : bitsOf t.width vb = vb.toNat := by simp [bitsOf, Int.emod_eq_of_lt hb0 hblt]
  have h2w : ((2 ^ t.width.bits : ℕ) : ℤ) = (2 : ℤ) ^ t.width.bits := by push_cast; rfl
  have han : va.toNat < 2 ^ t.width.bits := by omega
  have hbn : vb.toNat < 2 ^ t.width.bits := by omega
  have hand_nat : va.toNat &&& vb.toNat = 0 := by
    have h := congrArg BitVec.toNat hdisj
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbn,
      BitVec.toNat_ofNat] at h
    simpa using h
  have hor := nat_or_eq_add_of_and_zero va.toNat vb.toNat hand_nat
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ht, ↓reduceIte, hba, hbb, hor, Option.map_some]
  congr 2
  have hcast : ((va.toNat + vb.toNat : ℕ) : ℤ) = va + vb := by omega
  rw [hcast, Int.emod_eq_of_lt (by omega) hsum]

/-- General `BitVec`-bridged evaluation for unsigned/bitwidth `and`, `or`, `xor` (for `bv_decide`
discharging of FA2–FA4 lane/swizzle index identities). -/
theorem rule_ibin_and_bv (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm} {va vb : ℤ}
    (ht : t.basic ≠ .s)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha0 : 0 ≤ va) (halt : va < (2 : ℤ) ^ t.width.bits)
    (hb0 : 0 ≤ vb) (hblt : vb < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.ibin .and t) a b).denote I s =
      some (.int ((BitVec.ofNat t.width.bits va.toNat &&& BitVec.ofNat t.width.bits vb.toNat).toNat : ℤ)) := by
  have h2w : ((2 ^ t.width.bits : ℕ) : ℤ) = (2 : ℤ) ^ t.width.bits := by push_cast; rfl
  have han : va.toNat < 2 ^ t.width.bits := by omega
  have hbn : vb.toNat < 2 ^ t.width.bits := by omega
  have hba : bitsOf t.width va = va.toNat := by simp [bitsOf, Int.emod_eq_of_lt ha0 halt]
  have hbb : bitsOf t.width vb = vb.toNat := by simp [bitsOf, Int.emod_eq_of_lt hb0 hblt]
  have hbv : (BitVec.ofNat t.width.bits va.toNat &&& BitVec.ofNat t.width.bits vb.toNat).toNat =
      va.toNat &&& vb.toNat := by
    simp [BitVec.toNat_and, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbn]
  have hlt : ((va.toNat &&& vb.toNat : ℕ) : ℤ) < (2 : ℤ) ^ t.width.bits := by
    have : va.toNat &&& vb.toNat < 2 ^ t.width.bits := by
      rw [← hbv]; exact BitVec.isLt _
    omega
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ht, ↓reduceIte, hba, hbb, hbv, Option.map_some]
  congr 2
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt

theorem rule_ibin_xor_bv (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm} {va vb : ℤ}
    (ht : t.basic ≠ .s)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (ha0 : 0 ≤ va) (halt : va < (2 : ℤ) ^ t.width.bits)
    (hb0 : 0 ≤ vb) (hblt : vb < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.ibin .xor t) a b).denote I s =
      some (.int ((BitVec.ofNat t.width.bits va.toNat ^^^ BitVec.ofNat t.width.bits vb.toNat).toNat : ℤ)) := by
  have h2w : ((2 ^ t.width.bits : ℕ) : ℤ) = (2 : ℤ) ^ t.width.bits := by push_cast; rfl
  have han : va.toNat < 2 ^ t.width.bits := by omega
  have hbn : vb.toNat < 2 ^ t.width.bits := by omega
  have hba : bitsOf t.width va = va.toNat := by simp [bitsOf, Int.emod_eq_of_lt ha0 halt]
  have hbb : bitsOf t.width vb = vb.toNat := by simp [bitsOf, Int.emod_eq_of_lt hb0 hblt]
  have hbv : (BitVec.ofNat t.width.bits va.toNat ^^^ BitVec.ofNat t.width.bits vb.toNat).toNat =
      va.toNat ^^^ vb.toNat := by
    simp [BitVec.toNat_xor, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbn]
  have hlt : ((va.toNat ^^^ vb.toNat : ℕ) : ℤ) < (2 : ℤ) ^ t.width.bits := by
    have : va.toNat ^^^ vb.toNat < 2 ^ t.width.bits := by
      rw [← hbv]; exact BitVec.isLt _
    omega
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ht, ↓reduceIte, hba, hbb, hbv, Option.map_some]
  congr 2
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt

/-- `FoldInvariant` online-softmax rescaled-sum monoid induction (covers both the LSE denominator `l`
and the output matrix accumulator `O = P · V` across FA2, FA3, and FA4, including `-∞` causal/empty tiles). -/
theorem fold_online_softmax_induction
    (s : ℝ) (M : ℕ → ExtReal ℝ) (D : ℕ → ℝ)
    (b : ℕ → ExtReal ℝ) (e : ℕ → ℝ → ℝ)
    (hM0 : M 0 = ⊥)
    (hMstep : ∀ k, M (k + 1) = max (M k) (b k))
    (hrescale : ∀ (j : ℕ) (x y : ℝ), e j y = e j x * Real.exp (s * (x - y)))
    (hzero : ∀ j : ℕ, b j = ⊥ → ∀ y : ℝ, e j y = 0)
    (hDstep : ∀ k (mNext : ℝ), M (k + 1) = ofReal mNext →
      D (k + 1) =
        (match view (M k) with
         | .fin mPrev => D k * Real.exp (s * (mPrev - mNext))
         | _ => 0) + e k mNext) :
    ∀ n (mn : ℝ), M n = ofReal mn → D n = ∑ j ∈ Finset.range n, e j mn := by
  have hMbot_all : ∀ k, M k = ⊥ → ∀ j < k, b j = ⊥ := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hMk1 j hj
      rw [hMstep k] at hMk1
      have hle1 : M k ≤ ⊥ := hMk1 ▸ le_max_left (M k) (b k)
      have hle2 : b k ≤ ⊥ := hMk1 ▸ le_max_right (M k) (b k)
      have hMk : M k = ⊥ := le_bot_iff.mp hle1
      have hbk : b k = ⊥ := le_bot_iff.mp hle2
      by_cases hjk : j < k
      · exact ih hMk j hjk
      · have : j = k := by omega
        subst this; exact hbk
  intro n
  induction n with
  | zero =>
    intro mn h0
    rw [hM0] at h0
    exact (ofReal_ne_bot mn h0.symm).elim
  | succ k ih =>
    intro mNext hNext
    rw [hDstep k mNext hNext, Finset.sum_range_succ]
    have hMkCases : M k = ⊥ ∨ M k = ⊤ ∨ ∃ mPrev : ℝ, M k = ofReal mPrev := by
      cases h : M k with
      | none => exact Or.inl rfl
      | some w =>
        cases w with
        | top => exact Or.inr (Or.inl rfl)
        | coe r => exact Or.inr (Or.inr ⟨r, rfl⟩)
    rcases hMkCases with hMkBot | hMkTop | ⟨mPrev, hMkFin⟩
    · rw [hMkBot, view_bot]
      have hsum0 : ∑ j ∈ Finset.range k, e j mNext = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        exact hzero j (hMbot_all k hMkBot j (Finset.mem_range.mp hj)) mNext
      simp [hsum0]
    · have hEq := hMstep k
      rw [hNext, hMkTop, max_eq_left le_top] at hEq
      exact (ofReal_ne_top mNext hEq).elim
    · rw [hMkFin, view_ofReal]
      dsimp only
      rw [ih mPrev hMkFin, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (hrescale j mPrev mNext).symm

/-- General `choiceCases` case-splitting rule on a `selp` condition (when `c` evaluates to `0` or `1`). -/
theorem denote_selp_cases (I : SymInterp) (s : List ℤ) {c a b r : SymTerm} {vc : ℤ}
    (hc : c.denote I s = some (.int vc))
    (h1 : vc = 1 → a.denote I s = r.denote I s)
    (h0 : vc ≠ 1 → b.denote I s = r.denote I s) :
    (SymTerm.app3 .selp c a b).denote I s = r.denote I s := by
  by_cases h : vc = 1
  · subst h; rw [denote_selp_true I s hc]; exact h1 rfl
  · rw [denote_selp_false I s hc h]; exact h0 h

/-- General interval-sum congruence on `Finset.Ico`. -/
theorem finset_sum_Ico_congr_eq {l₁ h₁ l₂ h₂ : ℤ} {f g : ℤ → ℝ}
    (hl : l₁ = l₂) (hh : h₁ = h₂) (hfg : ∀ j ∈ Finset.Ico l₁ h₁, f j = g j) :
    (∑ j ∈ Finset.Ico l₁ h₁, f j) = ∑ j ∈ Finset.Ico l₂ h₂, g j := by
  subst hl; subst hh
  exact Finset.sum_congr rfl hfg

/-- General interval-max congruence on `Finset.Ico`. -/
theorem finset_sup'_Ico_congr_eq {l₁ h₁ l₂ h₂ : ℤ}
    (hne₁ : (Finset.Ico l₁ h₁).Nonempty) (hne₂ : (Finset.Ico l₂ h₂).Nonempty)
    {f g : ℤ → ℝ} (hl : l₁ = l₂) (hh : h₁ = h₂)
    (hfg : ∀ j ∈ Finset.Ico l₁ h₁, f j = g j) :
    (Finset.Ico l₁ h₁).sup' hne₁ f = (Finset.Ico l₂ h₂).sup' hne₂ g := by
  subst hl; subst hh
  exact Finset.sup'_congr hne₁ rfl hfg

theorem nat_and_eq_zero_of_pow2_dvd {a b k : ℕ} (hblt : b < 2 ^ k) (hdiv : 2 ^ k ∣ a) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < k
  · rcases hdiv with ⟨q, rfl⟩
    rw [mul_comm, Nat.testBit_mul_two_pow, decide_eq_false (not_le.mpr hi)]
    simp
  · have hb : b < 2 ^ i := lt_of_lt_of_le hblt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hb, Bool.and_false]

theorem bitvec_and_eq_zero_of_pow2_dvd {w : ℕ} {a b : ℤ} (k : ℕ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hblt : b < (2 : ℤ) ^ k) (hdiv : a % (2 : ℤ) ^ k = 0) :
    BitVec.ofNat w a.toNat &&& BitVec.ofNat w b.toNat = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  change (a.toNat % 2 ^ w) &&& (b.toNat % 2 ^ w) = 0
  have h2k : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hbn : b.toNat < 2 ^ k := by omega
  have hdivN : 2 ^ k ∣ a.toNat := by
    have : (2 : ℤ) ^ k ∣ a := Int.dvd_of_emod_eq_zero hdiv
    rcases this with ⟨q, hq⟩
    have hq0 : 0 ≤ q := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) k]
    refine ⟨q.toNat, ?_⟩
    have haEq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
    have hqEq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    have hZ : ((2 ^ k * q.toNat : ℕ) : ℤ) = (a.toNat : ℤ) := by
      push_cast; rw [hqEq, haEq, hq]
    exact Int.ofNat.inj hZ.symm
  have h0 : a.toNat &&& b.toNat = 0 := nat_and_eq_zero_of_pow2_dvd hbn hdivN
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < w
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Bool.true_and]
    have := congrArg (fun x => x.testBit i) h0
    simpa [Nat.testBit_and] using this
  · rw [Nat.testBit_mod_two_pow, decide_eq_false hi, Bool.false_and, Bool.false_and]

theorem bitvec_and_eq_zero_of_pow2_dvd_symm {w : ℕ} {a b : ℤ} (k : ℕ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (halt : a < (2 : ℤ) ^ k) (hdiv : b % (2 : ℤ) ^ k = 0) :
    BitVec.ofNat w a.toNat &&& BitVec.ofNat w b.toNat = 0 := by
  rw [BitVec.and_comm]
  exact bitvec_and_eq_zero_of_pow2_dvd k hb0 ha0 halt hdiv

theorem int_ediv_mul_add_emod (a b : ℤ) : (a / b) * b + a % b = a := by
  rw [mul_comm]; exact Int.mul_ediv_add_emod a b

theorem bitvec_toNat_int_lt {w : ℕ} (x : BitVec w) : (x.toNat : ℤ) < (2 : ℤ) ^ w := by
  exact_mod_cast x.isLt

/-! ## 12. Extended-real (`ExtReal ℝ`), `reduce .or`, `setp .eq`, `cutValue`, and tail-zero truncation -/

/-- Real exponential extended by `exp (-∞) = 0` (matching `realUnary .exp` in `Denote.lean`). -/
noncomputable def expExt (x : ExtReal ℝ) : ℝ :=
  match view x with
  | .fin r => Real.exp r
  | _ => 0

@[simp] theorem expExt_bot : expExt ⊥ = 0 := rfl
@[simp] theorem expExt_ofReal (r : ℝ) : expExt (ofReal r) = Real.exp r := rfl

theorem expExt_nonneg (x : ExtReal ℝ) : 0 ≤ expExt x := by
  unfold expExt
  cases view x with
  | negInf => exact le_refl 0
  | fin r => exact le_of_lt (Real.exp_pos r)
  | posInf => exact le_refl 0

theorem extReal_eq_ofReal_of_ne_bot_top {x : ExtReal ℝ} (hb : x ≠ ⊥) (ht : x ≠ ⊤) :
    ∃ r : ℝ, x = ofReal r := by
  cases h : x with
  | none => exact (hb h).elim
  | some w =>
    cases w with
    | top => exact (ht h).elim
    | coe r => exact ⟨r, rfl⟩

theorem expExt_pos_of_ne_bot_top {x : ExtReal ℝ} (hb : x ≠ ⊥) (ht : x ≠ ⊤) :
    0 < expExt x := by
  rcases extReal_eq_ofReal_of_ne_bot_top hb ht with ⟨r, rfl⟩
  exact Real.exp_pos r

theorem denote_specElem_extReal (I : SymInterp) (s : List ℤ) (name : String) (ty : SpecElemTy)
    {a : SymTerm} {is : List ℤ} {x : ExtReal ℝ}
    (ha : a.denote I s = some (.idx is)) (helem : I.elem name ty is = .real x) :
    (SymTerm.app1 (.specElem name ty) a).denote I s = some (.real x) := by
  simp [SymTerm.denote, ha, app1, asIdx, helem]

theorem denote_specElem_nil_extReal (I : SymInterp) (s : List ℤ) (name : String) (ty : SpecElemTy)
    {x : ExtReal ℝ} (helem : I.elem name ty [] = .real x) :
    (SymTerm.app1 (.specElem name ty) (.const 0)).denote I s = some (.real x) := by
  simp [SymTerm.denote, app1, asIdx, helem]

theorem denote_real_exp_extReal (I : SymInterp) (s : List ℤ) {a : SymTerm} {x : ExtReal ℝ}
    (ha : a.denote I s = some (.real x)) (htop : x ≠ ⊤) :
    (SymTerm.app1 (.real .exp) a).denote I s = some (.real (ofReal (expExt x))) := by
  by_cases hb : x = ⊥
  · subst hb
    simp [SymTerm.denote, ha, app1, asReal, realUnary, expExt]
  · rcases extReal_eq_ofReal_of_ne_bot_top hb htop with ⟨r, rfl⟩
    simp [SymTerm.denote, ha, app1, asReal, realUnary, expExt]

theorem denote_reduce_rmax_extReal (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi body : SymTerm} {l h : ℤ} (f : ℤ → ExtReal ℝ)
    (hlo : lo.denote I s = some (.int l)) (hhi : hi.denote I s = some (.int h))
    (hbody : ∀ j ∈ Finset.Ico l h, body.denote I (j :: s) = some (.real (f j))) :
    (SymTerm.app3 (.reduce .rmax k) lo hi body).denote I s =
      some (.real ((Finset.Ico l h).sup f)) := by
  have hall : ∀ j ∈ Finset.Ico l h, ((body.denote I (j :: s)).bind asReal).isSome := by
    intro j hj; simp [hbody j hj, asReal]
  simp only [SymTerm.denote, hlo, hhi, Option.bind_some, asInt, reduceValues, everyValued]
  rw [ite_eq_left_iff.mpr (fun hnot => (hnot hall).elim)]
  simp only [Option.map_some]
  congr 2
  refine Finset.sup_congr rfl fun j hj => ?_
  simp [hbody j hj, asReal]

theorem denote_realCmp_eq_extReal_bot (I : SymInterp) (s : List ℤ) {a b : SymTerm} {x : ExtReal ℝ}
    (ha : a.denote I s = some (.real x)) (hb : b.denote I s = some (.real ⊥)) :
    (SymTerm.app2 (.realCmp .eq) a b).denote I s = some (.int (if x = ⊥ then 1 else 0)) := by
  simp [SymTerm.denote, ha, hb, app2, asReal, Cmp.eval]

theorem denote_real_log_zero (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) (h0 : r = 0) :
    (SymTerm.app1 (.real .log) a).denote I s = some (.real ⊥) := by
  subst h0
  simp [SymTerm.denote, ha, app1, asReal, realUnary]

theorem denote_real_add_bot_bot (I : SymInterp) (s : List ℤ) {a b : SymTerm}
    (ha : a.denote I s = some (.real ⊥)) (hb : b.denote I s = some (.real ⊥)) :
    (SymTerm.app2 (.real .add) a b).denote I s = some (.real ⊥) := by
  simp [SymTerm.denote, ha, hb, app2, asReal, realBinary, addE]

theorem denote_extReal_eq {I : SymInterp} {s : List ℤ} {a b : SymTerm} {x y : ExtReal ℝ}
    (ha : a.denote I s = some (.real x)) (hb : b.denote I s = some (.real y)) (h : x = y) :
    a.denote I s = b.denote I s := by
  rw [ha, hb, h]

theorem denote_extReal_cast {I : SymInterp} {s : List ℤ} {a : SymTerm} {x y : ExtReal ℝ}
    (ha : a.denote I s = some (.real x)) (h : x = y) :
    a.denote I s = some (.real y) := by
  rw [ha, h]

theorem denote_reduce_or (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi body : SymTerm} {l h : ℤ} (p : ℤ → ℤ)
    (hlo : lo.denote I s = some (.int l)) (hhi : hi.denote I s = some (.int h))
    (hbody : ∀ j ∈ Finset.Ico l h, body.denote I (j :: s) = some (.int (p j))) :
    (SymTerm.app3 (.reduce .or k) lo hi body).denote I s =
      some (.int (if ∃ j ∈ Finset.Ico l h, p j = 1 then 1 else 0)) := by
  have hall : ∀ j ∈ Finset.Ico l h, ((body.denote I (j :: s)).bind asInt).isSome := by
    intro j hj; simp [hbody j hj, asInt]
  simp only [SymTerm.denote, hlo, hhi, Option.bind_some, asInt, reduceValues, everyValued]
  rw [ite_eq_left_iff.mpr (fun hnot => (hnot hall).elim)]
  simp only [Option.map_some]
  congr 2
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨j, hj, h1⟩; refine ⟨j, hj, ?_⟩; simpa [hbody j hj, asInt] using h1
  · rintro ⟨j, hj, h1⟩; refine ⟨j, hj, ?_⟩; simpa [hbody j hj, asInt] using h1

theorem rule_setp_eq_u_exact (I : SymInterp) (s : List ℤ) {t : ITy} {a b : SymTerm} {va vb : ℤ}
    (ht : t.basic ≠ .s)
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.setp .eq t) a b).denote I s = some (.int (if va = vb then 1 else 0)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, ht, Cmp.eval]

theorem rule_setp_eq_s_exact (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (haHi : va < (2 : ℤ) ^ (w.bits - 1))
    (hbHi : vb < (2 : ℤ) ^ (w.bits - 1)) :
    (SymTerm.app2 (.setp .eq ⟨.s, w⟩) a b).denote I s = some (.int (if va = vb then 1 else 0)) := by
  have hsa : toSigned w va = va := by simp [toSigned, not_le.mpr haHi]
  have hsb : toSigned w vb = vb := by simp [toSigned, not_le.mpr hbHi]
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, hsa, hsb, Cmp.eval]

theorem denote_cutValue (I : SymInterp) (s : List ℤ) (site : Nat) (w : Width)
    {a b : SymTerm} {va vb vc : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb))
    (hcut : I.app2 (.cutValue site w) (.int va) (.int vb) = some (.int vc)) :
    (SymTerm.app2 (.cutValue site w) a b).denote I s = some (.int vc) := by
  simp [SymTerm.denote, ha, hb, app2, hcut]

/-- Symmetric `choiceCases` case-splitting rule on a RHS `selp` condition. -/
theorem denote_selp_cases_right (I : SymInterp) (s : List ℤ) {l c a b : SymTerm} {vc : ℤ}
    (hc : c.denote I s = some (.int vc))
    (h1 : vc = 1 → l.denote I s = a.denote I s)
    (h0 : vc ≠ 1 → l.denote I s = b.denote I s) :
    l.denote I s = (SymTerm.app3 .selp c a b).denote I s := by
  by_cases h : vc = 1
  · subst h; rw [denote_selp_true I s hc]; exact h1 rfl
  · rw [denote_selp_false I s hc h]; exact h0 h

/-- General tail-zero truncation for `Finset.sum` over `Finset.Ico`:
when every term in `[m, h)` vanishes, `∑ j ∈ [l, m), f j = ∑ j ∈ [l, h), f j`. -/
theorem finset_sum_Ico_trunc_right {l m h : ℤ} {f : ℤ → ℝ}
    (hlm : l ≤ m) (hmh : m ≤ h)
    (hzero : ∀ j ∈ Finset.Ico m h, f j = 0) :
    (∑ j ∈ Finset.Ico l m, f j) = ∑ j ∈ Finset.Ico l h, f j := by
  rw [← Finset.Ico_union_Ico_eq_Ico hlm hmh, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive l m h),
      Finset.sum_eq_zero hzero, add_zero]

theorem finset_sup_ne_bot_iff_exists {S : Finset ℤ} {f : ℤ → ExtReal ℝ} :
    S.sup f ≠ ⊥ ↔ ∃ j ∈ S, f j ≠ ⊥ := by
  rw [ne_eq, Finset.sup_eq_bot_iff]
  push Not
  rfl

theorem finset_sup_eq_ofReal_of_ne_bot {S : Finset ℤ} {f : ℤ → ExtReal ℝ}
    (hfin : ∀ j ∈ S, f j ≠ ⊤) (hne : S.sup f ≠ ⊥) :
    ∃ m : ℝ, S.sup f = ofReal m := by
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hne
    exact hne Finset.sup_empty
  obtain ⟨jMax, hjMax, hsupEq⟩ := Finset.exists_mem_eq_sup S hS f
  exact extReal_eq_ofReal_of_ne_bot_top hne (hsupEq ▸ hfin jMax hjMax)

theorem finset_sum_expExt_pos_of_exists {S : Finset ℤ} {f : ℤ → ExtReal ℝ}
    (hfin : ∀ j ∈ S, f j ≠ ⊤) (hex : ∃ j ∈ S, f j ≠ ⊥) :
    0 < ∑ j ∈ S, expExt (f j) := by
  rcases hex with ⟨j₀, hj₀, hne⟩
  exact Finset.sum_pos' (fun j _ => expExt_nonneg (f j))
    ⟨j₀, hj₀, expExt_pos_of_ne_bot_top hne (hfin j₀ hj₀)⟩

theorem finset_sum_expExt_eq_zero_of_all_bot {S : Finset ℤ} {f : ℤ → ExtReal ℝ}
    (hall : ∀ j ∈ S, f j = ⊥) :
    (∑ j ∈ S, expExt (f j)) = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [hall j hj, expExt_bot]

/-- Unsigned/bitwise right shift by a literal `k ≤ width`: `a >> k = a / 2^k` when `0 ≤ a < 2^w`. -/
theorem rule_shr_exact (I : SymInterp) (s : List ℤ) {t : ITy} {a : SymTerm} {va : ℤ} (k : Nat)
    (ht : t.basic ≠ .s) (hk : k ≤ t.width.bits)
    (ha : a.denote I s = some (.int va))
    (h0 : 0 ≤ va) (hlt : va < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.shr t) a (.const (k : ℤ))).denote I s = some (.int (va / (2 : ℤ) ^ k)) := by
  have hmin : min ((k : ℤ).toNat) t.width.bits = k := by omega
  have hpow : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by norm_num) k
  have hdiv0 : 0 ≤ va / (2 : ℤ) ^ k := Int.ediv_nonneg h0 (le_of_lt hpow)
  have hdivLt : va / (2 : ℤ) ^ k < (2 : ℤ) ^ t.width.bits := by
    have h1 : va / (2 : ℤ) ^ k ≤ va := Int.ediv_le_self (2 ^ k) h0
    omega
  simp only [SymTerm.denote, ha, app2, asInt, Option.bind_some, Fn2.eval, ITy.read, ht, ↓reduceIte,
    hmin, Int.emod_eq_of_lt hdiv0 hdivLt, Option.map_some]

theorem denote_specElem_int (I : SymInterp) (s : List ℤ) (name : String) (ty : SpecElemTy)
    {a : SymTerm} {is : List ℤ} {z : ℤ}
    (ha : a.denote I s = some (.idx is)) (helem : I.elem name ty is = .int z) :
    (SymTerm.app1 (.specElem name ty) a).denote I s = some (.int z) := by
  simp [SymTerm.denote, ha, app1, asIdx, helem]

theorem denote_specElem_nil_int (I : SymInterp) (s : List ℤ) (name : String) (ty : SpecElemTy)
    {z : ℤ} (helem : I.elem name ty [] = .int z) :
    (SymTerm.app1 (.specElem name ty) (.const 0)).denote I s = some (.int z) := by
  simp [SymTerm.denote, app1, asIdx, helem]

theorem denote_zcmp_eq (I : SymInterp) (s : List ℤ) {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) :
    (SymTerm.app2 (.zcmp .eq) a b).denote I s = some (.int (if va = vb then 1 else 0)) := by
  simp [SymTerm.denote, ha, hb, app2, asInt, Fn2.eval, Cmp.eval]

/-- Log-sum-exp shift cancellation: `m + log(S / exp m) = log S` for `0 < S`. -/
theorem lse_shift_cancel {m S : ℝ} (hS : 0 < S) :
    m + Real.log (S / Real.exp m) = Real.log S := by
  rw [Real.log_div (ne_of_gt hS) (ne_of_gt (Real.exp_pos m)), Real.log_exp]
  ring

/-- General extended-real log-sum-exp combine identity (covers FA2/FA3/FA4 split-KV `softmax_lse`
combining across finite and `-∞` causal/empty splits). -/
theorem rule_lse_combine_extReal (S : Finset ℤ) (f : ℤ → ExtReal ℝ)
    (hfin : ∀ j ∈ S, f j ≠ ⊤) :
    let M : ExtReal ℝ := S.sup f
    let expVal : ExtReal ℝ → ℝ := fun x => match view x with | .fin r => Real.exp r | _ => 0
    let Z : ℝ := ∑ j ∈ S, expVal (f j)
    (if M = ⊥ then (realUnary .log (ofReal Z)).bind (addE M)
     else (realUnary .exp M).bind fun eM => (divE (ofReal Z) eM).bind fun q =>
            (realUnary .log q).bind (addE M)) =
    (if ∃ j ∈ S, f j ≠ ⊥ then realUnary .log (ofReal Z) else some ⊥) := by
  intro M expVal Z
  have hexp_nn : ∀ x, 0 ≤ expVal x := by
    intro x; dsimp only [expVal]; cases view x <;> [exact le_refl 0; exact le_of_lt (Real.exp_pos _); exact le_refl 0]
  by_cases hM : M = ⊥
  · have hall : ∀ j ∈ S, f j = ⊥ := fun j hj => le_bot_iff.mp (hM ▸ Finset.le_sup hj)
    have hnot : ¬ ∃ j ∈ S, f j ≠ ⊥ := fun ⟨j, hj, hne⟩ => hne (hall j hj)
    have hZ0 : Z = 0 := Finset.sum_eq_zero fun j hj => by
      dsimp only [expVal]; rw [hall j hj, view_bot]
    simp only [hM, hnot, ↓reduceIte, hZ0]
    simp [realUnary, addE]
  · have hne : S.Nonempty := by
      by_contra hempty
      have hM' : S.sup f ≠ ⊥ := hM
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hM'
      exact hM' Finset.sup_empty
    obtain ⟨jMax, hjMax, hsupEq⟩ := Finset.exists_mem_eq_sup S hne f
    have hMaxBot : f jMax ≠ ⊥ := by rw [← hsupEq]; exact hM
    have hMaxTop : f jMax ≠ ⊤ := hfin jMax hjMax
    have hexists : ∃ j ∈ S, f j ≠ ⊥ := ⟨jMax, hjMax, hMaxBot⟩
    have hMfin : ∃ m : ℝ, M = ofReal m := by
      cases h : M with
      | none => exact (hM h).elim
      | some w =>
        cases w with
        | top => exact (hMaxTop (hsupEq.symm.trans h)).elim
        | coe m => exact ⟨m, rfl⟩
    rcases hMfin with ⟨m, hmEq⟩
    have hZpos : 0 < Z := by
      refine Finset.sum_pos' (fun j _ => hexp_nn (f j)) ⟨jMax, hjMax, ?_⟩
      dsimp only [expVal]
      have hmEq' : S.sup f = ofReal m := hmEq
      rw [← hsupEq, hmEq', view_ofReal]
      exact Real.exp_pos m
    have hdivPos : 0 < Z / Real.exp m := div_pos hZpos (Real.exp_pos m)
    simp only [hmEq, ofReal_ne_bot, hexists, ↓reduceIte, realUnary, view_ofReal, divE, Option.bind_some,
      not_lt.mpr (le_of_lt hdivPos), ne_of_gt hdivPos, not_lt.mpr (le_of_lt hZpos), ne_of_gt hZpos,
      addE]
    congr 2
    exact lse_shift_cancel hZpos

theorem rule_ibin_and_mask_eq_emod (I : SymInterp) (s : List ℤ) {t : ITy} {a : SymTerm} {va : ℤ}
    (k : Nat) (ht : t.basic ≠ .s) (hk : k ≤ t.width.bits)
    (ha : a.denote I s = some (.int va))
    (h0 : 0 ≤ va) (hlt : va < (2 : ℤ) ^ t.width.bits) :
    (SymTerm.app2 (.ibin .and t) a (.const ((2 : ℤ) ^ k - 1))).denote I s =
      some (.int (va % (2 : ℤ) ^ k)) := by
  have hpowPos : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
  have hmask0 : 0 ≤ (2 : ℤ) ^ k - 1 := by omega
  have hpowLe : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ t.width.bits :=
    pow_le_pow_right₀ (by norm_num) hk
  have hmaskLt : (2 : ℤ) ^ k - 1 < (2 : ℤ) ^ t.width.bits := by omega
  have hbv := rule_ibin_and_bv I s ht ha (denote_const I s ((2 : ℤ) ^ k - 1)) h0 hlt hmask0 hmaskLt
  rw [hbv]
  congr 2
  have hAndNat : va.toNat &&& (2 ^ k - 1) = va.toNat % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
    cases decide (i < k) <;> simp
  have hMaskToNat : ((2 : ℤ) ^ k - 1).toNat = 2 ^ k - 1 := by
    have h1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
    have hEq : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
      rw [Nat.cast_sub h1]; simp
    rw [← hEq, Int.toNat_natCast]
  have hvaLt : va.toNat < 2 ^ t.width.bits := by
    have : (va.toNat : ℤ) < ((2 ^ t.width.bits : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]; simpa using hlt
    exact_mod_cast this
  have hmLt : 2 ^ k - 1 < 2 ^ t.width.bits := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 2 ^ k ≤ 2 ^ t.width.bits := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hToNat :
      (BitVec.ofNat t.width.bits va.toNat &&&
        BitVec.ofNat t.width.bits ((2 : ℤ) ^ k - 1).toNat).toNat = va.toNat % 2 ^ k := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hMaskToNat,
      Nat.mod_eq_of_lt hvaLt, Nat.mod_eq_of_lt hmLt, hAndNat]
  rw [hToNat]
  have : ((va.toNat % 2 ^ k : ℕ) : ℤ) = va % (2 : ℤ) ^ k := by
    rw [Int.natCast_emod, Int.natCast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg h0]
  simpa [Int.ofNat_eq_natCast] using this

theorem denote_initCell_int (I : SymInterp) (s : List ℤ) (w : Width) {a : SymTerm} {va vz : ℤ}
    (ha : a.denote I s = some (.int va))
    (hcell : I.var (.initCell va w) = some (.int vz)) :
    (SymTerm.app1 (.initCell w) a).denote I s = some (.int vz) := by
  simp [SymTerm.denote, ha, app1, asInt, hcell]

theorem denote_selp_int_ite (I : SymInterp) (s : List ℤ) {c a b : SymTerm} {vc va vb : ℤ}
    (hc : c.denote I s = some (.int vc))
    (ha : vc = 1 → a.denote I s = some (.int va))
    (hb : vc ≠ 1 → b.denote I s = some (.int vb)) :
    (SymTerm.app3 .selp c a b).denote I s = some (.int (if vc = 1 then va else vb)) := by
  by_cases h : vc = 1
  · simp [denote_selp_true I s (hc.trans (by rw [h])), ha h, h]
  · simp [denote_selp_false I s hc h, hb h, h]

theorem denote_selp_int_ite_prop (I : SymInterp) (s : List ℤ) {c a b : SymTerm} {P : Prop} [Decidable P]
    {va vb : ℤ}
    (hc : c.denote I s = some (.int (if P then 1 else 0)))
    (ha : P → a.denote I s = some (.int va))
    (hb : ¬ P → b.denote I s = some (.int vb)) :
    (SymTerm.app3 .selp c a b).denote I s = some (.int (if P then va else vb)) := by
  by_cases h : P
  · simp [denote_selp_true I s (hc.trans (by simp [h])), ha h, h]
  · simp [denote_selp_false I s hc (by simp [h]), hb h, h]

theorem denote_selp_real_ite_prop (I : SymInterp) (s : List ℤ) {c a b : SymTerm} {P : Prop} [Decidable P]
    {ra rb : ℝ}
    (hc : c.denote I s = some (.int (if P then 1 else 0)))
    (ha : P → a.denote I s = some (.real (ofReal ra)))
    (hb : ¬ P → b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app3 .selp c a b).denote I s = some (.real (ofReal (if P then ra else rb))) := by
  by_cases h : P
  · simp [denote_selp_true I s (hc.trans (by simp [h])), ha h, h]
  · simp [denote_selp_false I s hc (by simp [h]), hb h, h]

theorem denote_selp_extReal_ite_prop (I : SymInterp) (s : List ℤ) {c a b : SymTerm} {P : Prop} [Decidable P]
    {xa xb : ExtReal ℝ}
    (hc : c.denote I s = some (.int (if P then 1 else 0)))
    (ha : P → a.denote I s = some (.real xa))
    (hb : ¬ P → b.denote I s = some (.real xb)) :
    (SymTerm.app3 .selp c a b).denote I s = some (.real (if P then xa else xb)) := by
  by_cases h : P
  · simp [denote_selp_true I s (hc.trans (by simp [h])), ha h, h]
  · simp [denote_selp_false I s hc (by simp [h]), hb h, h]

/-- Subtract a finite real `rb` from an extended real `x`: `(-∞) - rb = -∞`, `ofReal ra - rb = ofReal (ra - rb)`. -/
def subExt (x : ExtReal ℝ) (rb : ℝ) : ExtReal ℝ :=
  match view x with
  | .fin ra => ofReal (ra - rb)
  | .negInf => ⊥
  | .posInf => ⊤

@[simp] theorem subExt_bot (rb : ℝ) : subExt ⊥ rb = ⊥ := rfl
@[simp] theorem subExt_ofReal (ra rb : ℝ) : subExt (ofReal ra) rb = ofReal (ra - rb) := rfl

theorem denote_real_sub_extReal_ofReal (I : SymInterp) (s : List ℤ) {a b : SymTerm}
    {x : ExtReal ℝ} {rb : ℝ}
    (ha : a.denote I s = some (.real x))
    (hb : b.denote I s = some (.real (ofReal rb))) :
    (SymTerm.app2 (.real .sub) a b).denote I s = some (.real (subExt x rb)) := by
  by_cases hbot : x = ⊥
  · subst hbot; exact denote_real_sub_negInf_ofReal I s ha hb
  · by_cases htop : x = ⊤
    · subst htop; simp [SymTerm.denote, ha, hb, app2, asReal, realBinary, addE, subExt]
    · rcases extReal_eq_ofReal_of_ne_bot_top hbot htop with ⟨ra, rfl⟩
      exact denote_real_sub I s ha hb

/-- General masked-prefix collapse for `reduce .rmax`: any body denoting `if j < d then ofReal (f j) else ⊥`
over `[l, h)` with `l < min h d` collapses to `ofReal ((Finset.Ico l (min h d)).sup' _ f)`. -/
theorem denote_reduce_rmax_ite_lt (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi body : SymTerm} {l h d : ℤ} (f : ℤ → ℝ) (hlh : l < min h d)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hbody : ∀ j ∈ Finset.Ico l h,
      body.denote I (j :: s) = some (.real (if j < d then ofReal (f j) else ⊥))) :
    (SymTerm.app3 (.reduce .rmax k) lo hi body).denote I s =
      some (.real (ofReal ((Finset.Ico l (min h d)).sup' (Finset.nonempty_Ico.mpr hlh) f))) := by
  have hne : (Finset.Ico l (min h d)).Nonempty := Finset.nonempty_Ico.mpr hlh
  rw [denote_reduce_rmax I s k (fun j => if j < d then ofReal (f j) else ⊥) hlo hhi hbody,
    finset_sup_Ico_ite_lt l h d (fun j => ofReal (f j)),
    ← Finset.sup'_eq_sup hne, finset_sup'_ofReal (Finset.Ico l (min h d)) hne f]

theorem toSigned_emod_eq (w : Width) {v : ℤ}
    (hlo : -((2 : ℤ) ^ (w.bits - 1)) ≤ v) (hhi : v < (2 : ℤ) ^ (w.bits - 1)) :
    toSigned w (v % (2 : ℤ) ^ w.bits) = v := by
  have hpow : (2 : ℤ) ^ w.bits = 2 * (2 : ℤ) ^ (w.bits - 1) := by cases w <;> decide
  by_cases h0 : 0 ≤ v
  · have hlt : v < (2 : ℤ) ^ w.bits := by linarith
    rw [Int.emod_eq_of_lt h0 hlt]
    simp [toSigned, not_le.mpr hhi]
  · have hneg : v < 0 := not_le.mp h0
    have hshift0 : 0 ≤ v + (2 : ℤ) ^ w.bits := by linarith
    have hshiftLt : v + (2 : ℤ) ^ w.bits < (2 : ℤ) ^ w.bits := by linarith
    have hmod : v % (2 : ℤ) ^ w.bits = v + (2 : ℤ) ^ w.bits := by
      rw [← Int.add_emod_right v ((2 : ℤ) ^ w.bits), Int.emod_eq_of_lt hshift0 hshiftLt]
    rw [hmod]
    have hge : (2 : ℤ) ^ (w.bits - 1) ≤ v + (2 : ℤ) ^ w.bits := by linarith
    simp [toSigned, hge]

theorem rule_cvt_s_mod (I : SymInterp) (s : List ℤ) {st dt dw : Width} {sd : Bool}
    {a : SymTerm} {v : ℤ}
    (hdw : dw = dt)
    (ha : a.denote I s = some (.int (v % (2 : ℤ) ^ st.bits)))
    (hlo : -((2 : ℤ) ^ (st.bits - 1)) ≤ v) (hhi : v < (2 : ℤ) ^ (st.bits - 1)) :
    (SymTerm.app1 (.cvt true st sd dt dw) a).denote I s = some (.int (v % (2 : ℤ) ^ dt.bits)) := by
  subst hdw
  simp only [SymTerm.denote, ha, app1, asInt, Option.bind_some, Fn1.eval, ↓reduceIte,
    Int.emod_emod, toSigned_emod_eq st hlo hhi, ne_eq, not_true_eq_false, and_false,
    Option.map_some]

theorem rule_ibin_add_s_mod (I : SymInterp) (s : List ℤ) {w : Width} {a b : SymTerm} {v vb : ℤ}
    (ha : a.denote I s = some (.int (v % (2 : ℤ) ^ w.bits)))
    (hb : b.denote I s = some (.int vb))
    (hvLo : -((2 : ℤ) ^ (w.bits - 1)) ≤ v) (hvHi : v < (2 : ℤ) ^ (w.bits - 1))
    (_hbLo : 0 ≤ vb) (hbHi : vb < (2 : ℤ) ^ (w.bits - 1))
    (hsumLo : 0 ≤ v + vb) (hsumHi : v + vb < (2 : ℤ) ^ w.bits) :
    (SymTerm.app2 (.ibin .add ⟨.s, w⟩) a b).denote I s = some (.int (v + vb)) := by
  have hsa : toSigned w (v % (2 : ℤ) ^ w.bits) = v := toSigned_emod_eq w hvLo hvHi
  have hsb : toSigned w vb = vb := by simp [toSigned, not_le.mpr hbHi]
  simp only [SymTerm.denote, ha, hb, app2, asInt, Option.bind_some, Fn2.eval, ITy.read,
    ↓reduceIte, hsa, hsb, IBin.eval, Option.map_some, Int.emod_eq_of_lt hsumLo hsumHi]

theorem ite_one_zero_eq_one_iff {P : Prop} [Decidable P] :
    (if P then (1 : ℤ) else 0) = 1 ↔ P := by
  split_ifs <;> simp_all

theorem ite_one_zero_ne_one_iff {P : Prop} [Decidable P] :
    (if P then (1 : ℤ) else 0) ≠ 1 ↔ ¬ P := by
  split_ifs <;> simp_all

theorem one_sub_ite_one_zero_eq_one_iff {P : Prop} [Decidable P] :
    1 - (if P then (1 : ℤ) else 0) = 1 ↔ ¬ P := by
  split_ifs <;> simp_all

theorem exists_not_bot_of_exists_one_sub_ite {S : Finset ℤ} {f : ℤ → ExtReal ℝ}
    (h : ∃ j ∈ S, 1 - (if f j = ⊥ then (1 : ℤ) else 0) = 1) :
    ∃ j ∈ S, f j ≠ ⊥ := by
  rcases h with ⟨j, hj, h1⟩
  exact ⟨j, hj, one_sub_ite_one_zero_eq_one_iff.mp h1⟩

theorem forall_bot_of_not_exists_one_sub_ite {S : Finset ℤ} {f : ℤ → ExtReal ℝ}
    (h : ¬ ∃ j ∈ S, 1 - (if f j = ⊥ then (1 : ℤ) else 0) = 1) :
    ∀ j ∈ S, f j = ⊥ := by
  intro j hj
  by_contra hne
  exact h ⟨j, hj, one_sub_ite_one_zero_eq_one_iff.mpr hne⟩

end PtxSem.Symbolic.Reconstruct
