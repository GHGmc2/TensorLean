import Reconstruct.Rules
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! General soundness theorems for `Check/Rewrite` rules (`NORMAL_FORM.md` N1–N10, C1–C19,
R1–R16, L1, F1) and `SpecEquivalence.equalBy` join primitives over `SymTerm.denote`.

All theorems here are strictly kernel-independent (shared uniformly across FA2, FA3, FA4,
and Liger) and proved cleanly with zero `sorry` and zero external solver axioms. -/

namespace PtxSem.Symbolic.Reconstruct
open PtxSem.Semantics PtxSem.Symbolic SymValue

/-! ## 1. Prefix, Interval, Adjacent, Neighbor, Single-Key, Empty & Reflected Reductions -/

/-- `Rules.prefixSum` (ge-masked form):
`Σ_{j ∈ [l, h)} (D ≤ j ? 0 : f j) = Σ_{j ∈ [l, D)} f j` whenever `D ≤ h`. -/
theorem finset_sum_Ico_ite_ge_zero {l h D : ℤ} (hDh : D ≤ h) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, if D ≤ j then (0 : ℝ) else f j) =
      ∑ j ∈ Finset.Ico l D, f j := by
  have h1 : (∑ j ∈ Finset.Ico l h, if D ≤ j then (0 : ℝ) else f j) =
      ∑ j ∈ Finset.Ico l h, if j < D then f j else (0 : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j < D
    · have hnge : ¬ (D ≤ j) := not_le.mpr hlt
      simp [hlt, hnge]
    · have hge : D ≤ j := not_lt.mp hlt
      simp [hlt, hge]
  rw [h1, finset_sum_Ico_ite_lt, min_eq_right hDh]

/-- Suffix-masked `Finset.Ico 0 n` sum shifted to `[0, n - min n (max 0 D))`. -/
theorem finset_sum_Ico_ite_ge_shift (n D : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 n, if D ≤ j then f j else (0 : ℝ)) =
      ∑ j ∈ Finset.Ico 0 (n - min n (max 0 D)), f (min n (max 0 D) + j) := by
  set s : ℤ := min n (max 0 D)
  by_cases hn : n ≤ 0
  · have hs : s = n := min_eq_left (le_trans hn (le_max_left 0 D))
    have h1 : Finset.Ico (0 : ℤ) n = ∅ := Finset.Ico_eq_empty_of_le hn
    have h2 : Finset.Ico (0 : ℤ) (n - s) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [h1, h2]; simp
  · have h0s : 0 ≤ s := le_min (by omega) (le_max_left 0 D)
    have hsn : s ≤ n := min_le_left n (max 0 D)
    have hsplit : Finset.Ico (0 : ℤ) n = Finset.Ico (0 : ℤ) s ∪ Finset.Ico s n :=
      (Finset.Ico_union_Ico_eq_Ico h0s hsn).symm
    have hdisj : Disjoint (Finset.Ico (0 : ℤ) s) (Finset.Ico s n) :=
      Finset.Ico_disjoint_Ico_consecutive 0 s n
    rw [hsplit, Finset.sum_union hdisj]
    have hleft : (∑ j ∈ Finset.Ico 0 s, if D ≤ j then f j else (0 : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have ⟨hj0, hjs⟩ := Finset.mem_Ico.mp hj
      have hlt : j < D := by
        have h1 : j < max 0 D := lt_of_lt_of_le hjs (min_le_right n (max 0 D))
        omega
      simp [not_le.mpr hlt]
    rw [hleft, zero_add]
    have hright : (∑ j ∈ Finset.Ico s n, if D ≤ j then f j else (0 : ℝ)) =
        ∑ j ∈ Finset.Ico s n, f j := by
      apply Finset.sum_congr rfl
      intro j hj
      have ⟨hsj, hjn⟩ := Finset.mem_Ico.mp hj
      have hDj : D ≤ j := by
        have hsmax : s = max 0 D := by
          have : s < n := lt_of_le_of_lt hsj hjn
          simp only [s] at this ⊢
          exact min_eq_right (by omega)
        have : D ≤ s := by rw [hsmax]; exact le_max_right 0 D
        omega
      simp [hDj]
    rw [hright]
    refine Finset.sum_bij (fun j _ => j - s) ?_ ?_ ?_ ?_
    · intro j hj; have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro k hk
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact ⟨s + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; congr 1; omega

/-- Suffix-masked `Finset.Ico 0 n` sum shift allowing ring-equivalent thresholds `d₁ = d₂`. -/
theorem finset_sum_Ico_ite_ge_shift_eq {n d₁ d₂ : ℤ} {f : ℤ → ℝ} (hd : d₁ = d₂) :
    (∑ j ∈ Finset.Ico 0 n, if d₁ ≤ j then f j else (0 : ℝ)) =
      ∑ j ∈ Finset.Ico 0 (n - min n (max 0 d₂)), f (min n (max 0 d₂) + j) := by
  subst hd; exact finset_sum_Ico_ite_ge_shift n d₁ f

/-- `Int.cast 0`-branch variant of `finset_sum_Ico_ite_ge_shift_eq`. -/
theorem finset_sum_Ico_ite_ge_shift_int0_eq {n d₁ d₂ : ℤ} {f : ℤ → ℝ} (hd : d₁ = d₂) :
    (∑ j ∈ Finset.Ico 0 n, if d₁ ≤ j then f j else ((0 : ℤ) : ℝ)) =
      ∑ j ∈ Finset.Ico 0 (n - min n (max 0 d₂)), f (min n (max 0 d₂) + j) := by
  subst hd; simp only [Int.cast_zero]; exact finset_sum_Ico_ite_ge_shift n d₁ f

/-- Commuted-addition (`j + min ...`) variant of `finset_sum_Ico_ite_ge_shift_int0_eq`. -/
theorem finset_sum_Ico_ite_ge_shift_int0_comm_eq {n d₁ d₂ : ℤ} {f : ℤ → ℝ} (hd : d₁ = d₂) :
    (∑ j ∈ Finset.Ico 0 n, if d₁ ≤ j then f j else ((0 : ℤ) : ℝ)) =
      ∑ j ∈ Finset.Ico 0 (n - min n (max 0 d₂)), f (j + min n (max 0 d₂)) := by
  rw [finset_sum_Ico_ite_ge_shift_int0_eq hd]
  apply Finset.sum_congr rfl; intro j _; rw [add_comm]

/-- If `c = if P then a else b` with `c ≠ a`, then `¬ P ∧ c = b`. -/
theorem not_cond_and_eq_of_eq_ite_left {P : Prop} [Decidable P] {c a b : ℤ}
    (hca : c ≠ a) (h : c = if P then a else b) : ¬ P ∧ c = b := by
  by_cases hp : P
  · simp [hp] at h; exact absurd h hca
  · simp [hp] at h; exact ⟨hp, h⟩

/-- If `c = if P then a else b` with `c ≠ b`, then `P ∧ c = a`. -/
theorem cond_and_eq_of_eq_ite_right {P : Prop} [Decidable P] {c a b : ℤ}
    (hcb : c ≠ b) (h : c = if P then a else b) : P ∧ c = a := by
  by_cases hp : P
  · simp [hp] at h; exact ⟨hp, h⟩
  · simp [hp] at h; exact absurd h hcb

/-- Opaque linear consequence: `0 < E` and `Y = E - 1` imply `0 ≤ Y` (for any `E`, including `ite`). -/
theorem nonneg_of_pos_and_eq_sub_one {E Y : ℤ} (hpos : 0 < E) (heq : Y = E - 1) : 0 ≤ Y := by
  omega

/-- Opaque linear consequence: `0 < E + 0` and `Y = E - 1` imply `0 ≤ Y` (for any `E`, including `ite`). -/
theorem nonneg_of_pos_add_zero_and_eq_sub_one {E Y : ℤ} (hpos : 0 < E + 0) (heq : Y = E - 1) : 0 ≤ Y := by
  omega

/-- `Rules.prefixSum` (lt-masked form with `D ≤ h`):
`Σ_{j ∈ [l, h)} (j < D ? f j : 0) = Σ_{j ∈ [l, D)} f j`. -/
theorem finset_sum_Ico_ite_lt_le {l h D : ℤ} (hDh : D ≤ h) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, if j < D then f j else (0 : ℝ)) =
      ∑ j ∈ Finset.Ico l D, f j := by
  rw [finset_sum_Ico_ite_lt, min_eq_right hDh]

/-- `Rules.prefixSum` (interval form for sums):
`Σ_{j ∈ [l, h)} (L ≤ j ∧ j < H ? f j : 0) = Σ_{j ∈ [max l L, min h H)} f j`. -/
theorem finset_sum_Ico_ite_interval (l h L H : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, if L ≤ j ∧ j < H then f j else (0 : ℝ)) =
      ∑ j ∈ Finset.Ico (max l L) (min h H), f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
  tauto

/-- `Rules.prefixSum` (interval form for `ExtReal ℝ` maxima):
`sup_{j ∈ [l, h)} (L ≤ j ∧ j < H ? f j : ⊥) = sup_{j ∈ [max l L, min h H)} f j`. -/
theorem finset_sup_Ico_ite_interval (l h L H : ℤ) (f : ℤ → ExtReal ℝ) :
    (Finset.Ico l h).sup (fun j => if L ≤ j ∧ j < H then f j else (⊥ : ExtReal ℝ)) =
      (Finset.Ico (max l L) (min h H)).sup f := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    by_cases hcond : L ≤ j ∧ j < H
    · simp only [hcond]
      apply Finset.le_sup (f := f)
      simp only [Finset.mem_Ico, max_le_iff, lt_min_iff] at hj ⊢
      exact ⟨⟨hj.1, hcond.1⟩, ⟨hj.2, hcond.2⟩⟩
    · simp [hcond]
  · apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_Ico, max_le_iff, lt_min_iff] at hj
    have hmem : j ∈ Finset.Ico l h := Finset.mem_Ico.mpr ⟨hj.1.1, hj.2.1⟩
    have hcond : L ≤ j ∧ j < H := ⟨hj.1.2, hj.2.2⟩
    have hle := Finset.le_sup (f := fun j => if L ≤ j ∧ j < H then f j else (⊥ : ExtReal ℝ)) hmem
    simpa [hcond] using hle

/-- A masked max cut whose mask is `j < D` on its range (`hc`, a cited obligation: a signed compare's
`toSigned j < toSigned D ↔ j < D` there): `sup_{j ∈ [l, h)} (c j ? f j : ⊥) = sup_{j ∈ [l, min h D)} f j`. -/
theorem finset_sup_Ico_ite_cut {l h D : ℤ} {c : ℤ → Prop} [DecidablePred c]
    (hc : ∀ j, l ≤ j → j < h → (c j ↔ j < D)) (f : ℤ → ExtReal ℝ) :
    (Finset.Ico l h).sup (fun j => if c j then f j else (⊥ : ExtReal ℝ)) =
      (Finset.Ico l (min h D)).sup f := by
  rw [← finset_sup_Ico_ite_lt l h D f]
  apply Finset.sup_congr rfl
  intro j hj
  simp only [Finset.mem_Ico] at hj
  simp only [hc j hj.1 hj.2]

/-- `Rules.prefixSum` (`D ≤ j` masked sum) lifted to `SymTerm.denote`.
Works for ANY condition `cond` equivalent to `D ≤ j` on `[lo, hi)`. -/
theorem rule_prefixSum_ge_radd (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi D cond body : SymTerm} {l h d : ℤ} (f : ℤ → ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hD : D.denote I s = some (.int d))
    (hdh : d ≤ h)
    (hcond : ∀ j ∈ Finset.Ico l h, cond.denote I (j :: s) = some (.int (if d ≤ j then 1 else 0)))
    (hbody : ∀ j ∈ Finset.Ico l d, body.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app3 (.reduce .radd k) lo hi
        (.app3 .selp cond (.app1 (.real .ofInt) (.const 0)) body)).denote I s =
      (SymTerm.app3 (.reduce .radd k) lo D body).denote I s := by
  have hlhs : (SymTerm.app3 (.reduce .radd k) lo hi
      (.app3 .selp cond (.app1 (.real .ofInt) (.const 0)) body)).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l h, if d ≤ j then (0 : ℝ) else f j))) := by
    apply denote_reduce_radd_ofReal I s k (fun j => if d ≤ j then 0 else f j) hlo hhi
    intro j hj
    have hc := hcond j hj
    by_cases hge : d ≤ j
    · simp only [hge, ↓reduceIte] at hc ⊢
      rw [denote_selp_true I (j :: s) hc]
      simpa using denote_real_ofInt I (j :: s) (denote_const I (j :: s) 0)
    · simp only [hge, ↓reduceIte] at hc ⊢
      rw [denote_selp_false I (j :: s) hc (by omega)]
      exact hbody j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, not_le.mp hge⟩)
  have hrhs : (SymTerm.app3 (.reduce .radd k) lo D body).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l d, f j))) :=
    denote_reduce_radd_ofReal I s k f hlo hD hbody
  rw [hlhs, hrhs, finset_sum_Ico_ite_ge_zero hdh]

/-- `Rules.prefixSum` (`j < D` masked sum with `D ≤ hi`) lifted to `SymTerm.denote`. -/
theorem rule_prefixSum_lt_radd (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi D cond body : SymTerm} {l h d : ℤ} (f : ℤ → ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hD : D.denote I s = some (.int d))
    (hdh : d ≤ h)
    (hcond : ∀ j ∈ Finset.Ico l h, cond.denote I (j :: s) = some (.int (if j < d then 1 else 0)))
    (hbody : ∀ j ∈ Finset.Ico l d, body.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app3 (.reduce .radd k) lo hi
        (.app3 .selp cond body (.app1 (.real .ofInt) (.const 0)))).denote I s =
      (SymTerm.app3 (.reduce .radd k) lo D body).denote I s := by
  have hlhs : (SymTerm.app3 (.reduce .radd k) lo hi
      (.app3 .selp cond body (.app1 (.real .ofInt) (.const 0)))).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l h, if j < d then f j else (0 : ℝ)))) := by
    apply denote_reduce_radd_ofReal I s k (fun j => if j < d then f j else 0) hlo hhi
    intro j hj
    have hc := hcond j hj
    by_cases hlt : j < d
    · simp only [hlt, ↓reduceIte] at hc ⊢
      rw [denote_selp_true I (j :: s) hc]
      exact hbody j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩)
    · simp only [hlt, ↓reduceIte] at hc ⊢
      rw [denote_selp_false I (j :: s) hc (by omega)]
      simpa using denote_real_ofInt I (j :: s) (denote_const I (j :: s) 0)
  have hrhs : (SymTerm.app3 (.reduce .radd k) lo D body).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l d, f j))) :=
    denote_reduce_radd_ofReal I s k f hlo hD hbody
  rw [hlhs, hrhs, finset_sum_Ico_ite_lt_le hdh]

/-- `Rules.prefixSum` (interval form for sums) lifted to `SymTerm.denote`. -/
theorem rule_prefixSum_interval_radd (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi L H cond body : SymTerm} {l h loB hiB : ℤ} (f : ℤ → ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hL : L.denote I s = some (.int loB))
    (hH : H.denote I s = some (.int hiB))
    (hcond : ∀ j ∈ Finset.Ico l h,
      cond.denote I (j :: s) = some (.int (if loB ≤ j ∧ j < hiB then 1 else 0)))
    (hbody : ∀ j ∈ Finset.Ico (max l loB) (min h hiB),
      body.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app3 (.reduce .radd k) lo hi
        (.app3 .selp cond body (.app1 (.real .ofInt) (.const 0)))).denote I s =
      (SymTerm.app3 (.reduce .radd k) (.app2 (.zbin .max .int) lo L)
        (.app2 (.zbin .min .int) hi H) body).denote I s := by
  have hlhs : (SymTerm.app3 (.reduce .radd k) lo hi
      (.app3 .selp cond body (.app1 (.real .ofInt) (.const 0)))).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l h, if loB ≤ j ∧ j < hiB then f j else (0 : ℝ)))) := by
    apply denote_reduce_radd_ofReal I s k (fun j => if loB ≤ j ∧ j < hiB then f j else 0) hlo hhi
    intro j hj
    have hc := hcond j hj
    by_cases hI : loB ≤ j ∧ j < hiB
    · simp only [hI] at hc ⊢
      rw [denote_selp_true I (j :: s) hc]
      have hj' := Finset.mem_Ico.mp hj
      exact hbody j (Finset.mem_Ico.mpr ⟨max_le hj'.1 hI.1, lt_min hj'.2 hI.2⟩)
    · simp only [hI, ↓reduceIte] at hc ⊢
      rw [denote_selp_false I (j :: s) hc (by omega)]
      simpa using denote_real_ofInt I (j :: s) (denote_const I (j :: s) 0)
  have hrhs : (SymTerm.app3 (.reduce .radd k) (.app2 (.zbin .max .int) lo L)
      (.app2 (.zbin .min .int) hi H) body).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico (max l loB) (min h hiB), f j))) :=
    denote_reduce_radd_ofReal I s k f (denote_zbin_max I s hlo hL) (denote_zbin_min I s hhi hH) hbody
  rw [hlhs, hrhs, finset_sum_Ico_ite_interval]

/-- General `ℤ`-interval splitting: `l ≤ m → m ≤ h → Σ_[l, m) f + Σ_[m, h) f = Σ_[l, h) f`. -/
theorem finset_sum_Ico_consecutive_int {l m h : ℤ} (hlm : l ≤ m) (hmh : m ≤ h) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l m, f j) + (∑ j ∈ Finset.Ico m h, f j) =
      ∑ j ∈ Finset.Ico l h, f j := by
  have hdisj : Disjoint (Finset.Ico l m) (Finset.Ico m h) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  rw [← Finset.sum_union hdisj, Finset.Ico_union_Ico_eq_Ico hlm hmh]

/-- `Rules.adjacentJoined` (R9):
`(Σ_{j ∈ [0, a)} f j) + (Σ_{j ∈ [0, b)} f (a + j)) = Σ_{j ∈ [0, a + b)} f j` for `0 ≤ a, 0 ≤ b`. -/
theorem finset_sum_Ico_adjacent {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 a, f j) + (∑ j ∈ Finset.Ico 0 b, f (a + j)) =
      ∑ j ∈ Finset.Ico 0 (a + b), f j := by
  have hshift : (∑ j ∈ Finset.Ico 0 b, f (a + j)) = ∑ k ∈ Finset.Ico a (a + b), f k := by
    refine Finset.sum_nbij' (fun j => a + j) (fun k => k - a) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro j _; ring
    · intro k _; ring
    · intro j _; rfl
  rw [hshift]
  exact finset_sum_Ico_consecutive_int ha (by omega) f

/-- `Rules.adjacentJoined` with aligned upper bound and term congruence:
`(Σ_{j ∈ [0, a)} f j) + (Σ_{j ∈ [0, b)} g j) = Σ_{j ∈ [0, c)} f j` when `0 ≤ a`, `0 ≤ b`,
`a + b = c`, and `∀ j ∈ Ico 0 b, g j = f (a + j)`. -/
theorem finset_sum_Ico_adjacent_aligned {a b c : ℤ} {f g : ℤ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b = c)
    (hfg : ∀ j ∈ Finset.Ico 0 b, g j = f (a + j)) :
    (∑ j ∈ Finset.Ico 0 a, f j) + (∑ j ∈ Finset.Ico 0 b, g j) =
      ∑ j ∈ Finset.Ico 0 c, f j := by
  subst hc
  rw [Finset.sum_congr rfl hfg]
  exact finset_sum_Ico_adjacent ha hb f

/-- General congruence form of `Rules.adjacentJoined` allowing distinct body expressions `f₁`, `f₂`, `g`
that agree pointwise modulo integer arithmetic on `[0, a)` and `[0, b)`. -/
theorem finset_sum_Ico_adjacent_congr {a b c : ℤ} {f₁ f₂ g : ℤ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b = c)
    (h1 : ∀ j ∈ Finset.Ico 0 a, f₁ j = g j)
    (h2 : ∀ j ∈ Finset.Ico 0 b, f₂ j = g (a + j)) :
    (∑ j ∈ Finset.Ico 0 a, f₁ j) + (∑ j ∈ Finset.Ico 0 b, f₂ j) =
      ∑ j ∈ Finset.Ico 0 c, g j := by
  subst hc
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  exact finset_sum_Ico_adjacent ha hb g

/-- `Rules.adjacentJoined` (cut variant, `cutAt`):
`(Σ_{j ∈ [0, min c N)} f j) + (Σ_{j ∈ [0, N - c)} f (c + j)) = Σ_{j ∈ [0, N)} f j` for any `N : ℤ`, `0 ≤ c`. -/
theorem finset_sum_Ico_adjacent_cut {c N : ℤ} (hc : 0 ≤ c) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 (min c N), f j) + (∑ j ∈ Finset.Ico 0 (N - c), f (c + j)) =
      ∑ j ∈ Finset.Ico 0 N, f j := by
  by_cases h : c ≤ N
  · rw [min_eq_left h]
    have := finset_sum_Ico_adjacent hc (by omega : 0 ≤ N - c) f
    simpa [add_sub_cancel] using this
  · have hlt : N < c := not_le.mp h
    have hempty : Finset.Ico 0 (N - c) = ∅ := by
      ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [min_eq_right hlt.le, hempty, Finset.sum_empty, add_zero]

/-- `Rules.adjacentJoined` lifted to `SymTerm.denote`. -/
theorem rule_adjacentJoined_radd (I : SymInterp) (s : List ℤ) (k₁ k₂ : Nat)
    {a b ab body₁ body₂ : SymTerm} {va vb : ℤ} (f : ℤ → ℝ)
    (ha : a.denote I s = some (.int va))
    (hb : b.denote I s = some (.int vb))
    (hab : ab.denote I s = some (.int (va + vb)))
    (hva0 : 0 ≤ va) (hvb0 : 0 ≤ vb)
    (hbody₁ : ∀ j ∈ Finset.Ico 0 va, body₁.denote I (j :: s) = some (.real (ofReal (f j))))
    (hbody₂ : ∀ j ∈ Finset.Ico 0 vb, body₂.denote I (j :: s) = some (.real (ofReal (f (va + j)))))
    (hbodyFull : ∀ j ∈ Finset.Ico 0 (va + vb), body₁.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app2 (.real .add)
        (.app3 (.reduce .radd k₁) (.const 0) a body₁)
        (.app3 (.reduce .radd k₂) (.const 0) b body₂)).denote I s =
      (SymTerm.app3 (.reduce .radd k₁) (.const 0) ab body₁).denote I s := by
  have h1 := denote_reduce_radd_ofReal I s k₁ f (denote_const I s 0) ha hbody₁
  have h2 := denote_reduce_radd_ofReal I s k₂ (fun j => f (va + j)) (denote_const I s 0) hb hbody₂
  have h3 := denote_reduce_radd_ofReal I s k₁ f (denote_const I s 0) hab hbodyFull
  rw [denote_real_add I s h1 h2, h3, finset_sum_Ico_adjacent hva0 hvb0]

/-- `Rules.neighborJoined` (R14, top neighbor):
`(Σ_{j ∈ [0, b)} f j) + f b = Σ_{j ∈ [0, b + 1)} f j` for `0 ≤ b`. -/
theorem finset_sum_Ico_neighbor_top {b : ℤ} (hb : 0 ≤ b) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 b, f j) + f b = ∑ j ∈ Finset.Ico 0 (b + 1), f j :=
  finset_sum_Ico_step_top hb f

/-- `Rules.neighborJoined` (R14, bottom neighbor):
`(Σ_{j ∈ [0, b)} f j) + f (-1) = Σ_{j ∈ [0, b + 1)} f (j - 1)` for `0 ≤ b`. -/
theorem finset_sum_Ico_neighbor_bot {b : ℤ} (hb : 0 ≤ b) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 b, f j) + f (-1) = ∑ j ∈ Finset.Ico 0 (b + 1), f (j - 1) := by
  have h1 : (∑ j ∈ Finset.Ico 0 (b + 1), f (j - 1)) = ∑ k ∈ Finset.Ico (-1) b, f k := by
    refine Finset.sum_nbij' (fun j => j - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro j _; ring
    · intro k _; ring
    · intro j _; rfl
  have hconsec := finset_sum_Ico_consecutive_int (by omega : (-1 : ℤ) ≤ 0) hb f
  rw [h1, ← hconsec, show (0 : ℤ) = (-1 : ℤ) + 1 by omega, ← finset_sum_Ico_singleton]
  ring

/-- `Rules.singleKeyReduction` (sum): `Σ_{j ∈ [l, l + 1)} f j = f l`. -/
theorem finset_sum_Ico_single_eq {l h : ℤ} (hh : h = l + 1) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, f j) = f l := by
  subst hh; exact (finset_sum_Ico_singleton l f).symm

/-- `Rules.singleKeyReduction` (max): `sup_{j ∈ [l, l + 1)} f j = f l`. -/
theorem finset_sup_Ico_single_eq {l h : ℤ} (hh : h = l + 1) (f : ℤ → ExtReal ℝ) :
    (Finset.Ico l h).sup f = f l := by
  subst hh
  have hsing : Finset.Ico l (l + 1) = {l} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hsing, Finset.sup_singleton]

/-- R12 Empty range (sum): `h ≤ l → Σ_{j ∈ [l, h)} f j = 0`. -/
theorem finset_sum_Ico_empty_of_le {l h : ℤ} (hle : h ≤ l) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, f j) = 0 := by
  rw [Finset.Ico_eq_empty (not_lt.mpr hle), Finset.sum_empty]

/-- R12 Empty range (max): `h ≤ l → sup_{j ∈ [l, h)} f j = ⊥`. -/
theorem finset_sup_Ico_empty_of_le {l h : ℤ} (hle : h ≤ l) (f : ℤ → ExtReal ℝ) :
    (Finset.Ico l h).sup f = ⊥ := by
  rw [Finset.Ico_eq_empty (not_lt.mpr hle), Finset.sup_empty]

/-- R11 / R13 Offset range: `Σ_{j ∈ [lo, hi)} f j = Σ_{k ∈ [0, hi - lo)} f (lo + k)`. -/
theorem finset_sum_Ico_rebase (lo hi : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico lo hi, f j) = ∑ k ∈ Finset.Ico 0 (hi - lo), f (lo + k) := by
  refine Finset.sum_nbij' (fun j => j - lo) (fun k => lo + k) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
  · intro j _; ring
  · intro k _; ring
  · intro j _; congr 1; ring

/-- `SpecEquivalence.reflectedKey` (sum): `Σ_{j ∈ [0, n)} f (n - 1 - j) = Σ_{j ∈ [0, n)} f j`.
Used for backward-stepping loops such as FA2 `flash_fwd_kernel` (`n_block = n_block_max - 1` down to `0`). -/
theorem finset_sum_Ico_reflect (n : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 n, f (n - 1 - j)) = ∑ j ∈ Finset.Ico 0 n, f j := by
  refine Finset.sum_nbij' (fun j => n - 1 - j) (fun k => n - 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
  · intro j _; ring
  · intro k _; ring
  · intro j _; rfl

/-- `SpecEquivalence.reflectedKey` (max): `sup_{j ∈ [0, n)} f (n - 1 - j) = sup_{j ∈ [0, n)} f j`. -/
theorem finset_sup_Ico_reflect (n : ℤ) (f : ℤ → ExtReal ℝ) :
    (Finset.Ico 0 n).sup (fun j => f (n - 1 - j)) = (Finset.Ico 0 n).sup f := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    apply Finset.le_sup (f := f)
    simp only [Finset.mem_Ico] at hj ⊢; omega
  · apply Finset.sup_le
    intro k hk
    have hmem : n - 1 - k ∈ Finset.Ico 0 n := by simp only [Finset.mem_Ico] at hk ⊢; omega
    have hle := Finset.le_sup (f := fun j => f (n - 1 - j)) hmem
    simpa [sub_sub_cancel] using hle

/-- R15 `dependentNestUnrolled` (2-element case, e.g., FA2 non-even main blocks + last block). -/
theorem finset_sum_Ico_two (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 2, f j) = f 0 + f 1 := by
  rw [show (2 : ℤ) = 1 + 1 by rfl, ← finset_sum_Ico_step_top (by omega : (0 : ℤ) ≤ 1),
    show (1 : ℤ) = 0 + 1 by rfl, ← finset_sum_Ico_singleton]

/-- `Rules.stridedNestFlattened` & `equalBy.byResidues`:
`Σ_{r ∈ [0, m)} Σ_{j ∈ [0, n)} f (b + m * j + r) = Σ_{k ∈ [b, b + m * n)} f k` for `0 < m`, `0 ≤ n`. -/
theorem finset_sum_Ico_strided_flatten {b m n : ℤ} (hm : 0 < m) (_hn : 0 ≤ n) (f : ℤ → ℝ) :
    (∑ r ∈ Finset.Ico 0 m, ∑ j ∈ Finset.Ico 0 n, f (b + m * j + r)) =
      ∑ k ∈ Finset.Ico b (b + m * n), f k := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p : ℤ × ℤ => b + m * p.2 + p.1)
    (fun k => ((k - b) % m, (k - b) / m)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp ⊢
    constructor
    · nlinarith
    · nlinarith
  · intro k hk
    simp only [Finset.mem_product, Finset.mem_Ico] at hk ⊢
    have hmod0 : 0 ≤ (k - b) % m := Int.emod_nonneg _ (ne_of_gt hm)
    have hmodlt : (k - b) % m < m := Int.emod_lt_of_pos _ hm
    have hdiv0 : 0 ≤ (k - b) / m := Int.ediv_nonneg (by omega) hm.le
    have hdivEq := Int.emod_add_mul_ediv (k - b) m
    have hdivlt : (k - b) / m < n := by nlinarith
    exact ⟨⟨hmod0, hmodlt⟩, ⟨hdiv0, hdivlt⟩⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp
    ext
    · simp only [show b + m * p.2 + p.1 - b = m * p.2 + p.1 by ring]
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hp.1.1 hp.1.2]
    · simp only [show b + m * p.2 + p.1 - b = m * p.2 + p.1 by ring]
      rw [Int.mul_add_ediv_left _ _ (ne_of_gt hm), Int.ediv_eq_zero_of_lt hp.1.1 hp.1.2, add_zero]
  · intro k _
    have hdivEq := Int.emod_add_mul_ediv (k - b) m
    linarith
  · intro p _; rfl

/-- `equalBy.reducePrefix`:
If `lo ≤ hi ≤ hi'` (or `hi ≤ hi'`) and `f j = 0` for `j ∈ [hi, hi')`, then `Σ_[lo, hi') f = Σ_[lo, hi) f`. -/
theorem finset_sum_Ico_prefix_tail_zero {lo hi hi' : ℤ} (hlo : lo ≤ hi) (hhi : hi ≤ hi')
    (f : ℤ → ℝ) (htail : ∀ j ∈ Finset.Ico hi hi', f j = 0) :
    (∑ j ∈ Finset.Ico lo hi', f j) = ∑ j ∈ Finset.Ico lo hi, f j := by
  have hconsec := finset_sum_Ico_consecutive_int hlo hhi f
  rw [← hconsec, Finset.sum_eq_zero htail, add_zero]

/-! ## 2. Real, Transcendental, Online-Softmax & Running-Max Rules -/

/-- `SpecEquivalence.expLog` (C14): `0 < r → exp (log r) = r` lifted to `SymTerm.denote`. -/
theorem rule_expLog (I : SymInterp) (s : List ℤ) {a : SymTerm} {r : ℝ}
    (ha : a.denote I s = some (.real (ofReal r))) (hpos : 0 < r) :
    (SymTerm.app1 (.real .exp) (.app1 (.real .log) a)).denote I s = a.denote I s := by
  rw [denote_real_exp I s (denote_real_log I s ha hpos), ha, Real.exp_log hpos]

/-- `SpecEquivalence.logOfQuotientByExp`: `0 < a → log (a / exp b) = log a - b`. -/
theorem real_log_div_exp {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log (a / Real.exp b) = Real.log a - b := by
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt (Real.exp_pos b)), Real.log_exp]

/-- Exact `ex2` / `log2e` cancellation used by FA2/FA3/FA4 online softmax:
`exp ((x * (s / log 2)) * log 2) = exp (x * s)`. -/
theorem real_exp_mul_div_log2_mul_log2 (x s : ℝ) :
    Real.exp ((x * (s / Real.log 2)) * Real.log 2) = Real.exp (x * s) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  congr 1
  field_simp [hlog2]

/-- Exact `ex2` / `log2e` shifted cancellation:
`exp ((x * (s / log 2) - m * (s / log 2)) * log 2) = exp (x * s - m * s)`. -/
theorem real_exp_sub_mul_div_log2_mul_log2 (x m s : ℝ) :
    Real.exp ((x * (s / Real.log 2) - m * (s / Real.log 2)) * Real.log 2) =
      Real.exp (x * s - m * s) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  congr 1
  field_simp [hlog2]

/-- `Rules.telescopingProduct` (exponential difference form, online softmax rescaling):
`lo ≤ hi → ∏ k ∈ [lo, hi), exp (g k - g (k + 1)) = exp (g lo - g hi)`. -/
theorem finset_prod_Ico_exp_sub_telescope {lo hi : ℤ} (hle : lo ≤ hi) (g : ℤ → ℝ) :
    (∏ k ∈ Finset.Ico lo hi, Real.exp (g k - g (k + 1))) = Real.exp (g lo - g hi) := by
  rw [← Real.exp_sum]
  congr 1
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, hi = lo + n := ⟨(hi - lo).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : Finset.Ico lo (lo + ↑(m + 1)) = insert (lo + ↑m) (Finset.Ico lo (lo + ↑m)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : lo + ↑m ∉ Finset.Ico lo (lo + ↑m) := by simp
    rw [hstep, Finset.sum_insert hnotmem, ih (by omega)]
    push_cast
    have harg : lo + ((m : ℤ) + 1) = lo + (m : ℤ) + 1 := by ring
    rw [harg]
    ring

/-- `Rules.telescopingProduct` (quotient form):
`lo ≤ hi → (∀ k ∈ [lo, hi + 1), g k ≠ 0) → ∏ k ∈ [lo, hi), g k / g (k + 1) = g lo / g hi`. -/
theorem finset_prod_Ico_div_telescope {lo hi : ℤ} (hle : lo ≤ hi) (g : ℤ → ℝ)
    (hne : ∀ k ∈ Finset.Ico lo (hi + 1), g k ≠ 0) :
    (∏ k ∈ Finset.Ico lo hi, g k / g (k + 1)) = g lo / g hi := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, hi = lo + n := ⟨(hi - lo).toNat, by omega⟩
  induction n with
  | zero =>
    have h0 : g lo ≠ 0 := hne lo (by simp)
    simp [div_self h0]
  | succ m ih =>
    have hstep : Finset.Ico lo (lo + ↑(m + 1)) = insert (lo + ↑m) (Finset.Ico lo (lo + ↑m)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : lo + ↑m ∉ Finset.Ico lo (lo + ↑m) := by simp
    have hm : g (lo + ↑m) ≠ 0 := hne (lo + ↑m) (by simp only [Finset.mem_Ico]; omega)
    have hih := ih (by omega) (fun k hk => hne k (by simp only [Finset.mem_Ico] at hk ⊢; omega))
    rw [hstep, Finset.prod_insert hnotmem, hih]
    push_cast
    have harg : lo + ((m : ℤ) + 1) = lo + (m : ℤ) + 1 := by ring
    rw [harg]
    field_simp [hm]

/-- `SpecEquivalence.quotientOutOfSum` (C18): `Σ_{j ∈ S} (f j / d) = (Σ_{j ∈ S} f j) / d`. -/
theorem finset_sum_div_const (S : Finset ℤ) (f : ℤ → ℝ) (d : ℝ) :
    (∑ j ∈ S, f j / d) = (∑ j ∈ S, f j) / d :=
  (Finset.sum_div S f d).symm

/-- `SpecEquivalence.negOutOfSum` (C16): `Σ_{j ∈ S} (-f j) = -(Σ_{j ∈ S} f j)`. -/
theorem finset_sum_neg_eq (S : Finset ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ S, -f j) = -(∑ j ∈ S, f j) :=
  Finset.sum_neg_distrib f

/-- `Rules.carriedStep` (L1, end step):
`0 ≤ e → max (max I (sup_{b ∈ [0, e)} B b)) (B e) = max I (sup_{b ∈ [0, e + 1)} B b)`. -/
theorem carriedStep_rmax_end {e : ℤ} (he : 0 ≤ e) (init : ExtReal ℝ) (B : ℤ → ExtReal ℝ) :
    max (max init ((Finset.Ico 0 e).sup B)) (B e) = max init ((Finset.Ico 0 (e + 1)).sup B) := by
  have hstep : Finset.Ico 0 (e + 1) = insert e (Finset.Ico 0 e) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hstep, Finset.sup_insert, max_assoc]
  congr 1
  exact max_comm _ _

/-- `Rules.carriedStep` (L1, start step):
`0 ≤ e → max (max I (sup_{b ∈ [0, e)} B (b + 1))) (B 0) = max I (sup_{b ∈ [0, e + 1)} B b)`. -/
theorem carriedStep_rmax_start {e : ℤ} (he : 0 ≤ e) (init : ExtReal ℝ) (B : ℤ → ExtReal ℝ) :
    max (max init ((Finset.Ico 0 e).sup (fun b => B (b + 1)))) (B 0) =
      max init ((Finset.Ico 0 (e + 1)).sup B) := by
  have hsup : (Finset.Ico 0 e).sup (fun b => B (b + 1)) = (Finset.Ico 1 (e + 1)).sup B := by
    apply le_antisymm
    · apply Finset.sup_le; intro b hb
      apply Finset.le_sup (f := B)
      simp only [Finset.mem_Ico] at hb ⊢; omega
    · apply Finset.sup_le; intro k hk
      have hmem : k - 1 ∈ Finset.Ico 0 e := by simp only [Finset.mem_Ico] at hk ⊢; omega
      have hle := Finset.le_sup (f := fun b => B (b + 1)) hmem
      simpa [sub_add_cancel] using hle
  have hins : Finset.Ico 0 (e + 1) = insert 0 (Finset.Ico 1 (e + 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsup, hins, Finset.sup_insert, max_assoc]
  congr 1
  exact max_comm _ _

/-! ## 3. Integer, Bitwise, Euclidean, Choice & Wrap Rules -/

/-- `Rules.euclidByDivisor` (quotient): `0 ≤ r → r < d → (q * d + r) / d = q`. -/
theorem int_euclid_div {q d r : ℤ} (hr0 : 0 ≤ r) (hrd : r < d) :
    (q * d + r) / d = q := by
  have hd : 0 < d := lt_of_le_of_lt hr0 hrd
  rw [mul_comm q d, Int.mul_add_ediv_left _ _ (ne_of_gt hd), Int.ediv_eq_zero_of_lt hr0 hrd, add_zero]

/-- `Rules.euclidByDivisor` (remainder): `0 ≤ r → r < d → (q * d + r) % d = r`. -/
theorem int_euclid_mod {q d r : ℤ} (hr0 : 0 ≤ r) (hrd : r < d) :
    (q * d + r) % d = r := by
  rw [mul_comm q d, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrd]

/-- `Rules.highBitsDropLow`: `2^k ∣ hi → 0 ≤ lo → lo < 2^k → ((hi + lo) / 2^k) * 2^k = hi`. -/
theorem int_highBits_drop_low {hi lo : ℤ} {k : Nat}
    (hdvd : (2 : ℤ) ^ k ∣ hi) (hlo0 : 0 ≤ lo) (hlolt : lo < (2 : ℤ) ^ k) :
    ((hi + lo) / (2 : ℤ) ^ k) * (2 : ℤ) ^ k = hi := by
  rcases hdvd with ⟨q, rfl⟩
  have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  rw [Int.mul_add_ediv_left _ _ (ne_of_gt hpos), Int.ediv_eq_zero_of_lt hlo0 hlolt, add_zero, mul_comm]

/-- `SpecEquivalence.roundedUpMin` (C19): `0 < k → 0 ≤ x → min (((x + k - 1) / k) * k) x = x`. -/
theorem int_roundedUp_min {x k : ℤ} (hk : 0 < k) (_hx : 0 ≤ x) :
    min (((x + k - 1) / k) * k) x = x := by
  apply min_eq_right
  have hdiv := Int.emod_add_mul_ediv (x + k - 1) k
  have hmod := Int.emod_lt_of_pos (x + k - 1) hk
  nlinarith

/-- `Rules.choiceOfEqualSides` (C8): `(P → a = b) → (if P then a else b) = b`. -/
theorem ite_eq_right_of_imp {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P → a = b) :
    (if P then a else b) = b := by
  by_cases hp : P
  · simp [hp, h hp]
  · simp [hp]

/-- `Rules.integerChoiceAsSum` (C4): `(if P then a else b) = b + (if P then 1 else 0) * (a - b)`. -/
theorem int_ite_as_sum {P : Prop} [Decidable P] (a b : ℤ) :
    (if P then a else b) = b + (if P then (1 : ℤ) else 0) * (a - b) := by
  split_ifs <;> ring

/-- `equalBy.modWrap`: `0 ≤ y → y < 2^w → A % 2^w = y % 2^w → A % 2^w = y`. -/
theorem int_mod_wrap_eq {A y : ℤ} {w : Nat}
    (hy0 : 0 ≤ y) (hylt : y < (2 : ℤ) ^ w) (hmod : A % (2 : ℤ) ^ w = y % (2 : ℤ) ^ w) :
    A % (2 : ℤ) ^ w = y := by
  rw [hmod, Int.emod_eq_of_lt hy0 hylt]

/-- `equalBy.signedDecode`:
`-2^(w-1) ≤ y < 2^(w-1)` and `0 ≤ B < 2^w` and `B % 2^w = y % 2^w` imply
`(if 2^(w-1) ≤ B then B - 2^w else B) = y`. -/
theorem int_signed_decode_eq {B y : ℤ} {w : Width}
    (hyLo : -((2 : ℤ) ^ (w.bits - 1)) ≤ y) (hyHi : y < (2 : ℤ) ^ (w.bits - 1))
    (hB0 : 0 ≤ B) (hBlt : B < (2 : ℤ) ^ w.bits)
    (hmod : B % (2 : ℤ) ^ w.bits = y % (2 : ℤ) ^ w.bits) :
    toSigned w B = y := by
  have hB : B = y % (2 : ℤ) ^ w.bits := by
    rw [← Int.emod_eq_of_lt hB0 hBlt, hmod]
  rw [hB]
  exact toSigned_emod_eq w hyLo hyHi

/-- `Rules.exactOperation` (general `SymTerm.denote` bridge for any two integer-valued subterms
that denote the same integer). -/
theorem rule_int_subterm_eq {I : SymInterp} {s : List ℤ} {a b : SymTerm} {va vb : ℤ}
    (ha : a.denote I s = some (.int va)) (hb : b.denote I s = some (.int vb)) (heq : va = vb) :
    a.denote I s = b.denote I s :=
  denote_int_eq ha hb heq

/-- `Rules.truncatedEuclidean` (`tdiv`/`tmod` on nonnegatives agree with `ediv`/`emod`). -/
theorem int_tdiv_eq_ediv_nonneg {a b : ℤ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    a.tdiv b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

theorem int_tmod_eq_emod_nonneg {a b : ℤ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    a.tmod b = a % b :=
  Int.tmod_eq_emod_of_nonneg ha

/-- `Int.tmod` on any modular residue `x % 2^w` unconditionally equals Euclidean `%`. -/
theorem int_tmod_emod_pow2 (x : ℤ) (w : Nat) (k : ℤ) :
    Int.tmod (x % (2 : ℤ) ^ w) k = (x % (2 : ℤ) ^ w) % k :=
  Int.tmod_eq_emod_of_nonneg (Int.emod_nonneg x (by positivity))

/-- `Int.tdiv` on any modular residue `x % 2^w` unconditionally equals Euclidean `/`. -/
theorem int_tdiv_emod_pow2 (x : ℤ) (w : Nat) (k : ℤ) :
    Int.tdiv (x % (2 : ℤ) ^ w) k = (x % (2 : ℤ) ^ w) / k :=
  Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg x (by positivity))

/-- `Int.tdiv` on `(x % 2^w) + c` when `0 ≤ c` unconditionally equals Euclidean `/`. -/
theorem int_tdiv_emod_pow2_add_nonneg (x : ℤ) (w : Nat) {c : ℤ} (hc : 0 ≤ c) (k : ℤ) :
    Int.tdiv (x % (2 : ℤ) ^ w + c) k = (x % (2 : ℤ) ^ w + c) / k :=
  Int.tdiv_eq_ediv_of_nonneg (add_nonneg (Int.emod_nonneg x (by positivity)) hc)

/-- Truncated division `a.tdiv b` is nonnegative whenever `0 < b` and `-b < a`
(covers `(N - 1).tdiv B` uniformly even at `N = 0`). -/
theorem int_tdiv_nonneg_of_gt_neg {a b : ℤ} (hb : 0 < b) (ha : -b < a) :
    0 ≤ a.tdiv b := by
  by_cases h : 0 ≤ a
  · rw [Int.tdiv_eq_ediv_of_nonneg h]; exact Int.ediv_nonneg h (by omega)
  · have hneg : (-a).tdiv b = -(a.tdiv b) := Int.neg_tdiv a b
    rw [Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -a by omega),
        Int.ediv_eq_zero_of_lt (show 0 ≤ -a by omega) (by omega)] at hneg
    omega

/-- Upper bound `a.tdiv b * b ≤ max 0 a` whenever `0 < b` and `-b < a`. -/
theorem int_tdiv_mul_le_of_gt_neg {a b : ℤ} (hb : 0 < b) (ha : -b < a) :
    a.tdiv b * b ≤ max 0 a := by
  by_cases h : 0 ≤ a
  · rw [Int.tdiv_eq_ediv_of_nonneg h]
    have h1 := Int.emod_add_mul_ediv a b
    have h2 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    have h3 : a / b * b = b * (a / b) := Int.mul_comm _ _
    have h4 : a ≤ max 0 a := le_max_right 0 a
    omega
  · have hneg : (-a).tdiv b = -(a.tdiv b) := Int.neg_tdiv a b
    rw [Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -a by omega),
        Int.ediv_eq_zero_of_lt (show 0 ≤ -a by omega) (by omega)] at hneg
    have hz : a.tdiv b = 0 := by omega
    rw [hz, zero_mul]
    exact le_max_left 0 a

/-- Linearized product upper bound `a.tdiv b * b ≤ u` whenever `0 < b`, `-b < a`, `0 ≤ u`, and `a ≤ u`. -/
theorem int_tdiv_mul_le_of_le {a b u : ℤ} (hb : 0 < b) (ha : -b < a) (hu : 0 ≤ u) (hle : a ≤ u) :
    a.tdiv b * b ≤ u :=
  le_trans (int_tdiv_mul_le_of_gt_neg hb ha) (max_le hu hle)

/-- Upper bound `a.tdiv b < m` whenever `0 < b`, `-b < a`, `0 < m`, and `a < m`. -/
theorem int_tdiv_lt_of_gt_neg {a b m : ℤ} (_hb : 0 < b) (ha : -b < a) (hm : 0 < m) (hlt : a < m) :
    a.tdiv b < m := by
  by_cases h : 0 ≤ a
  · rw [Int.tdiv_eq_ediv_of_nonneg h]
    have h1 := Int.ediv_le_self b h
    omega
  · have hneg : (-a).tdiv b = -(a.tdiv b) := Int.neg_tdiv a b
    rw [Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -a by omega),
        Int.ediv_eq_zero_of_lt (show 0 ≤ -a by omega) (by omega)] at hneg
    omega

/-- Direct literal-constant unfoldings of `toSigned` for each PTX width (avoids `Width.bits` / `Int.reducePow` overhead). -/
theorem toSigned_w8 (x : ℤ) : toSigned .w8 x = if (128 : ℤ) ≤ x then x - 256 else x := rfl
theorem toSigned_w16 (x : ℤ) : toSigned .w16 x = if (32768 : ℤ) ≤ x then x - 65536 else x := rfl
theorem toSigned_w32 (x : ℤ) : toSigned .w32 x = if (2147483648 : ℤ) ≤ x then x - 4294967296 else x := rfl
theorem toSigned_w64 (x : ℤ) : toSigned .w64 x = if (9223372036854775808 : ℤ) ≤ x then x - 18446744073709551616 else x := rfl

/-- Any `u32` residue plus a bounded offset `c ∈ [-2^32, 2^32)` fits in `s64` without wrapping. -/
theorem toSigned_w64_emod_w32_add_const (x : ℤ) {c : ℤ}
    (hc0 : -4294967296 ≤ c) (hc1 : c < 4294967296) :
    toSigned .w64 (((x % 4294967296) + c) % 18446744073709551616) = (x % 4294967296) + c := by
  have h0 : 0 ≤ x % 4294967296 := Int.emod_nonneg x (by decide)
  have h1 : x % 4294967296 < 4294967296 := Int.emod_lt_of_pos x (by decide)
  rw [toSigned_w64]; split_ifs <;> omega

/-- Unconditional `< 2^33 + 1` bound for 32-bit loop-trip-count ceilings lifted to 64-bit unsigned. -/
theorem emod_w64_max_zero_emod_w32_add_lt (x : ℤ) {c : ℤ}
    (hc0 : -4294967296 ≤ c) (hc1 : c < 4294967296) :
    ((((max (0 : ℤ) (toSigned .w64 (((x % 4294967296) + c) % 18446744073709551616))) % 18446744073709551616) + 1) % 18446744073709551616) < 8589934593 := by
  rw [toSigned_w64_emod_w32_add_const x hc0 hc1]
  have h0 : 0 ≤ x % 4294967296 := Int.emod_nonneg x (by decide)
  have h1 : x % 4294967296 < 4294967296 := Int.emod_lt_of_pos x (by decide)
  have hm0 : 0 ≤ max (0 : ℤ) (x % 4294967296 + c) := le_max_left 0 _
  have hm1 : max (0 : ℤ) (x % 4294967296 + c) < 8589934592 := max_lt (by decide) (by omega)
  rw [Int.emod_eq_of_lt hm0 (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Any unsigned 32-bit / 64-bit word has signed reading strictly below `2^31` / `2^63`. -/
theorem toSigned_w32_lt_of_lt {x : ℤ} (hlt : x < 4294967296) :
    toSigned .w32 x < 2147483648 := by
  rw [toSigned_w32]; split_ifs <;> omega

theorem toSigned_w64_lt_of_lt {x : ℤ} (hlt : x < 18446744073709551616) :
    toSigned .w64 x < 9223372036854775808 := by
  rw [toSigned_w64]; split_ifs <;> omega

/-- Bounded-range identities for `toSigned` (used with `simp (discharger := omega)`). -/
theorem toSigned_w32_of_bounds {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2147483648) :
    toSigned .w32 x = x := by rw [toSigned_w32]; omega

theorem toSigned_w64_of_bounds {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 9223372036854775808) :
    toSigned .w64 x = x := by rw [toSigned_w64]; omega

theorem toSigned_w32_of_lt {x : ℤ} (hlt : x < 2147483648) :
    toSigned .w32 x = x := by rw [toSigned_w32]; omega

theorem toSigned_w64_of_lt {x : ℤ} (hlt : x < 9223372036854775808) :
    toSigned .w64 x = x := by rw [toSigned_w64]; omega

theorem toSigned_w32_of_ge {x : ℤ} (hge : 2147483648 ≤ x) :
    toSigned .w32 x = x - 4294967296 := by rw [toSigned_w32]; omega

theorem toSigned_w64_of_ge {x : ℤ} (hge : 9223372036854775808 ≤ x) :
    toSigned .w64 x = x - 18446744073709551616 := by rw [toSigned_w64]; omega

/-- Sign-extending a 32-bit signed value (mod `2^64`) to 64-bit signed preserves its exact value. -/
theorem toSigned_w64_toSigned_w32_emod {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296) :
    toSigned .w64 ((toSigned .w32 x) % 18446744073709551616) = toSigned .w32 x := by
  rw [toSigned_w32, toSigned_w64]; split_ifs <;> omega

/-- Recovering an unsigned `w`-bit word from its signed interpretation (`toSigned w x = y → x = y % 2^w`). -/
theorem eq_emod_w32_of_toSigned_w32_eq {x y : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (h : toSigned .w32 x = y) : x = y % 4294967296 := by
  rw [← h, toSigned_w32]; split_ifs <;> omega

theorem eq_emod_w64_of_toSigned_w64_eq {x y : ℤ} (h0 : 0 ≤ x) (hlt : x < 18446744073709551616)
    (h : toSigned .w64 x = y) : x = y % 18446744073709551616 := by
  rw [← h, toSigned_w64]; split_ifs <;> omega

/-- Singleton half-open integer interval sums collapse to their single term (for any `AddCommMonoid`). -/
theorem finset_sum_Ico_succ_singleton {α : Type*} [AddCommMonoid α] (a : ℤ) (f : ℤ → α) :
    (∑ i ∈ Finset.Ico a (a + 1), f i) = f a := by
  have h : Finset.Ico a (a + 1) = {a} := by ext x; simp; omega
  rw [h, Finset.sum_singleton]

theorem finset_sum_Ico_zero_one {α : Type*} [AddCommMonoid α] (f : ℤ → α) :
    (∑ i ∈ Finset.Ico (0 : ℤ) (1 : ℤ), f i) = f 0 := by
  have h : Finset.Ico (0 : ℤ) (1 : ℤ) = {0} := by ext x; simp; omega
  rw [h, Finset.sum_singleton]

theorem toSigned_w32_emod_of_bounds {x : ℤ} (h0 : -2147483648 ≤ x) (hlt : x < 2147483648) :
    toSigned .w32 (x % 4294967296) = x := by rw [toSigned_w32]; split_ifs <;> omega

theorem toSigned_w64_emod_of_bounds {x : ℤ} (h0 : -9223372036854775808 ≤ x) (hlt : x < 9223372036854775808) :
    toSigned .w64 (x % 18446744073709551616) = x := by rw [toSigned_w64]; split_ifs <;> omega

theorem toSigned_w32_emod_w64_of_bounds {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2147483648) :
    (toSigned .w32 (x % 4294967296)) % 18446744073709551616 = x := by rw [toSigned_w32]; omega

/-- If the signed 32-bit interpretation of `x % 2^32` is non-negative, zero-extending it to 64 bits
leaves `x % 2^32` unchanged (even when `x` itself is nonlinear). -/
theorem toSigned_w32_emod_w64_of_nonneg {x : ℤ}
    (hs : (0 : ℤ) ≤ toSigned .w32 (x % 4294967296)) :
    (toSigned .w32 (x % 4294967296)) % 18446744073709551616 = x % 4294967296 := by
  rw [toSigned_w32] at hs ⊢; split_ifs at hs ⊢ <;> omega

theorem toSigned_w32_emod_w64_of_nonneg_eq {x y : ℤ} (hxy : x = y)
    (hs : (0 : ℤ) ≤ toSigned .w32 (y % 4294967296)) :
    (toSigned .w32 (x % 4294967296)) % 18446744073709551616 = x % 4294967296 := by
  subst hxy; exact toSigned_w32_emod_w64_of_nonneg hs

/-- Any unsigned 32-bit value fits unconditionally in signed 64-bit range `[0, 2^63)`. -/
theorem toSigned_w64_emod_w32 (x : ℤ) :
    toSigned .w64 (x % 4294967296) = x % 4294967296 := by
  rw [toSigned_w64]
  have h0 : 0 ≤ x % 4294967296 := Int.emod_nonneg x (by decide)
  have h1 : x % 4294967296 < 4294967296 := Int.emod_lt_of_pos x (by decide)
  split_ifs <;> omega

/-- Euclidean quotient of `q * d + r` by `d` for `0 ≤ q`, `0 < d`, `0 ≤ r < d`. -/
theorem int_tdiv_mul_add_of_bounds {q d r : ℤ}
    (hq : 0 ≤ q) (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d) :
    Int.tdiv (q * d + r) d = q := by
  have hqd : 0 ≤ q * d + r := Int.add_nonneg (Int.mul_nonneg hq (le_of_lt hd)) hr0
  rw [Int.tdiv_eq_ediv_of_nonneg hqd, Int.mul_add_ediv_right _ _ (ne_of_gt hd),
    Int.ediv_eq_zero_of_lt hr0 hrd, add_zero]

/-- Euclidean remainder of `q * d + r` modulo `d` for `0 ≤ q`, `0 < d`, `0 ≤ r < d`. -/
theorem int_tmod_mul_add_of_bounds {q d r : ℤ}
    (hq : 0 ≤ q) (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d) :
    Int.tmod (q * d + r) d = r := by
  have hqd : 0 ≤ q * d + r := Int.add_nonneg (Int.mul_nonneg hq (le_of_lt hd)) hr0
  rw [Int.tmod_eq_emod_of_nonneg hqd, Int.mul_add_emod_self_right,
    Int.emod_eq_of_lt hr0 hrd]

/-- Monotonic upper bound for `q * d + r` from `q ≤ Q`, `0 ≤ d`, `r < d`, and `(Q + 1) * d ≤ B`. -/
theorem int_mul_add_lt_of_upper {q Q d r B : ℤ}
    (hq : q ≤ Q) (hd : 0 ≤ d) (hrd : r < d) (hB : (Q + 1) * d ≤ B) :
    q * d + r < B := by
  have h1 : q * d ≤ Q * d := Int.mul_le_mul_of_nonneg_right hq hd
  have h2 : (Q + 1) * d = Q * d + d := by rw [Int.add_mul, Int.one_mul]
  omega

/-- A `w`-bit unsigned value's signed reading equals `0` iff the value itself equals `0`. -/
theorem toSigned_w32_eq_zero_iff {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296) :
    (toSigned .w32 x = (0 : ℤ)) ↔ x = (0 : ℤ) := by rw [toSigned_w32]; split_ifs <;> omega

theorem toSigned_w64_eq_zero_iff {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 18446744073709551616) :
    (toSigned .w64 x = (0 : ℤ)) ↔ x = (0 : ℤ) := by rw [toSigned_w64]; split_ifs <;> omega

/-- If an unsigned 32-bit value has signed reading `≥ k` for some `k ≥ 0`, it lies in `[0, 2^31)`. -/
theorem lt_half32_of_le_toSigned_w32 {k x : ℤ} (hk : (0 : ℤ) ≤ k) (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (hs : k ≤ toSigned .w32 x) : x < (2147483648 : ℤ) := by
  rw [toSigned_w32] at hs; split_ifs at hs <;> omega

theorem lt_half32_of_toSigned_w32_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (hs : (0 : ℤ) ≤ toSigned .w32 x) : x < (2147483648 : ℤ) :=
  lt_half32_of_le_toSigned_w32 (le_refl 0) h0 hlt hs

theorem lt_half64_of_toSigned_w64_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 18446744073709551616)
    (hs : (0 : ℤ) ≤ toSigned .w64 x) : x < (9223372036854775808 : ℤ) := by
  rw [toSigned_w64] at hs; split_ifs at hs <;> omega

/-- `toSigned w x` is congruent to `x` modulo `2^w`. -/
theorem toSigned_emod_pow2 (w : Width) (x : ℤ) :
    (toSigned w x) % (2 : ℤ) ^ w.bits = x % (2 : ℤ) ^ w.bits := by
  unfold toSigned
  split_ifs
  · exact Int.sub_emod_right x ((2 : ℤ) ^ w.bits)
  · rfl

/-- `toSigned` inside modular `+` is unconditionally redundant (`ℤ → ℤ/2^wℤ`). -/
theorem toSigned_add_emod (w : Width) (a b : ℤ) :
    (toSigned w a + toSigned w b) % (2 : ℤ) ^ w.bits = (a + b) % (2 : ℤ) ^ w.bits := by
  rw [Int.add_emod, toSigned_emod_pow2, toSigned_emod_pow2, ← Int.add_emod]

/-- `toSigned` inside modular `-` is unconditionally redundant (`ℤ → ℤ/2^wℤ`). -/
theorem toSigned_sub_emod (w : Width) (a b : ℤ) :
    (toSigned w a - toSigned w b) % (2 : ℤ) ^ w.bits = (a - b) % (2 : ℤ) ^ w.bits := by
  rw [Int.sub_emod, toSigned_emod_pow2, toSigned_emod_pow2, ← Int.sub_emod]

/-- `toSigned` inside modular `*` is unconditionally redundant (`ℤ → ℤ/2^wℤ`). -/
theorem toSigned_mul_emod (w : Width) (a b : ℤ) :
    (toSigned w a * toSigned w b) % (2 : ℤ) ^ w.bits = (a * b) % (2 : ℤ) ^ w.bits := by
  rw [Int.mul_emod, toSigned_emod_pow2, toSigned_emod_pow2, ← Int.mul_emod]

/-- Low-bit mask `a &&& (2^k - 1)` in `w`-bit unsigned arithmetic equals `a % 2^k` whenever `k ≤ w`. -/
theorem int_bitvec_and_mask_eq_emod {w k : Nat} {a : ℤ} (hk : k ≤ w) :
    (((BitVec.ofNat w (a % (2 : ℤ) ^ w).toNat) &&& (BitVec.ofNat w (2 ^ k - 1))).toNat : ℤ) =
      a % (2 : ℤ) ^ k := by
  have hpow : (0 : ℤ) < (2 : ℤ) ^ w := by positivity
  have hmod0 : 0 ≤ a % (2 : ℤ) ^ w := Int.emod_nonneg a (ne_of_gt hpow)
  have hmodlt : a % (2 : ℤ) ^ w < (2 : ℤ) ^ w := Int.emod_lt_of_pos a hpow
  have hnatlt : (a % (2 : ℤ) ^ w).toNat < 2 ^ w := by
    have h1 : ((a % (2 : ℤ) ^ w).toNat : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hmod0]
      simpa using hmodlt
    exact_mod_cast h1
  have hmasklt : 2 ^ k - 1 < 2 ^ w := by
    have : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnatlt, Nat.mod_eq_of_lt hmasklt,
    Nat.and_two_pow_sub_one_eq_mod]
  have hcast : (((a % (2 : ℤ) ^ w).toNat % 2 ^ k : ℕ) : ℤ) = (a % (2 : ℤ) ^ w) % (2 : ℤ) ^ k := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hmod0]
    norm_cast
  rw [hcast]
  have hdvd : (2 : ℤ) ^ k ∣ (2 : ℤ) ^ w := pow_dvd_pow (2 : ℤ) hk
  exact Int.emod_emod_of_dvd a hdvd

/-- `lowBitsBelow`: an integer in `[0, m)` equals its own remainder modulo `m`. -/
theorem int_low_bits_below {x m : ℤ} (h : 0 ≤ x ∧ x < m) : x % m = x :=
  Int.emod_eq_of_lt h.1 h.2

/-- Nonnegativity of any `BitVec` bitwise-and cast to `ℤ`. -/
theorem int_bitvec_and_nonneg (w a m : Nat) :
    (0 : ℤ) ≤ ((BitVec.ofNat w a &&& BitVec.ofNat w m).toNat : ℤ) :=
  Int.natCast_nonneg _

/-- Upper bound of any `BitVec` bitwise-and cast to `ℤ` by its right mask `m`. -/
theorem int_bitvec_and_le_right (w a m : Nat) :
    ((BitVec.ofNat w a &&& BitVec.ofNat w m).toNat : ℤ) ≤ (m : ℤ) := by
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : (a % 2 ^ w &&& m % 2 ^ w) ≤ m % 2 ^ w := Nat.and_le_right
  have h2 : m % 2 ^ w ≤ m := Nat.mod_le m (2 ^ w)
  exact_mod_cast le_trans h1 h2

/-- Upper bound of any `BitVec` bitwise-and cast to `ℤ` by its left operand `a`. -/
theorem int_bitvec_and_le_left (w a m : Nat) :
    ((BitVec.ofNat w a &&& BitVec.ofNat w m).toNat : ℤ) ≤ (a : ℤ) := by
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : (a % 2 ^ w &&& m % 2 ^ w) ≤ a % 2 ^ w := Nat.and_le_left
  have h2 : a % 2 ^ w ≤ a := Nat.mod_le a (2 ^ w)
  exact_mod_cast le_trans h1 h2

/-- Shifted low-bit mask on `Nat`: for `s + k ≤ w`,
`((x * 2^s) % 2^w) &&& ((2^k - 1) * 2^s) = (x % 2^k) * 2^s`. -/
theorem nat_mul_two_pow_and_shifted_mask {w s k x : Nat} (hsk : s + k ≤ w) :
    ((x * 2 ^ s) % 2 ^ w &&& ((2 ^ k - 1) * 2 ^ s) % 2 ^ w) = (x % 2 ^ k) * 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases hs : s ≤ i
  · by_cases hik : i - s < k
    · have hiw : i < w := by omega
      simp [hs, hik, hiw]
    · simp [hs, hik]
  · simp [hs]

/-- Shifted low-bit mask in `w`-bit unsigned arithmetic on `ℤ`: for `s + k ≤ w` and `0 ≤ x`,
`(BitVec.ofNat w ((x * 2^s) % 2^w).toNat &&& BitVec.ofNat w ((2^k - 1) * 2^s)).toNat = (x % 2^k) * 2^s`. -/
theorem int_bitvec_and_shifted_mask_eq {w s k : Nat} {x : ℤ} (hsk : s + k ≤ w) (hx : 0 ≤ x) :
    (((BitVec.ofNat w ((x * (2 : ℤ) ^ s) % (2 : ℤ) ^ w).toNat) &&&
      (BitVec.ofNat w ((2 ^ k - 1) * 2 ^ s))).toNat : ℤ) =
      (x % (2 : ℤ) ^ k) * (2 : ℤ) ^ s := by
  have hxEq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
  have hmodEq : ((x * (2 : ℤ) ^ s) % (2 : ℤ) ^ w).toNat = (x.toNat * 2 ^ s) % 2 ^ w := by
    have h0 : 0 ≤ (x * (2 : ℤ) ^ s) % (2 : ℤ) ^ w := Int.emod_nonneg _ (by positivity)
    have h1 : (((x * (2 : ℤ) ^ s) % (2 : ℤ) ^ w).toNat : ℤ) = (((x.toNat * 2 ^ s) % 2 ^ w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]
      push_cast
      rw [hxEq]
    exact_mod_cast h1
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, hmodEq, Nat.mod_mod]
  rw [nat_mul_two_pow_and_shifted_mask hsk]
  push_cast
  rw [hxEq]

/-- Concrete-constant variant of `int_bitvec_and_shifted_mask_eq` (takes precomputed constants
`pS = 2^s`, `pW = 2^w`, `pK = 2^k`, `mask = (2^k - 1) * 2^s` matching `CertEmit` literal rendering). -/
theorem int_bitvec_and_shifted_mask_lit {w s k mask : Nat} {pS pW pK x : ℤ}
    (hsk : s + k ≤ w) (hx : 0 ≤ x)
    (hpS : pS = (2 : ℤ) ^ s) (hpW : pW = (2 : ℤ) ^ w) (hpK : pK = (2 : ℤ) ^ k)
    (hmask : mask = (2 ^ k - 1) * 2 ^ s) :
    (((BitVec.ofNat w (((x * pS) % pW) % pW).toNat) &&& (BitVec.ofNat w mask)).toNat : ℤ) =
      (x % pK) * pS := by
  subst hpS hpW hpK hmask
  rw [Int.emod_emod]
  exact int_bitvec_and_shifted_mask_eq hsk hx

/-- Single-modulo concrete-constant variant of `int_bitvec_and_shifted_mask_eq`. -/
theorem int_bitvec_and_shifted_mask_lit1 {w s k mask : Nat} {pS pW pK x : ℤ}
    (hsk : s + k ≤ w) (hx : 0 ≤ x)
    (hpS : pS = (2 : ℤ) ^ s) (hpW : pW = (2 : ℤ) ^ w) (hpK : pK = (2 : ℤ) ^ k)
    (hmask : mask = (2 ^ k - 1) * 2 ^ s) :
    (((BitVec.ofNat w ((x * pS) % pW).toNat) &&& (BitVec.ofNat w mask)).toNat : ℤ) =
      (x % pK) * pS := by
  subst hpS hpW hpK hmask
  exact int_bitvec_and_shifted_mask_eq hsk hx

/-- For nonnegative numerator and denominator, truncated division equals Euclidean division. -/
theorem int_tdiv_eq_ediv_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Int.tdiv a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

/-- For nonnegative numerator and denominator, truncated remainder equals Euclidean remainder. -/
theorem int_tmod_eq_emod_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Int.tmod a b = a % b :=
  Int.tmod_eq_emod_of_nonneg ha

/-- Push `if P then 0 else ∑ j ∈ S, f j` inside the sum when `P` does not depend on `j`. -/
theorem ite_zero_sum_eq_sum_ite {ι : Type*} {P : Prop} [Decidable P] (S : Finset ι) (f : ι → ℝ) :
    (if P then (0 : ℝ) else ∑ j ∈ S, f j) = ∑ j ∈ S, if P then (0 : ℝ) else f j := by
  split_ifs <;> simp

/-- Push `if P then ∑ j ∈ S, f j else 0` inside the sum when `P` does not depend on `j`. -/
theorem ite_sum_zero_eq_sum_ite {ι : Type*} {P : Prop} [Decidable P] (S : Finset ι) (f : ι → ℝ) :
    (if P then ∑ j ∈ S, f j else (0 : ℝ)) = ∑ j ∈ S, if P then f j else (0 : ℝ) := by
  split_ifs <;> simp

/-- Exact division-step bound when the upper bound is a multiple of the step size:
for `0 < k` with `n % k = 0`, `(j / k) * k < n ↔ j < n`.
(Law: `Int.emod_add_mul_ediv`, `Int.emod_nonneg`, `Int.emod_lt_of_pos`.) -/
theorem int_ediv_mul_lt_iff_of_dvd {j k n : ℤ} (hk : 0 < k) (hd : n % k = 0) :
    (j / k) * k < n ↔ j < n := by
  have h1 := Int.emod_add_mul_ediv j k
  have h2 := Int.emod_nonneg j (ne_of_gt hk)
  have h3 := Int.emod_lt_of_pos j hk
  have h4 := Int.emod_add_mul_ediv n k
  constructor
  · intro h
    have hq : j / k < n / k := by nlinarith
    have hq1 : j / k + 1 ≤ n / k := by omega
    nlinarith
  · intro h; nlinarith

/-- Euclidean division reconstruction: `j % k + (j / k) * k = j`.
(Law: `Int.emod_add_mul_ediv` + `mul_comm`.) -/
theorem int_emod_add_ediv_mul (j k : ℤ) : j % k + (j / k) * k = j := by
  have := Int.emod_add_mul_ediv j k
  linarith

/-- Row-major nested sum flattening (`Rules.flat` / R16):
`Σ_{i ∈ [0, n)} Σ_{j ∈ [0, m)} f i j = Σ_{k ∈ [0, n * m)} f (k / m) (k % m)` for `0 < m`, `0 ≤ n`. -/
theorem finset_sum_Ico_chunk_flatten {m n : ℤ} (hm : 0 < m) (_hn : 0 ≤ n) (f : ℤ → ℤ → ℝ) :
    (∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico 0 m, f i j) =
      ∑ k ∈ Finset.Ico 0 (n * m), f (k / m) (k % m) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p : ℤ × ℤ => p.1 * m + p.2) (fun k => (k / m, k % m)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp ⊢
    constructor <;> nlinarith
  · intro k hk
    simp only [Finset.mem_product, Finset.mem_Ico] at hk ⊢
    have hmod0 : 0 ≤ k % m := Int.emod_nonneg _ (ne_of_gt hm)
    have hmodlt : k % m < m := Int.emod_lt_of_pos _ hm
    have hdiv0 : 0 ≤ k / m := Int.ediv_nonneg hk.1 hm.le
    have hdivEq := Int.emod_add_mul_ediv k m
    have hdivlt : k / m < n := by nlinarith
    exact ⟨⟨hdiv0, hdivlt⟩, ⟨hmod0, hmodlt⟩⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp
    ext
    · exact int_euclid_div hp.2.1 hp.2.2
    · exact int_euclid_mod hp.2.1 hp.2.2
  · intro k _
    have hdivEq := Int.emod_add_mul_ediv k m
    linarith
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp
    rw [int_euclid_div hp.2.1 hp.2.2, int_euclid_mod hp.2.1 hp.2.2]

/-- Disjoint bit-field XOR on `ℕ`: for `c < 2^k` and `s, t < 2^m`,
`(2^(k+m) * a + 2^k * s + c) ^^^ (2^k * t) = 2^(k+m) * a + 2^k * (s ^^^ t) + c`.
Covers Hopper/Blackwell shared-memory TMA swizzle and unswizzle identities symbolically. -/
theorem nat_xor_disjoint_field {k m a s t c : Nat}
    (hc : c < 2 ^ k) (hs : s < 2 ^ m) (ht : t < 2 ^ m) :
    (2 ^ (k + m) * a + 2 ^ k * s + c) ^^^ (2 ^ k * t) =
      2 ^ (k + m) * a + 2 ^ k * (s ^^^ t) + c := by
  have hst : s ^^^ t < 2 ^ m := Nat.xor_lt_two_pow hs ht
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  have hL : (2 ^ (k + m) * a + 2 ^ k * s + c).testBit i =
      if i < k then c.testBit i
      else if i < k + m then s.testBit (i - k)
      else a.testBit (i - (k + m)) := by
    have h1 : 2 ^ (k + m) * a + 2 ^ k * s + c = 2 ^ k * (2 ^ m * a + s) + c := by
      rw [Nat.pow_add]; ring
    rw [h1, Nat.testBit_two_pow_mul_add _ hc]
    split_ifs with hi1 hi2
    · rfl
    · rw [Nat.testBit_two_pow_mul_add _ hs]
      have : i - k < m := by omega
      simp [this]
    · rw [Nat.testBit_two_pow_mul_add _ hs]
      have : ¬ (i - k < m) := by omega
      simp [this, Nat.sub_sub]
  have hR : (2 ^ (k + m) * a + 2 ^ k * (s ^^^ t) + c).testBit i =
      if i < k then c.testBit i
      else if i < k + m then (s ^^^ t).testBit (i - k)
      else a.testBit (i - (k + m)) := by
    have h1 : 2 ^ (k + m) * a + 2 ^ k * (s ^^^ t) + c = 2 ^ k * (2 ^ m * a + (s ^^^ t)) + c := by
      rw [Nat.pow_add]; ring
    rw [h1, Nat.testBit_two_pow_mul_add _ hc]
    split_ifs with hi1 hi2
    · rfl
    · rw [Nat.testBit_two_pow_mul_add _ hst]
      have : i - k < m := by omega
      simp [this]
    · rw [Nat.testBit_two_pow_mul_add _ hst]
      have : ¬ (i - k < m) := by omega
      simp [this, Nat.sub_sub]
  have hT : (2 ^ k * t).testBit i =
      if i < k then false else if i < k + m then t.testBit (i - k) else false := by
    have h0 : (2 ^ k * t).testBit i = (2 ^ k * t + 0).testBit i := by simp
    rw [h0, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos k)]
    split_ifs with hi1 hi2
    · simp
    · rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hL, hR, hT]
  split_ifs <;> simp [Nat.testBit_xor]

/-- Quotient-remainder decomposition on a bounded integer interval `[lo, lo + g * n)`:
proves `P x` for `lo ≤ x < lo + g * n` from `∀ q : Fin n, ∀ r, 0 ≤ r → r < g → P (lo + g * q + r)`. -/
theorem int_of_div_mod_cases {lo g : ℤ} (hg : 0 < g) {n : Nat} {P : ℤ → Prop}
    {x : ℤ} (hlo : lo ≤ x) (hhi : x < lo + g * (n : ℤ))
    (h : ∀ q : Fin n, ∀ r : ℤ, 0 ≤ r → r < g → P (lo + g * (q : ℤ) + r)) : P x := by
  have hd0 : 0 ≤ x - lo := by omega
  have hq0 : 0 ≤ (x - lo) / g := Int.ediv_nonneg hd0 hg.le
  have hr0 : 0 ≤ (x - lo) % g := Int.emod_nonneg _ (ne_of_gt hg)
  have hrlt : (x - lo) % g < g := Int.emod_lt_of_pos _ hg
  have hdiv := Int.emod_add_mul_ediv (x - lo) g
  have hqlt : ((x - lo) / g).toNat < n := by
    have : (x - lo) / g < n := by nlinarith
    omega
  have hkey := h ⟨((x - lo) / g).toNat, hqlt⟩ ((x - lo) % g) hr0 hrlt
  have hxeq : lo + g * (((x - lo) / g).toNat : ℤ) + (x - lo) % g = x := by
    have htn : (((x - lo) / g).toNat : ℤ) = (x - lo) / g := Int.toNat_of_nonneg hq0
    rw [htn]; linarith
  rwa [hxeq] at hkey

/-- For `0 < g` and `0 ≤ r < g`, `(g * q + r) / (g * k) = q / k`. -/
theorem int_mul_add_ediv_mul {g k q r : ℤ} (hg : 0 < g) (hr0 : 0 ≤ r) (hr : r < g) :
    (g * q + r) / (g * k) = q / k := by
  rw [← Int.ediv_ediv_of_nonneg hg.le, Int.mul_add_ediv_left q r (ne_of_gt hg),
    Int.ediv_eq_zero_of_lt hr0 hr, add_zero]

/-- For `0 < g` and `0 ≤ r < g`, `(g * q + r) / g = q`. -/
theorem int_mul_add_ediv_self {g q r : ℤ} (hg : 0 < g) (hr0 : 0 ≤ r) (hr : r < g) :
    (g * q + r) / g = q := by
  rw [Int.mul_add_ediv_left q r (ne_of_gt hg), Int.ediv_eq_zero_of_lt hr0 hr, add_zero]

/-- For `0 < g` and `0 ≤ r < g`, `(g * q + r) % g = r`. -/
theorem int_mul_add_emod_self {g q r : ℤ} (hr0 : 0 ≤ r) (hr : r < g) :
    (g * q + r) % g = r := by
  rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hr]

/-- Ground `ite` reduction independent of the `Decidable` instance (works with `Classical.propDecidable`). -/
theorem int_ground_ite_true {p : Prop} {inst : Decidable p} {a b : ℤ} (h : p = True) :
    @ite ℤ p inst a b = a := by
  subst h; simp

/-- Ground `ite` reduction independent of the `Decidable` instance (works with `Classical.propDecidable`). -/
theorem int_ground_ite_false {p : Prop} {inst : Decidable p} {a b : ℤ} (h : p = False) :
    @ite ℤ p inst a b = b := by
  subst h; simp

/-- Recover an exact unsigned 32-bit value from its signed two's-complement `if` equality:
if `0 ≤ x < 2^32`, `0 ≤ y`, and `(if 2^31 ≤ x then x - 2^32 else x) = y`, then `x = y`. -/
theorem int_eq_of_signed32_ite_eq {x y : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) (hy0 : 0 ≤ y)
    (h : (if (2147483648 : ℤ) ≤ x then x - 4294967296 else x) = y) : x = y := by
  split_ifs at h <;> omega

/-- Recover an exact unsigned 32-bit value from `((x + if 2^31 ≤ x then 0 else 2^32) - 2^32) = y`. -/
theorem int_eq_of_signed32_add_ite_eq {x y : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) (hy0 : 0 ≤ y)
    (h : ((x + (if (2147483648 : ℤ) ≤ x then (0 : ℤ) else (4294967296 : ℤ))) - (4294967296 : ℤ)) = y) :
    x = y := by
  split_ifs at h <;> omega

/-- Recover an exact unsigned 32-bit value from `(((if 2^31 ≤ x then 0 else 2^32) + x) - 2^32) = y`. -/
theorem int_eq_of_signed32_ite_add_eq {x y : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) (hy0 : 0 ≤ y)
    (h : (((if (2147483648 : ℤ) ≤ x then (0 : ℤ) else (4294967296 : ℤ)) + x) - (4294967296 : ℤ)) = y) :
    x = y := by
  split_ifs at h <;> omega

/-! ## 5. Extended-Real (`ExtReal ℝ`) Arithmetic Helpers for Online Softmax & LogSumExp -/

/-- Totalized `exp : ExtReal ℝ → ℝ` matching `SymValue.realUnary .exp` on `x ≠ ⊤`:
`extExp ⊥ = 0` and `extExp (ofReal r) = Real.exp r`. -/
noncomputable def extExp (x : ExtReal ℝ) : ℝ :=
  match SymValue.view x with
  | .negInf => 0
  | .fin r => Real.exp r
  | .posInf => 0

/-- Totalized base-2 exponential `ExtReal ℝ → ℝ`: `extExp2 ⊥ = 0`, `extExp2 (ofReal r) = Real.exp (r * log 2)`. -/
noncomputable def extExp2 (x : ExtReal ℝ) : ℝ :=
  match SymValue.view x with
  | .negInf => 0
  | .fin r => Real.exp (r * Real.log 2)
  | .posInf => 0

/-- Totalized extended-real addition matching `SymValue.addE` on all non-NaN inputs (`⊥ + x = ⊥` for `x ≠ ⊤`). -/
noncomputable def extAdd (x y : ExtReal ℝ) : ExtReal ℝ :=
  match SymValue.view x, SymValue.view y with
  | .fin r, .fin s => SymValue.ofReal (r + s)
  | .negInf, .posInf | .posInf, .negInf => ⊥
  | .negInf, _ | _, .negInf => ⊥
  | .posInf, _ | _, .posInf => ⊤

/-- Totalized extended-real subtraction matching `SymValue.realBinary .sub` on all non-NaN inputs. -/
noncomputable def extSub (x y : ExtReal ℝ) : ExtReal ℝ :=
  extAdd x (SymValue.negE y)

@[simp] theorem extExp_bot : extExp (⊥ : ExtReal ℝ) = 0 := rfl
@[simp] theorem extExp_ofReal (r : ℝ) : extExp (SymValue.ofReal r) = Real.exp r := rfl
@[simp] theorem extExp2_bot : extExp2 (⊥ : ExtReal ℝ) = 0 := rfl
@[simp] theorem extExp2_ofReal (r : ℝ) : extExp2 (SymValue.ofReal r) = Real.exp (r * Real.log 2) := rfl

@[simp] theorem extAdd_ofReal (r s : ℝ) :
    extAdd (SymValue.ofReal r) (SymValue.ofReal s) = SymValue.ofReal (r + s) := rfl
@[simp] theorem extAdd_bot_left (x : ExtReal ℝ) : extAdd ⊥ x = ⊥ := by
  unfold extAdd SymValue.view; rcases x with _ | _ | _ <;> rfl
@[simp] theorem extAdd_bot_right (x : ExtReal ℝ) : extAdd x ⊥ = ⊥ := by
  unfold extAdd SymValue.view; rcases x with _ | _ | _ <;> rfl
@[simp] theorem extAdd_ofReal_zero_left (x : ExtReal ℝ) : extAdd (SymValue.ofReal 0) x = x := by
  unfold extAdd SymValue.view SymValue.ofReal
  rcases x with _ | (_ | r)
  · rfl
  · rfl
  · change SymValue.ofReal (0 + r) = SymValue.ofReal r; simp
@[simp] theorem extAdd_ofReal_zero_right (x : ExtReal ℝ) : extAdd x (SymValue.ofReal 0) = x := by
  unfold extAdd SymValue.view SymValue.ofReal
  rcases x with _ | (_ | r)
  · rfl
  · rfl
  · change SymValue.ofReal (r + 0) = SymValue.ofReal r; simp

@[simp] theorem extSub_ofReal (r s : ℝ) :
    extSub (SymValue.ofReal r) (SymValue.ofReal s) = SymValue.ofReal (r - s) := by
  unfold extSub extAdd SymValue.negE SymValue.view SymValue.ofReal
  simp [sub_eq_add_neg]
@[simp] theorem extSub_bot_left (x : ExtReal ℝ) : extSub ⊥ x = ⊥ := extAdd_bot_left _
@[simp] theorem extSub_ofReal_zero_right (x : ExtReal ℝ) : extSub x (SymValue.ofReal 0) = x := by
  unfold extSub SymValue.negE SymValue.view SymValue.ofReal
  rcases x with _ | (_ | r)
  · rfl
  · rfl
  · change SymValue.ofReal (r + -0) = SymValue.ofReal r; simp

theorem extAdd_comm (x y : ExtReal ℝ) : extAdd x y = extAdd y x := by
  unfold extAdd SymValue.view
  rcases x with _ | (_ | r) <;> rcases y with _ | (_ | s) <;> simp [add_comm]

theorem extReal_cases_ne_top {x : ExtReal ℝ} (ht : x ≠ ⊤) :
    x = ⊥ ∨ ∃ r : ℝ, x = SymValue.ofReal r := by
  rcases x with _ | (_ | r)
  · exact Or.inl rfl
  · exact absurd rfl ht
  · exact Or.inr ⟨r, rfl⟩

theorem extExp_nonneg (x : ExtReal ℝ) : 0 ≤ extExp x := by
  unfold extExp SymValue.view
  rcases x with _ | (_ | r)
  · exact le_refl 0
  · exact le_refl 0
  · exact le_of_lt (Real.exp_pos r)

theorem extExp_eq_ite_of_ne_top {x : ExtReal ℝ} (ht : x ≠ ⊤) :
    (if ¬ (x = ⊥) then Real.exp (if x = ⊥ then (0 : ℝ) else SymValue.realOf x) else (0 : ℝ)) =
      extExp x := by
  rcases extReal_cases_ne_top ht with rfl | ⟨r, rfl⟩ <;> simp

theorem extExp_eq_ite_simple_of_ne_top {x : ExtReal ℝ} (ht : x ≠ ⊤) :
    (if x = ⊥ then (0 : ℝ) else Real.exp (SymValue.realOf x)) = extExp x := by
  rcases extReal_cases_ne_top ht with rfl | ⟨r, rfl⟩ <;> simp

theorem extExp_extSub_ofReal {x : ExtReal ℝ} (ht : x ≠ ⊤) (m : ℝ) :
    extExp (extSub x (SymValue.ofReal m)) = extExp x / Real.exp m := by
  rcases extReal_cases_ne_top ht with rfl | ⟨r, rfl⟩
  · simp
  · simp [Real.exp_sub]

theorem finset_sup_eq_bot_iff {α : Type*} (s : Finset α) (f : α → ExtReal ℝ) :
    s.sup f = ⊥ ↔ ∀ j ∈ s, f j = ⊥ :=
  Finset.sup_eq_bot_iff f s

theorem finset_sup_ne_top_of_forall {α : Type*} (s : Finset α) (f : α → ExtReal ℝ)
    (hf : ∀ j ∈ s, f j ≠ ⊤) : s.sup f ≠ ⊤ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sup_cons]
    have ha_ne : f a ≠ ⊤ := hf a (Finset.mem_cons_self a t)
    have ht_ne : t.sup f ≠ ⊤ := ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
    rcases extReal_cases_ne_top ha_ne with h1 | ⟨r1, h1⟩ <;>
    rcases extReal_cases_ne_top ht_ne with h2 | ⟨r2, h2⟩
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp
    · rw [h1, h2]
      have hmax : SymValue.ofReal r1 ⊔ SymValue.ofReal r2 = SymValue.ofReal (max r1 r2) := by
        unfold SymValue.ofReal
        rcases le_total r1 r2 with hle | hle
        · rw [max_eq_right hle, sup_eq_right.mpr (by exact_mod_cast hle)]
        · rw [max_eq_left hle, sup_eq_left.mpr (by exact_mod_cast hle)]
      rw [hmax]
      exact SymValue.ofReal_ne_top _

/-- An extended real: `⊥`, `⊤` or a real. -/
theorem extReal_cases (x : ExtReal ℝ) : x = ⊥ ∨ x = ⊤ ∨ ∃ r : ℝ, x = SymValue.ofReal r := by
  rcases x with _ | (_ | r)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨r, rfl⟩)

/-- The exponential of a difference, the quotient of the exponentials, on all of `ExtReal ℝ` (`Real.exp_sub`; an
infinity's or `⊥`'s side `0` on both: `extExp ⊤ = extExp ⊥ = 0` and `x / 0 = 0`): a softmax's `e^{x - M}` as
`e^x / e^M`. -/
theorem extExp_extSub (x y : ExtReal ℝ) : extExp (extSub x y) = extExp x / extExp y := by
  rcases extReal_cases x with rfl | rfl | ⟨r, rfl⟩ <;>
    rcases extReal_cases y with rfl | rfl | ⟨s, rfl⟩ <;>
    simp [extSub, extAdd, SymValue.negE, extExp, Real.exp_add, Real.exp_neg, div_eq_mul_inv]

/-- The softmax normal form's shift cancelled: `if S / e^M = 0 then 0 else (e^M · y) / (S · e^M)` is `y / S`, for
`S = Σ_{j ∈ s} e^{f j}` and `M = sup_{j ∈ s} f j` the row's max, none of its entries `⊤` (`e^M = 0` only where every
entry is `⊥`, `S = 0` there too). -/
theorem ite_sum_extExp_div_extExp_sup {α : Type*} (s : Finset α) (f : α → ExtReal ℝ)
    (hf : ∀ j ∈ s, f j ≠ ⊤) (y : ℝ) :
    (if (∑ j ∈ s, extExp (f j)) / extExp (s.sup f) = 0 then (0 : ℝ)
      else (extExp (s.sup f) * y) / ((∑ j ∈ s, extExp (f j)) * extExp (s.sup f))) =
      y / ∑ j ∈ s, extExp (f j) := by
  split_ifs with h
  · rcases div_eq_zero_iff.mp h with hS | hM
    · rw [hS, div_zero]
    · have hbot : s.sup f = ⊥ := by
        rcases extReal_cases_ne_top (finset_sup_ne_top_of_forall s f hf) with h' | ⟨r, h'⟩
        · exact h'
        · rw [h', extExp_ofReal] at hM
          exact absurd hM (Real.exp_pos r).ne'
      have hS : ∑ j ∈ s, extExp (f j) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [(finset_sup_eq_bot_iff s f).mp hbot j hj, extExp_bot]
      rw [hS, div_zero]
  · have hM : extExp (s.sup f) ≠ 0 := fun hM => h (by rw [hM, div_zero])
    rw [mul_comm (∑ j ∈ s, extExp (f j)) (extExp (s.sup f)), mul_div_mul_left _ _ hM]

theorem extLogSumExp_shift_eq {s : Finset ℤ} (f : ℤ → ExtReal ℝ)
    (hf : ∀ j ∈ s, f j ≠ ⊤) :
    (if s.sup f = ⊥ then
        extAdd (s.sup f) (SymValue.ofReal (Real.log (∑ j ∈ s, extExp (f j))))
      else
        extAdd (SymValue.ofReal (Real.log ((∑ j ∈ s, extExp (f j)) / extExp (s.sup f)))) (s.sup f)) =
    (if ∃ j ∈ s, ¬ (f j = ⊥) then
        SymValue.ofReal (Real.log (∑ j ∈ s, extExp (f j)))
      else (⊥ : ExtReal ℝ)) := by
  by_cases hbot : s.sup f = ⊥
  · have hall : ∀ j ∈ s, f j = ⊥ := (Finset.sup_eq_bot_iff f s).mp hbot
    have hno : ¬ ∃ j ∈ s, ¬ (f j = ⊥) := by push Not; exact hall
    simp [hbot, hno]
  · have hex : ∃ j ∈ s, ¬ (f j = ⊥) := by
      by_contra h
      push Not at h
      exact hbot ((Finset.sup_eq_bot_iff f s).mpr h)
    have hne_top : s.sup f ≠ ⊤ := finset_sup_ne_top_of_forall s f hf
    rcases extReal_cases_ne_top hne_top with h | ⟨m, hm⟩
    · exact absurd h hbot
    · simp only [hbot, ↓reduceIte, hex]
      obtain ⟨j0, hj0, hfj0⟩ := hex
      rcases extReal_cases_ne_top (hf j0 hj0) with h | ⟨r0, hr0⟩
      · exact absurd h hfj0
      · have hsum_pos : 0 < ∑ j ∈ s, extExp (f j) := by
          calc 0 < Real.exp r0 := Real.exp_pos r0
            _ = extExp (f j0) := by rw [hr0]; rfl
            _ ≤ ∑ j ∈ s, extExp (f j) :=
              Finset.single_le_sum (fun j _ => extExp_nonneg (f j)) hj0
        simp only [hm, extExp_ofReal, extAdd_ofReal]
        congr 1
        rw [Real.log_div (ne_of_gt hsum_pos) (ne_of_gt (Real.exp_pos m)), Real.log_exp]
        ring

/-- Extract `x < m` from `x < (((y % m) - 1) + 1) % M` when `0 < m ≤ M` (treating `y` opaquely). -/
theorem int_lt_of_lt_emod_sub_add_emod {x y m M : ℤ} (hm : 0 < m) (hmM : m ≤ M)
    (h : x < (((y % m) - 1) + 1) % M) : x < m := by
  have h1 : 0 ≤ y % m := Int.emod_nonneg y (ne_of_gt hm)
  have h2 : y % m < m := Int.emod_lt_of_pos y hm
  have h3 : (((y % m) - 1) + 1) % M = y % m := by
    rw [sub_add_cancel]
    exact Int.emod_eq_of_lt h1 (lt_of_lt_of_le h2 hmM)
  omega

/-- Extract `x < m` from `x < (y % m) % M` when `0 < m ≤ M` (treating `y` opaquely). -/
theorem int_lt_of_lt_emod_emod {x y m M : ℤ} (hm : 0 < m) (hmM : m ≤ M)
    (h : x < (y % m) % M) : x < m := by
  have h1 : 0 ≤ y % m := Int.emod_nonneg y (ne_of_gt hm)
  have h2 : y % m < m := Int.emod_lt_of_pos y hm
  have h3 : (y % m) % M = y % m := Int.emod_eq_of_lt h1 (lt_of_lt_of_le h2 hmM)
  omega

/-- Extract `x < m` from `x < y % m` when `0 < m` (treating `y` opaquely). -/
theorem int_lt_of_lt_emod {x y m : ℤ} (hm : 0 < m) (h : x < y % m) : x < m := by
  have h2 : y % m < m := Int.emod_lt_of_pos y hm
  omega

/-- Truncated chunk-flattened nested sum (`Σ_{j ∈ [0, A)} Σ_{u ∈ [0, min k (N - j * k))} f j u
= Σ_{t ∈ [0, min (k * A) (max 0 N))} f (t / k) (t % k)`) for `0 ≤ A`, `0 < k`. -/
theorem finset_sum_Ico_chunk_flatten_min {A k N : ℤ} (_hA : 0 ≤ A) (hk : 0 < k) (f : ℤ → ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 A, ∑ u ∈ Finset.Ico 0 (min k (N - j * k)), f j u) =
      ∑ t ∈ Finset.Ico 0 (min (k * A) (max 0 N)), f (t / k) (t % k) := by
  rw [Finset.sum_sigma' (Finset.Ico 0 A) (fun j => Finset.Ico 0 (min k (N - j * k))) f]
  refine Finset.sum_nbij' (fun p : Σ _ : ℤ, ℤ => p.2 + p.1 * k) (fun t => ⟨t / k, t % k⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, lt_min_iff, lt_max_iff] at hp ⊢
    refine ⟨by nlinarith, by nlinarith, Or.inr (by linarith)⟩
  · intro t ht
    simp only [Finset.mem_sigma, Finset.mem_Ico, lt_min_iff, lt_max_iff] at ht ⊢
    have hmod0 : 0 ≤ t % k := Int.emod_nonneg _ (ne_of_gt hk)
    have hmodlt : t % k < k := Int.emod_lt_of_pos _ hk
    have hdiv0 : 0 ≤ t / k := Int.ediv_nonneg ht.1 hk.le
    have hdivEq := Int.emod_add_mul_ediv t k
    have htN : t < N := by
      rcases ht.2.2 with h0 | hN
      · omega
      · exact hN
    have hdivlt : t / k < A := by nlinarith
    exact ⟨⟨hdiv0, hdivlt⟩, ⟨hmod0, hmodlt, by nlinarith⟩⟩
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, lt_min_iff] at hp
    have hcomm : p.2 + p.1 * k = p.1 * k + p.2 := by ring
    have h1 : (p.2 + p.1 * k) / k = p.1 := by
      rw [hcomm]; exact int_euclid_div hp.2.1 hp.2.2.1
    have h2 : (p.2 + p.1 * k) % k = p.2 := by
      rw [hcomm]; exact int_euclid_mod hp.2.1 hp.2.2.1
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro t _
    have hdivEq := Int.emod_add_mul_ediv t k
    linarith
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, lt_min_iff] at hp
    have hcomm : p.2 + p.1 * k = p.1 * k + p.2 := by ring
    rw [hcomm, int_euclid_div hp.2.1 hp.2.2.1, int_euclid_mod hp.2.1 hp.2.2.1]

/-- Guarded upper-bound truncation on a `Finset.Ico 0 B` sum:
`Σ_{j ∈ [0, B)} (if j + C < U then f j else 0) = Σ_{j ∈ [0, min B (U - C))} f j`. -/
theorem finset_sum_Ico_ite_add_lt (B C U : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 B, if j + C < U then f j else (0 : ℝ)) =
      ∑ j ∈ Finset.Ico 0 (min B (U - C)), f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
  omega

/-- Constant-sum factoring: `(∑ _j ∈ s, (1 : ℝ)) * c = ∑ _j ∈ s, c`. -/
theorem finset_sum_one_mul {α : Type*} (s : Finset α) (c : ℝ) :
    (∑ _j ∈ s, (1 : ℝ)) * c = ∑ _j ∈ s, c := by
  rw [Finset.sum_mul]
  simp

/-- Unconditional simplification of `if x = ⊥ then 0 else extExp x`. -/
@[simp] theorem ite_extReal_bot_extExp (x : ExtReal ℝ) :
    (if x = (⊥ : ExtReal ℝ) then (0 : ℝ) else extExp x) = extExp x := by
  split_ifs with h
  · rw [h]; rfl
  · rfl

/-- Unconditional simplification of `if x = ⊥ then 0 else extExp (if x = ⊥ then ofReal r else x)`. -/
@[simp] theorem ite_extReal_bot_extExp_ite (x : ExtReal ℝ) (r : ℝ) :
    (if x = (⊥ : ExtReal ℝ) then (0 : ℝ) else extExp (if x = (⊥ : ExtReal ℝ) then SymValue.ofReal r else x)) =
      extExp x := by
  split_ifs with h
  · rw [h]; rfl
  · rfl

/-- Nonnegative zero-guard elimination: for `0 ≤ q`, `(if q ≤ 0 then 0 else q * y) = q * y`. -/
theorem ite_le_zero_mul_of_nonneg {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    (if q ≤ 0 then (0 : ℝ) else q * y) = q * y := by
  split_ifs with h
  · have hq0 : q = 0 := le_antisymm h hq
    rw [hq0, zero_mul]
  · rfl

/-- Unconditional softmax-weight zero-guard elimination over `extExp`:
`(if extExp x / ∑ j, extExp (g j) ≤ 0 then 0 else (extExp x / ∑ j, extExp (g j)) * y)
= (extExp x * y) / ∑ j, extExp (g j)`. -/
theorem ite_extExp_div_sum_le_zero_mul {α : Type*} (s : Finset α) (x : ExtReal ℝ)
    (g : α → ExtReal ℝ) (y : ℝ) :
    (if extExp x / (∑ j ∈ s, extExp (g j)) ≤ 0 then (0 : ℝ)
      else (extExp x / (∑ j ∈ s, extExp (g j))) * y) =
      (extExp x * y) / (∑ j ∈ s, extExp (g j)) := by
  have hnum : 0 ≤ extExp x := extExp_nonneg x
  have hden : 0 ≤ ∑ j ∈ s, extExp (g j) := Finset.sum_nonneg (fun j _ => extExp_nonneg (g j))
  rw [ite_le_zero_mul_of_nonneg (div_nonneg hnum hden), div_mul_eq_mul_div]

/-- Unconditional softmax-weight zero-guard elimination after factoring the denominator out of a `Finset.sum`:
`(∑ i ∈ s1, if extExp (f i) / ∑ j ∈ s2, extExp (g j) ≤ 0 then 0 else extExp (f i) * y i) / ∑ j ∈ s2, extExp (g j)
= (∑ i ∈ s1, extExp (f i) * y i) / ∑ j ∈ s2, extExp (g j)`. -/
theorem sum_ite_extExp_div_sum_le_zero_div {α β : Type*} (s1 : Finset α) (s2 : Finset β)
    (f : α → ExtReal ℝ) (g : β → ExtReal ℝ) (y : α → ℝ)
    {d : ∀ i, Decidable (extExp (f i) / (∑ j ∈ s2, extExp (g j)) ≤ 0)} :
    (∑ i ∈ s1, @ite ℝ (extExp (f i) / (∑ j ∈ s2, extExp (g j)) ≤ 0) (d i) (0 : ℝ)
      (extExp (f i) * y i)) / (∑ j ∈ s2, extExp (g j)) =
    (∑ i ∈ s1, extExp (f i) * y i) / (∑ j ∈ s2, extExp (g j)) := by
  by_cases hden : (∑ j ∈ s2, extExp (g j)) = 0
  · simp [hden]
  · have hden_pos : 0 < ∑ j ∈ s2, extExp (g j) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => extExp_nonneg (g j)) (Ne.symm hden)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnum : 0 ≤ extExp (f i) := extExp_nonneg (f i)
    by_cases hx : extExp (f i) = 0
    · simp [hx]
    · have hpos : 0 < extExp (f i) / (∑ j ∈ s2, extExp (g j)) :=
        div_pos (lt_of_le_of_ne hnum (Ne.symm hx)) hden_pos
      have hnot : ¬ (extExp (f i) / (∑ j ∈ s2, extExp (g j)) ≤ 0) := not_le.mpr hpos
      simp [hnot]

/-- Pull a constant denominator out of a `Finset.sum` of `(f j / d) * g j`. -/
theorem finset_sum_div_mul_eq_div {α : Type*} (s : Finset α) (f g : α → ℝ) (d : ℝ) :
    (∑ j ∈ s, (f j / d) * g j) = (∑ j ∈ s, f j * g j) / d := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  exact div_mul_eq_mul_div (f j) d (g j)

/-- Pull a constant denominator out of a `Finset.sum` of `f j / d`. -/
theorem finset_sum_div_eq_div {α : Type*} (s : Finset α) (f : α → ℝ) (d : ℝ) :
    (∑ j ∈ s, f j / d) = (∑ j ∈ s, f j) / d :=
  (Finset.sum_div s f d).symm

/-- Truncating a `Finset.Ico` sum whose suffix `[m, h)` vanishes identically (`l ≤ m ≤ h`). -/
theorem finset_sum_Ico_eq_prefix_of_suffix_zero {l m h : ℤ} {f : ℤ → ℝ}
    (hlm : l ≤ m) (hmh : m ≤ h)
    (hzero : ∀ j ∈ Finset.Ico m h, f j = 0) :
    (∑ j ∈ Finset.Ico l m, f j) = ∑ j ∈ Finset.Ico l h, f j := by
  rw [← finset_sum_Ico_consecutive_int hlm hmh f, Finset.sum_eq_zero hzero, add_zero]

/-- Truncating a `Finset.Ico` sum whose prefix agrees with `g` and whose suffix `[m, h)` vanishes. -/
theorem finset_sum_Ico_eq_prefix_of_suffix_zero_congr {l m h : ℤ} {f g : ℤ → ℝ}
    (hlm : l ≤ m) (hmh : m ≤ h)
    (hfg : ∀ j ∈ Finset.Ico l m, f j = g j)
    (hzero : ∀ j ∈ Finset.Ico m h, g j = 0) :
    (∑ j ∈ Finset.Ico l m, f j) = ∑ j ∈ Finset.Ico l h, g j := by
  rw [Finset.sum_congr rfl hfg]
  exact finset_sum_Ico_eq_prefix_of_suffix_zero hlm hmh hzero

/-- `extExp ⊥ * y = 0`. -/
@[simp] theorem extExp_bot_mul (y : ℝ) : extExp (⊥ : ExtReal ℝ) * y = 0 := by
  simp

/-- `((if p then ofReal x else ⊥) = ⊥)` reduces to `¬ p`. -/
@[simp] theorem ite_ite_ofReal_eq_bot (p : Prop) [Decidable p] (x : ℝ) {α : Type*} (a b : α) :
    (if (if p then SymValue.ofReal x else (⊥ : ExtReal ℝ)) = (⊥ : ExtReal ℝ) then a else b) =
      if p then b else a := by
  by_cases hp : p <;> simp [hp, SymValue.ofReal]

/-- Guarded `extExp` on `if p then ofReal x else ⊥`:
`extExp (if p then ofReal x else ⊥) = if p then Real.exp x else 0`. -/
@[simp] theorem extExp_ite_ofReal_bot (p : Prop) [Decidable p] (x : ℝ) :
    extExp (if p then SymValue.ofReal x else (⊥ : ExtReal ℝ)) = if p then Real.exp x else 0 := by
  by_cases hp : p <;> simp [hp]

/-- Push `extExp` inside `if-then-else`. -/
@[simp] theorem extExp_ite (p : Prop) [Decidable p] (a b : ExtReal ℝ) :
    extExp (if p then a else b) = if p then extExp a else extExp b := by
  by_cases hp : p <;> simp [hp]

/-- If `k ≤ (if 2^31 ≤ x then x - 2^32 else x)` for `0 ≤ k` and `x < 2^32`, then `x < 2^31`. -/
theorem lt_half32_of_le_ite_sub {k x : ℤ} (hk : 0 ≤ k) (hhi : x < 4294967296)
    (h : k ≤ if 2147483648 ≤ x then x - 4294967296 else x) : x < 2147483648 := by
  split_ifs at h <;> omega

/-- If `x < 2^32` and `¬ (toSigned .w32 x < 0)`, then `x < 2^31`. -/
theorem lt_half32_of_not_toSigned_w32_lt_zero {x : ℤ} (hhi : x < 4294967296)
    (h : ¬ (toSigned .w32 x < 0)) : x < 2147483648 := by
  unfold toSigned Width.bits at h
  norm_num at h
  split_ifs at h <;> omega

/-- If `k ≤ ((if 2^31 ≤ x then 0 else 2^32) + x) - 2^32` for `0 ≤ k` and `x < 2^32`, then `x < 2^31`. -/
theorem lt_half32_of_le_ite_add_sub {k x : ℤ} (hk : 0 ≤ k) (hhi : x < 4294967296)
    (h : k ≤ ((if 2147483648 ≤ x then (0 : ℤ) else 4294967296) + x) - 4294967296) : x < 2147483648 := by
  split_ifs at h <;> omega

/-- If `(if 2^31 ≤ x then x - 2^32 else x) < k` with `k ≤ 2^31 - 2` and `2^31 - 2 < x`, then `2^31 ≤ x`. -/
theorem ge_half32_of_ite_sub_lt {x k : ℤ} (hx : 2147483646 < x) (hk : k ≤ 2147483646)
    (h : (if 2147483648 ≤ x then x - 4294967296 else x) < k) : 2147483648 ≤ x := by
  split_ifs at h <;> omega

/-- If `((if P then q else -1) % m) < b` with `0 < m` and `b < m`, then `P` must hold
(since `(-1) % m = m - 1 ≥ b`). -/
theorem prop_of_ite_neg_one_emod_lt {P : Prop} [Decidable P] {q m b : ℤ}
    (hm : 0 < m) (hb : b < m) (h : ((if P then q else (-1 : ℤ)) % m) < b) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ite_false] at h
    have hm1 : (-1 : ℤ) % m = m - 1 := by
      have h1 : (-1 : ℤ) = (m - 1) + m * (-1) := by ring
      rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Congruence for bounded existential quantification over `Finset.Ico`. -/
theorem prop_bex_Ico_congr {a b : ℤ} {p q : ℤ → Prop}
    (h : ∀ j ∈ Finset.Ico a b, p j = q j) :
    (∃ j ∈ Finset.Ico a b, p j) = (∃ j ∈ Finset.Ico a b, q j) := by
  apply propext
  exact exists_congr fun j => and_congr_right fun hj => by rw [h j hj]

/-- Congruence for bounded existential quantification over `Finset.Ico` with equal ranges. -/
theorem prop_bex_Ico_congr_range {a₁ b₁ a₂ b₂ : ℤ} {p q : ℤ → Prop}
    (hs : Finset.Ico a₁ b₁ = Finset.Ico a₂ b₂)
    (h : ∀ j ∈ Finset.Ico a₁ b₁, p j = q j) :
    (∃ j ∈ Finset.Ico a₁ b₁, p j) = (∃ j ∈ Finset.Ico a₂ b₂, q j) := by
  rw [← hs]
  exact prop_bex_Ico_congr h

/-- `(if x = ⊥ then ⊥ else x) = x`. -/
@[simp] theorem ite_eq_bot_self (x : ExtReal ℝ) :
    (if x = (⊥ : ExtReal ℝ) then (⊥ : ExtReal ℝ) else x) = x := by
  by_cases h : x = ⊥ <;> simp [h]

/-- `((if p then ⊥ else ofReal x) = ⊥) = p`. -/
@[simp] theorem ite_bot_ofReal_eq_bot_eq (p : Prop) [Decidable p] (x : ℝ) :
    ((if p then (⊥ : ExtReal ℝ) else SymValue.ofReal x) = (⊥ : ExtReal ℝ)) = p := by
  apply propext
  by_cases hp : p <;> simp [hp]

/-- Lift an `ite` out of `extAdd (ofReal (if c then a else b)) m` with canonical left `m`. -/
theorem extAdd_ofReal_ite_left (c : Prop) [Decidable c] (a b : ℝ) (m : ExtReal ℝ) :
    extAdd (SymValue.ofReal (if c then a else b)) m =
      if c then extAdd m (SymValue.ofReal a) else extAdd m (SymValue.ofReal b) := by
  by_cases hc : c <;> simp [hc, extAdd_comm]

/-- Lift an `ite` out of `extAdd m (ofReal (if c then a else b))` with `m` on the left. -/
theorem extAdd_ofReal_ite_right (c : Prop) [Decidable c] (a b : ℝ) (m : ExtReal ℝ) :
    extAdd m (SymValue.ofReal (if c then a else b)) =
      if c then extAdd m (SymValue.ofReal a) else extAdd m (SymValue.ofReal b) := by
  by_cases hc : c <;> simp [hc]

/-- Lift an `ite` out of `extAdd m (ofReal (if c then a else b))` matching `extLogSumExp_shift_eq`'s operand order. -/
theorem extAdd_ofReal_ite_right_comm (c : Prop) [Decidable c] (a b : ℝ) (m : ExtReal ℝ) :
    extAdd m (SymValue.ofReal (if c then a else b)) =
      if c then extAdd m (SymValue.ofReal a) else extAdd (SymValue.ofReal b) m := by
  by_cases hc : c <;> simp [hc, extAdd_comm]

/-- Shifted masked log-sum-exp identity over `[l, h)` guarded by `j < b`:
factors `M = (Ico l h).sup (fun j => if j < b then f j else ⊥)` out of
`extAdd (ofReal (log (∑ j ∈ Ico l h, extExp (extSub (if j < b then f j else ⊥) (if M = ⊥ then 0 else M))))) M`
and trims the sum domain to `[l, min h b)`. -/
theorem extAdd_ofReal_log_sum_extExp_extSub_sup_ite_lt {l h b : ℤ} {f : ℤ → ExtReal ℝ}
    (htop : ∀ j ∈ Finset.Ico l h, f j ≠ (⊤ : ExtReal ℝ)) :
    extAdd
      (SymValue.ofReal (Real.log (∑ j ∈ Finset.Ico l h,
        extExp (extSub (if j < b then f j else (⊥ : ExtReal ℝ))
          (if ((Finset.Ico l h).sup fun j => if j < b then f j else (⊥ : ExtReal ℝ)) = (⊥ : ExtReal ℝ)
           then SymValue.ofReal (0 : ℝ)
           else ((Finset.Ico l h).sup fun j => if j < b then f j else (⊥ : ExtReal ℝ)))))))
      ((Finset.Ico l h).sup fun j => if j < b then f j else (⊥ : ExtReal ℝ)) =
    extAdd ((Finset.Ico l h).sup fun j => if j < b then f j else (⊥ : ExtReal ℝ))
      (SymValue.ofReal
        (if ((Finset.Ico l h).sup fun j => if j < b then f j else (⊥ : ExtReal ℝ)) = (⊥ : ExtReal ℝ) then
           Real.log (∑ j ∈ Finset.Ico l (min h b), extExp (f j))
         else
           Real.log ((∑ j ∈ Finset.Ico l (min h b), extExp (f j)) /
             extExp ((Finset.Ico l h).sup fun j => if j < b then f j else (⊥ : ExtReal ℝ))))) := by
  set M : ExtReal ℝ := (Finset.Ico l h).sup fun j => if j < b then f j else (⊥ : ExtReal ℝ)
  rw [extAdd_comm]
  have hsum_cut : ∀ g : ℤ → ℝ,
      (∑ j ∈ Finset.Ico l h, if j < b then g j else 0) =
      ∑ j ∈ Finset.Ico l (min h b), g j := by
    intro g
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]; tauto
  by_cases hbot : M = ⊥
  · simp only [hbot, extAdd_bot_left]
  · have hM_ne_top : M ≠ ⊤ := finset_sup_ne_top_of_forall _ _ fun j hj => by
      split_ifs
      · exact htop j hj
      · exact bot_ne_top
    rcases extReal_cases_ne_top hM_ne_top with h | ⟨m, hm⟩
    · exact absurd h hbot
    · simp only [hm, SymValue.ofReal_ne_bot, ↓reduceIte, extExp_ofReal]
      apply congrArg (extAdd (SymValue.ofReal m))
      apply congrArg SymValue.ofReal
      apply congrArg Real.log
      rw [Finset.sum_div, ← hsum_cut (fun j => extExp (f j) / Real.exp m)]
      refine Finset.sum_congr rfl fun j hj => ?_
      split_ifs
      · exact extExp_extSub_ofReal (htop j hj) m
      · simp

/-- A finite `Finset.sup` of non-`⊤` `ExtReal ℝ` values is never `⊤`. -/
theorem finset_sup_ne_top {α : Type*} (s : Finset α) (f : α → ExtReal ℝ)
    (htop : ∀ j ∈ s, f j ≠ (⊤ : ExtReal ℝ)) : s.sup f ≠ (⊤ : ExtReal ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hxs ih =>
    rw [Finset.sup_insert]
    have hx : f x ≠ (⊤ : ExtReal ℝ) := htop x (Finset.mem_insert_self x s')
    have hs : s'.sup f ≠ (⊤ : ExtReal ℝ) := ih fun j hj => htop j (Finset.mem_insert_of_mem hj)
    rcases le_total (f x) (s'.sup f) with hle | hle
    · rw [sup_eq_right.mpr hle]; exact hs
    · rw [sup_eq_left.mpr hle]; exact hx

/-- Log-sum-exp normalization over an `ExtReal` supremum `M = (Finset.Ico a b).sup f` with finite
entries (`∀ j ∈ Finset.Ico a b, f j ≠ ⊤`):
`if M = ⊥ then extAdd M (ofReal (log S)) else extAdd M (ofReal (log (S / extExp M)))` equals
`if (∃ j ∈ Ico a b, ¬ (f j = ⊥)) then ofReal (log S) else ⊥` for `S = ∑ j ∈ Ico a b, extExp (f j)`. -/
theorem extAdd_sup_log_div_extExp {a b : ℤ} {f : ℤ → ExtReal ℝ}
    (htop : ∀ j ∈ Finset.Ico a b, f j ≠ (⊤ : ExtReal ℝ)) :
    (if ((Finset.Ico a b).sup f) = (⊥ : ExtReal ℝ) then
        extAdd ((Finset.Ico a b).sup f) (SymValue.ofReal (Real.log (∑ j ∈ Finset.Ico a b, extExp (f j))))
      else
        extAdd ((Finset.Ico a b).sup f) (SymValue.ofReal (Real.log ((∑ j ∈ Finset.Ico a b, extExp (f j)) / extExp ((Finset.Ico a b).sup f))))) =
    (if (∃ j ∈ Finset.Ico a b, ¬ (f j = (⊥ : ExtReal ℝ))) then
        SymValue.ofReal (Real.log (∑ j ∈ Finset.Ico a b, extExp (f j)))
      else (⊥ : ExtReal ℝ)) := by
  set s := Finset.Ico a b
  set M := s.sup f
  set S := ∑ j ∈ s, extExp (f j)
  have hSupBotIff : M = (⊥ : ExtReal ℝ) ↔ ∀ j ∈ s, f j = (⊥ : ExtReal ℝ) := by
    rw [← le_bot_iff, Finset.sup_le_iff]
    exact forall₂_congr fun _ _ => le_bot_iff
  by_cases hM : M = (⊥ : ExtReal ℝ)
  · have hAllBot : ∀ j ∈ s, f j = ⊥ := hSupBotIff.mp hM
    have hNoEx : ¬ ∃ j ∈ s, ¬ (f j = ⊥) := by
      rintro ⟨j, hj, hne⟩; exact hne (hAllBot j hj)
    simp [hM, hNoEx]
  · have hEx : ∃ j ∈ s, ¬ (f j = ⊥) := by
      by_contra h
      exact hM (hSupBotIff.mpr fun j hj => by_contra fun hne => h ⟨j, hj, hne⟩)
    have hM_ne_top : M ≠ (⊤ : ExtReal ℝ) := finset_sup_ne_top s f htop
    rcases extReal_cases_ne_top hM_ne_top with hbot | ⟨r, hr⟩
    · exact absurd hbot hM
    · rcases hEx with ⟨j0, hj0, hne0⟩
      rcases extReal_cases_ne_top (htop j0 hj0) with hbot0 | ⟨r0, hr0⟩
      · exact absurd hbot0 hne0
      · have hS_pos : 0 < S := by
          have hle : extExp (f j0) ≤ S :=
            Finset.single_le_sum (fun j _ => extExp_nonneg (f j)) hj0
          rw [hr0, extExp_ofReal] at hle
          exact lt_of_lt_of_le (Real.exp_pos r0) hle
        rw [if_neg hM, if_pos ⟨j0, hj0, hne0⟩, hr, extExp_ofReal, extAdd_ofReal]
        apply congrArg SymValue.ofReal
        rw [Real.log_div (ne_of_gt hS_pos) (ne_of_gt (Real.exp_pos r)), Real.log_exp]
        ring

/-- If `0 ≤ E < toSigned .w32 (x % 2^32)` with `0 ≤ x < 2^32`, then `toSigned .w32 (x % 2^32) = x`
and `x < 2^31` (treating `E` completely opaquely, even when `E` is a branching `ite`). -/
theorem toSigned_w32_eq_of_lt_bound {E x : ℤ} (hE0 : 0 ≤ E)
    (hEx : E < PtxSem.Semantics.toSigned .w32 (x % 4294967296))
    (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    PtxSem.Semantics.toSigned .w32 (x % 4294967296) = x ∧ x < 2147483648 := by
  have hlt : x < 2147483648 := by
    rw [Int.emod_eq_of_lt hx0 hx1] at hEx
    unfold PtxSem.Semantics.toSigned at hEx
    simp [PtxSem.Semantics.Width.bits] at hEx
    split_ifs at hEx <;> omega
  refine ⟨?_, hlt⟩
  rw [Int.emod_eq_of_lt hx0 hx1]
  exact toSigned_w32_of_bounds hx0 hlt

/-- Same as `toSigned_w32_eq_of_lt_bound`, for the already-reduced form `toSigned .w32 x`. -/
theorem toSigned_w32_bare_eq_of_lt_bound {E x : ℤ} (hE0 : 0 ≤ E)
    (hEx : E < PtxSem.Semantics.toSigned .w32 x)
    (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    PtxSem.Semantics.toSigned .w32 x = x ∧ x < 2147483648 := by
  have hlt : x < 2147483648 := by
    unfold PtxSem.Semantics.toSigned at hEx
    simp [PtxSem.Semantics.Width.bits] at hEx
    split_ifs at hEx <;> omega
  exact ⟨toSigned_w32_of_bounds hx0 hlt, hlt⟩

/-- If `toSigned .w32 (x % 2^32) = c` with `0 ≤ c < 2^31` and `0 ≤ x < 2^32`, then `x = c` and `x < 2^31`. -/
theorem toSigned_w32_eq_of_eq_lit {x c : ℤ} (hc0 : 0 ≤ c) (hc1 : c < 2147483648)
    (hx0 : 0 ≤ x) (hx1 : x < 4294967296)
    (heq : PtxSem.Semantics.toSigned .w32 (x % 4294967296) = c) :
    x = c ∧ x < 2147483648 := by
  rw [Int.emod_eq_of_lt hx0 hx1] at heq
  unfold PtxSem.Semantics.toSigned at heq
  simp [PtxSem.Semantics.Width.bits] at heq
  split_ifs at heq <;> omega

/-- Bare form of `toSigned_w32_eq_of_eq_lit`. -/
theorem toSigned_w32_bare_eq_of_eq_lit {x c : ℤ} (hc0 : 0 ≤ c) (hc1 : c < 2147483648)
    (hx0 : 0 ≤ x) (hx1 : x < 4294967296)
    (heq : PtxSem.Semantics.toSigned .w32 x = c) :
    x = c ∧ x < 2147483648 := by
  unfold PtxSem.Semantics.toSigned at heq
  simp [PtxSem.Semantics.Width.bits] at heq
  split_ifs at heq <;> omega

/-- Contextual congruence under a bounded existential `∃ x ∈ Finset.Ico a b, p x`. -/
theorem bex_Ico_congr_body {a b : ℤ} {p q : ℤ → Prop}
    (h : ∀ x ∈ Finset.Ico a b, p x ↔ q x) :
    (∃ x ∈ Finset.Ico a b, p x) = (∃ x ∈ Finset.Ico a b, q x) :=
  propext (exists_congr fun x => and_congr_right fun hx => h x hx)

/-- Redundant outer/inner `x = ⊥` guard around `extExp`. -/
@[simp] theorem ite_bot_extExp_ite_bot (x : ExtReal ℝ) :
    (if x = (⊥ : ExtReal ℝ) then (0 : ℝ)
      else extExp (if x = (⊥ : ExtReal ℝ) then SymValue.ofReal (0 : ℝ) else x)) = extExp x := by
  by_cases h : x = ⊥ <;> simp [h]

/-- Negated redundant outer/inner `x = ⊥` guard around `extExp`. -/
@[simp] theorem ite_not_bot_extExp_ite_bot (x : ExtReal ℝ) :
    (if ¬ (x = (⊥ : ExtReal ℝ)) then
        extExp (if x = (⊥ : ExtReal ℝ) then SymValue.ofReal (0 : ℝ) else x)
      else (0 : ℝ)) = extExp x := by
  by_cases h : x = ⊥ <;> simp [h]

/-- `((if p then ofReal x else y) = ⊥) = (¬ p ∧ y = ⊥)`. -/
@[simp] theorem ite_ofReal_eq_bot_eq (p : Prop) [Decidable p] (x : ℝ) (y : ExtReal ℝ) :
    ((if p then SymValue.ofReal x else y) = (⊥ : ExtReal ℝ)) = (¬ p ∧ y = (⊥ : ExtReal ℝ)) := by
  apply propext
  by_cases hp : p
  · simp [hp]
  · simp [hp]

/-- `((if p then ofReal x else ⊥) = ⊥) = (p → False)`. -/
@[simp] theorem ite_ofReal_bot_eq_bot_eq (p : Prop) [Decidable p] (x : ℝ) :
    ((if p then SymValue.ofReal x else (⊥ : ExtReal ℝ)) = (⊥ : ExtReal ℝ)) = (p → False) := by
  apply propext
  by_cases hp : p
  · simp [hp]
  · simp [hp]

/-- `¬ (p → False) = p`. -/
@[simp] theorem not_imp_false_eq (p : Prop) : (¬ (p → False)) = p :=
  propext not_not

/-- Collapse redundant negated outer guard around an identical inner `ite`. -/
@[simp] theorem ite_not_ite_same {α : Sort _} (p : Prop) [Decidable p] (a b : α) :
    (if ¬ p then a else if p then b else a) = if p then b else a := by
  by_cases hp : p <;> simp [hp]

/-- Collapse redundant `(p → False)` outer guard around an identical inner `ite`. -/
@[simp] theorem ite_imp_false_ite_same {α : Sort _} (p : Prop) [Decidable p] (a b : α) :
    (if (p → False) then a else if p then b else a) = if p then b else a := by
  by_cases hp : p <;> simp [hp]

theorem int_eq_of_toSigned_w32_emod_eq {x e : ℤ} (hx0 : 0 ≤ x) (hx : x < 4294967296)
    (he0 : 0 ≤ e) (h : PtxSem.Semantics.toSigned .w32 (x % 4294967296) = e) : x = e := by
  rw [Int.emod_eq_of_lt hx0 hx, PtxSem.Semantics.toSigned] at h
  simp only [PtxSem.Semantics.Width.bits] at h
  split_ifs at h <;> omega

theorem int_eq_of_toSigned_w32_emod_eq_toSigned {x y : ℤ}
    (hx0 : 0 ≤ x) (hx : x < 4294967296) (hy0 : 0 ≤ y) (hy : y < 4294967296)
    (h : PtxSem.Semantics.toSigned .w32 (x % 4294967296) =
         PtxSem.Semantics.toSigned .w32 (y % 4294967296)) : x = y := by
  rw [Int.emod_eq_of_lt hx0 hx, Int.emod_eq_of_lt hy0 hy] at h
  simp only [PtxSem.Semantics.toSigned, PtxSem.Semantics.Width.bits] at h
  split_ifs at h <;> omega

theorem toSigned_w32_eq_self_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (hs : 0 ≤ PtxSem.Semantics.toSigned .w32 x) :
    PtxSem.Semantics.toSigned .w32 x = x := by
  rw [toSigned_w32] at hs ⊢; split_ifs at hs ⊢ <;> omega

theorem toSigned_w32_emod_w64_eq_self_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (hs : 0 ≤ PtxSem.Semantics.toSigned .w32 x) :
    (PtxSem.Semantics.toSigned .w32 x) % 18446744073709551616 = x := by
  rw [toSigned_w32] at hs ⊢; split_ifs at hs ⊢ <;> omega

theorem toSigned_w32_emod_eq_self_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (hs : 0 ≤ PtxSem.Semantics.toSigned .w32 (x % 4294967296)) :
    PtxSem.Semantics.toSigned .w32 (x % 4294967296) = x := by
  rw [Int.emod_eq_of_lt h0 hlt, toSigned_w32] at hs ⊢; split_ifs at hs ⊢ <;> omega

theorem self_eq_toSigned_w32_emod_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (hs : 0 ≤ PtxSem.Semantics.toSigned .w32 (x % 4294967296)) :
    x = PtxSem.Semantics.toSigned .w32 (x % 4294967296) :=
  (toSigned_w32_emod_eq_self_of_nonneg h0 hlt hs).symm

theorem toSigned_w32_emod_w64_emod_eq_self_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (hs : 0 ≤ PtxSem.Semantics.toSigned .w32 (x % 4294967296)) :
    (PtxSem.Semantics.toSigned .w32 (x % 4294967296)) % 18446744073709551616 = x := by
  rw [Int.emod_eq_of_lt h0 hlt, toSigned_w32] at hs ⊢; split_ifs at hs ⊢ <;> omega

theorem toSigned_w32_eq_emod_w64_of_nonneg {x : ℤ}
    (hlt : x < 18446744073709551616)
    (hs : 0 ≤ PtxSem.Semantics.toSigned .w32 x) :
    PtxSem.Semantics.toSigned .w32 x =
    (PtxSem.Semantics.toSigned .w32 x) % 18446744073709551616 := by
  have hts : PtxSem.Semantics.toSigned .w32 x < 18446744073709551616 := by
    rw [toSigned_w32]; split_ifs <;> omega
  exact (Int.emod_eq_of_lt hs hts).symm

theorem toSigned_w32_emod_w64_eq_of_nonneg {x : ℤ}
    (hlt : x < 18446744073709551616)
    (hs : 0 ≤ PtxSem.Semantics.toSigned .w32 x) :
    (PtxSem.Semantics.toSigned .w32 x) % 18446744073709551616 =
    PtxSem.Semantics.toSigned .w32 x :=
  (toSigned_w32_eq_emod_w64_of_nonneg hlt hs).symm

theorem toSigned_w32_eq_of_emod_eq {x y : ℤ} (h0 : 0 ≤ x) (hlt : x < 4294967296)
    (h : PtxSem.Semantics.toSigned .w32 (x % 4294967296) = y) :
    PtxSem.Semantics.toSigned .w32 x = y := by
  rwa [Int.emod_eq_of_lt h0 hlt] at h

theorem int_mul_ediv_const {x c1 c2 q : ℤ} (h1 : 0 < c1) (h2 : c2 = q * c1) :
    (x * c1) / c2 = x / q := by
  rw [h2]; exact Int.mul_ediv_mul_of_pos_left x q h1

theorem int_const_mul_ediv_const {x c1 c2 q : ℤ} (h1 : 0 < c1) (h2 : c2 = c1 * q) :
    (c1 * x) / c2 = x / q := by
  rw [h2]; exact Int.mul_ediv_mul_of_pos x q h1

theorem toSigned_w32_tdiv_emod_w64_eq_ediv {a b : ℤ}
    (ha0 : 0 ≤ a) (ha : a < 2147483648) (hb0 : 0 ≤ b) :
    (PtxSem.Semantics.toSigned .w32 ((Int.tdiv a b) % 4294967296)) % 18446744073709551616 =
    a / b := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha0]
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha0 hb0
  have hq1 : a / b ≤ a := Int.ediv_le_self b ha0
  rw [Int.emod_eq_of_lt hq0 (by omega), toSigned_w32_of_bounds hq0 (by omega),
      Int.emod_eq_of_lt hq0 (by omega)]

theorem toSigned_w32_tdiv_emod_eq_ediv {a b : ℤ}
    (ha0 : 0 ≤ a) (ha : a < 2147483648) (hb0 : 0 ≤ b) :
    PtxSem.Semantics.toSigned .w32 ((Int.tdiv a b) % 4294967296) = a / b := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha0]
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha0 hb0
  have hq1 : a / b ≤ a := Int.ediv_le_self b ha0
  rw [Int.emod_eq_of_lt hq0 (by omega), toSigned_w32_of_bounds hq0 (by omega)]

/-- `Real.exp (a * Real.tanh 0) = 1`. -/
@[simp] theorem real_exp_mul_tanh_zero (a : ℝ) :
    Real.exp (a * Real.tanh (0 : ℝ)) = (1 : ℝ) := by
  simp [Real.tanh_zero]

theorem real_mul_sum_ones (s : Finset ℤ) (c : ℝ) :
    c * ∑ _ ∈ s, (1 : ℝ) = ∑ _ ∈ s, c := by
  rw [Finset.mul_sum]; simp only [mul_one]

theorem real_sum_ones_mul (s : Finset ℤ) (c : ℝ) :
    (∑ _ ∈ s, (1 : ℝ)) * c = ∑ _ ∈ s, c := by
  rw [Finset.sum_mul]; simp only [one_mul]

/-- Cut a `[0, n)` sum guarded by `j + a - b < N` to `[0, min n (N + b - a))`. -/
theorem finset_sum_Ico_ite_add_sub_lt (n a b N : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico 0 n, if j + a - b < N then f j else 0) =
      ∑ j ∈ Finset.Ico 0 (min n (N + b - a)), f j := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
  omega

/-- `(a + b / log 2) * log 2 = a * log 2 + b`. -/
theorem real_add_div_log2_mul_log2 (a b : ℝ) :
    (a + b / Real.log 2) * Real.log 2 = a * Real.log 2 + b := by
  have hlog : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]

/-- `exp (c * (a - b)) = exp (c * a) / exp (c * b)`. -/
theorem real_exp_mul_sub (c a b : ℝ) :
    Real.exp (c * (a - b)) = Real.exp (c * a) / Real.exp (c * b) := by
  rw [mul_sub, Real.exp_sub]

/-- `exp ((a - b) * c) = exp (a * c) / exp (b * c)`. -/
theorem real_exp_sub_mul (a b c : ℝ) :
    Real.exp ((a - b) * c) = Real.exp (a * c) / Real.exp (b * c) := by
  rw [sub_mul, Real.exp_sub]

/-- A non-empty `Finset.Ico` supremum of finite `ofReal` values is never `⊥`. -/
theorem finset_sup_Ico_ofReal_ne_bot {l h : ℤ} (hlh : l < h) (f : ℤ → ℝ) :
    ((Finset.Ico l h).sup fun j => SymValue.ofReal (f j)) ≠ (⊥ : ExtReal ℝ) := by
  intro heq
  have hmem : l ∈ Finset.Ico l h := Finset.mem_Ico.mpr ⟨le_refl l, hlh⟩
  have hbot := (Finset.sup_eq_bot_iff (fun j => SymValue.ofReal (f j)) (Finset.Ico l h)).mp heq l hmem
  exact SymValue.ofReal_ne_bot (f l) hbot

/-- A non-empty `Finset.Ico` sum of exponentials is strictly positive. -/
theorem finset_sum_Ico_exp_pos {l h : ℤ} (hlh : l < h) (f : ℤ → ℝ) :
    0 < ∑ j ∈ Finset.Ico l h, Real.exp (f j) := by
  calc 0 < Real.exp (f l) := Real.exp_pos (f l)
    _ ≤ ∑ j ∈ Finset.Ico l h, Real.exp (f j) :=
      Finset.single_le_sum (fun j _ => le_of_lt (Real.exp_pos (f j)))
        (Finset.mem_Ico.mpr ⟨le_refl l, hlh⟩)

/-- `m + log (s / exp m) = log s` for `0 < s`. -/
theorem real_add_log_div_exp {s m : ℝ} (hs : 0 < s) :
    m + Real.log (s / Real.exp m) = Real.log s := by
  rw [Real.log_div (ne_of_gt hs) (ne_of_gt (Real.exp_pos m)), Real.log_exp]
  ring

/-- `0 < s → s / exp m ≠ 0`. -/
theorem div_exp_ne_zero_of_pos {s m : ℝ} (hs : 0 < s) : s / Real.exp m ≠ 0 :=
  ne_of_gt (div_pos hs (Real.exp_pos m))

/-- Cut a `[l, h)` `Finset.sup` guarded by `a ≤ j` (with `l ≤ a`) to `[a, h)`. -/
theorem finset_sup_Ico_ite_ge_bot {l a h : ℤ} (hla : l ≤ a) (f : ℤ → ExtReal ℝ) :
    ((Finset.Ico l h).sup fun j => if a ≤ j then f j else (⊥ : ExtReal ℝ)) =
      (Finset.Ico a h).sup f := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    split_ifs with haj
    · exact Finset.le_sup (Finset.mem_Ico.mpr ⟨haj, (Finset.mem_Ico.mp hj).2⟩)
    · exact bot_le
  · apply Finset.sup_le
    intro j hj
    have hmem : j ∈ Finset.Ico l h :=
      Finset.mem_Ico.mpr ⟨le_trans hla (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2⟩
    have hge : a ≤ j := (Finset.mem_Ico.mp hj).1
    simpa [hge] using Finset.le_sup (f := fun j => if a ≤ j then f j else (⊥ : ExtReal ℝ)) hmem

/-- Cut a `[l, h)` `Finset.sup` guarded by `j < b` (with `b ≤ h`) to `[l, b)`. -/
theorem finset_sup_Ico_ite_lt_bot {l b h : ℤ} (hbh : b ≤ h) (f : ℤ → ExtReal ℝ) :
    ((Finset.Ico l h).sup fun j => if j < b then f j else (⊥ : ExtReal ℝ)) =
      (Finset.Ico l b).sup f := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    split_ifs with hjb
    · exact Finset.le_sup (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hjb⟩)
    · exact bot_le
  · apply Finset.sup_le
    intro j hj
    have hmem : j ∈ Finset.Ico l h :=
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbh⟩
    have hlt : j < b := (Finset.mem_Ico.mp hj).2
    simpa [hlt] using Finset.le_sup (f := fun j => if j < b then f j else (⊥ : ExtReal ℝ)) hmem

/-- Telescoping quotient product over `Finset.Ico a b`:
`∏ j ∈ Ico a b, f j / f (j + 1) = f a / f b` when `a ≤ b` and `f` is nowhere zero. -/
theorem finset_prod_Ico_div_succ {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ)
    (hf : ∀ j : ℤ, f j ≠ 0) :
    (∏ j ∈ Finset.Ico a b, f j / f (j + 1)) = f a / f b := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (n : ℤ) := by omega
  subst hb
  clear hab hn
  induction n with
  | zero =>
    simp [hf a]
  | succ k ih =>
    have hsplit : Finset.Ico a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + (k : ℤ) ∉ Finset.Ico a (a + (k : ℤ)) := by simp
    rw [hsplit, Finset.prod_insert hnotmem, ih]
    have h1 : a + (k : ℤ) + 1 = a + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]
    have hfk : f (a + (k : ℤ)) ≠ 0 := hf _
    have hfk1 : f (a + ((k + 1 : ℕ) : ℤ)) ≠ 0 := hf _
    field_simp [hfk, hfk1]

/-- Commuted-index telescoping quotient product: `∏ j ∈ Ico a b, f j / f (1 + j) = f a / f b`. -/
theorem finset_prod_Ico_div_one_add {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ)
    (hf : ∀ j : ℤ, f j ≠ 0) :
    (∏ j ∈ Finset.Ico a b, f j / f (1 + j)) = f a / f b := by
  have hcongr : (∏ j ∈ Finset.Ico a b, f j / f (1 + j)) =
      ∏ j ∈ Finset.Ico a b, f j / f (j + 1) :=
    Finset.prod_congr rfl fun j _ => by rw [add_comm]
  rw [hcongr]
  exact finset_prod_Ico_div_succ hab f hf

/-- Structural congruence for `Prop` equality. -/
theorem prop_eq_congr {α : Sort*} {a b c d : α} (h1 : a = c) (h2 : b = d) :
    (a = b) = (c = d) := by
  rw [h1, h2]

/-- Structural congruence for `Prop` negation. -/
theorem prop_not_congr {p q : Prop} (h : p = q) : (¬ p) = (¬ q) := by
  rw [h]

/-- Structural congruence for `Prop` conjunction. -/
theorem prop_and_congr {a b c d : Prop} (h1 : a = c) (h2 : b = d) :
    (a ∧ b) = (c ∧ d) := by
  rw [h1, h2]

/-- Structural congruence for `Prop` disjunction. -/
theorem prop_or_congr {a b c d : Prop} (h1 : a = c) (h2 : b = d) :
    (a ∨ b) = (c ∨ d) := by
  rw [h1, h2]

/-- `(a + b / log (2 : ℤ)) * log (2 : ℤ) = a * log (2 : ℤ) + b`. -/
theorem real_add_div_log2_mul_log2_int (a b : ℝ) :
    (a + b / Real.log (((2 : ℤ) : ℝ))) * Real.log (((2 : ℤ) : ℝ)) =
      a * Real.log (((2 : ℤ) : ℝ)) + b := by
  have h2 : ((2 : ℤ) : ℝ) = (2 : ℝ) := by norm_num
  rw [h2]
  exact real_add_div_log2_mul_log2 a b

/-- `(a * exp b) / exp b = a`. -/
theorem real_mul_exp_div_exp (a b : ℝ) : (a * Real.exp b) / Real.exp b = a :=
  mul_div_cancel_right₀ a (Real.exp_ne_zero b)

/-- `(a / exp b) * exp b = a`. -/
theorem real_div_exp_mul_exp (a b : ℝ) : (a / Real.exp b) * Real.exp b = a :=
  div_mul_cancel₀ a (Real.exp_ne_zero b)

/-- `(if p then a / c else 0) = (if p then a else 0) / c`. -/
theorem ite_div_zero (p : Prop) [Decidable p] (a c : ℝ) :
    (if p then a / c else (0 : ℝ)) = (if p then a else (0 : ℝ)) / c := by
  split_ifs <;> simp

/-- `(s * (exp x / b)) / exp y = s / b` whenever `x = y`. -/
theorem real_mul_exp_div_div_exp {s b x y : ℝ} (hxy : x = y) :
    (s * (Real.exp x / b)) / Real.exp y = s / b := by
  rw [hxy]
  have hne : Real.exp y ≠ 0 := Real.exp_ne_zero y
  field_simp [hne]

/-- Factor a shared divisor out of an `ite` on `ℝ`: `(if p then a / c else b / c) = (if p then a else b) / c`. -/
theorem ite_div_eq (p : Prop) [Decidable p] (a b c : ℝ) :
    (if p then a / c else b / c) = (if p then a else b) / c := by
  split_ifs <;> rfl

/-- Eliminate a telescoping-product non-vanishing guard whose terms are `Real.exp`. -/
theorem ite_forall_exp_ne_zero {α : Sort*} {lo hi : ℤ} (f : ℤ → ℝ) (y : ℝ) (a b : α)
    [Decidable ((∀ j ∈ Finset.Ico lo hi, Real.exp (f j) ≠ (0 : ℝ)) ∧ Real.exp y ≠ (0 : ℝ))] :
    (if (∀ j ∈ Finset.Ico lo hi, Real.exp (f j) ≠ (0 : ℝ)) ∧ Real.exp y ≠ (0 : ℝ) then a else b) = a := by
  exact ite_eq_left_iff.mpr fun h => absurd ⟨fun j _ => Real.exp_ne_zero (f j), Real.exp_ne_zero y⟩ h

/-- `max ⊥ x = x` on `ExtReal ℝ`. -/
theorem max_bot_eq_right (x : ExtReal ℝ) : max (⊥ : ExtReal ℝ) x = x :=
  max_eq_right bot_le

/-- `max x ⊥ = x` on `ExtReal ℝ`. -/
theorem max_bot_eq_left (x : ExtReal ℝ) : max x (⊥ : ExtReal ℝ) = x :=
  max_eq_left bot_le

/-- Mixed-radix 3D nested sum flattening:
`Σ_{j₀ ∈ [0, a)} Σ_{j₁ ∈ [0, b)} Σ_{j₂ ∈ [0, c)} f ((j₁ + j₀ * b) + j₂ * (a * b)) = Σ_{k ∈ [0, a * b * c)} f k`. -/
theorem finset_sum_Ico_flatten_3d_mix {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (f : ℤ → ℝ) :
    (∑ j₀ ∈ Finset.Ico 0 a, ∑ j₁ ∈ Finset.Ico 0 b, ∑ j₂ ∈ Finset.Ico 0 c,
        f ((j₁ + j₀ * b) + j₂ * (a * b))) =
      ∑ k ∈ Finset.Ico 0 (a * b * c), f k := by
  have hswap1 :
      (∑ j₀ ∈ Finset.Ico 0 a, ∑ j₁ ∈ Finset.Ico 0 b, ∑ j₂ ∈ Finset.Ico 0 c,
          f ((j₁ + j₀ * b) + j₂ * (a * b))) =
        ∑ j₀ ∈ Finset.Ico 0 a, ∑ j₂ ∈ Finset.Ico 0 c, ∑ j₁ ∈ Finset.Ico 0 b,
          f ((j₁ + j₀ * b) + j₂ * (a * b)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  have hinner : ∀ j₂ ∈ Finset.Ico 0 c,
      (∑ j₀ ∈ Finset.Ico 0 a, ∑ j₁ ∈ Finset.Ico 0 b, f ((j₁ + j₀ * b) + j₂ * (a * b))) =
        ∑ m ∈ Finset.Ico 0 (a * b), f (m + j₂ * (a * b)) := by
    intro j₂ _
    rw [finset_sum_Ico_chunk_flatten hb (le_of_lt ha) (fun j₀ j₁ => f ((j₁ + j₀ * b) + j₂ * (a * b)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : m % b + m / b * b = m := by
      have h := Int.emod_add_mul_ediv m b
      linarith
    rw [hm]
  rw [Finset.sum_congr rfl hinner]
  rw [finset_sum_Ico_chunk_flatten (mul_pos ha hb) (le_of_lt hc) (fun j₂ m => f (m + j₂ * (a * b)))]
  have hbound : c * (a * b) = a * b * c := by ring
  rw [hbound]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k % (a * b) + k / (a * b) * (a * b) = k := by
    have h := Int.emod_add_mul_ediv k (a * b)
    linarith
  rw [hk]

/-- Mixed-radix 4D nested sum flattening:
`Σ_{j₀ ∈ [0, a)} Σ_{j₁ ∈ [0, n)} Σ_{j₂ ∈ [0, b)} Σ_{j₃ ∈ [0, c)} f (((j₂ + j₀ * b) + j₃ * (a * b)) + j₁ * (a * b * c)) = Σ_{k ∈ [0, n * (a * b * c))} f k`. -/
theorem finset_sum_Ico_flatten_4d_mix {a n b c : ℤ} (ha : 0 < a) (hn : 0 ≤ n) (hb : 0 < b) (hc : 0 < c)
    (f : ℤ → ℝ) :
    (∑ j₀ ∈ Finset.Ico 0 a, ∑ j₁ ∈ Finset.Ico 0 n, ∑ j₂ ∈ Finset.Ico 0 b, ∑ j₃ ∈ Finset.Ico 0 c,
        f (((j₂ + j₀ * b) + j₃ * (a * b)) + j₁ * (a * b * c))) =
      ∑ k ∈ Finset.Ico 0 (n * (a * b * c)), f k := by
  rw [Finset.sum_comm]
  have hinner : ∀ j₁ ∈ Finset.Ico 0 n,
      (∑ j₀ ∈ Finset.Ico 0 a, ∑ j₂ ∈ Finset.Ico 0 b, ∑ j₃ ∈ Finset.Ico 0 c,
          f (((j₂ + j₀ * b) + j₃ * (a * b)) + j₁ * (a * b * c))) =
        ∑ m ∈ Finset.Ico 0 (a * b * c), f (m + j₁ * (a * b * c)) := fun j₁ _ =>
    finset_sum_Ico_flatten_3d_mix ha hb hc (fun m => f (m + j₁ * (a * b * c)))
  rw [Finset.sum_congr rfl hinner]
  rw [finset_sum_Ico_chunk_flatten (mul_pos (mul_pos ha hb) hc) hn (fun j₁ m => f (m + j₁ * (a * b * c)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k % (a * b * c) + k / (a * b * c) * (a * b * c) = k := by
    have h := Int.emod_add_mul_ediv k (a * b * c)
    linarith
  rw [hk]

/-- Congruence form of `finset_sum_Ico_flatten_3d_mix` with arbitrary RHS upper bound `m = a * b * c`. -/
theorem finset_sum_Ico_flatten_3d_mix_congr {a b c m : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : a * b * c = m)
    (g : ℤ → ℤ → ℤ → ℝ) (f : ℤ → ℝ)
    (hfg : ∀ j₀ ∈ Finset.Ico 0 a, ∀ j₁ ∈ Finset.Ico 0 b, ∀ j₂ ∈ Finset.Ico 0 c,
      g j₀ j₁ j₂ = f ((j₁ + j₀ * b) + j₂ * (a * b))) :
    (∑ j₀ ∈ Finset.Ico 0 a, ∑ j₁ ∈ Finset.Ico 0 b, ∑ j₂ ∈ Finset.Ico 0 c, g j₀ j₁ j₂) =
      ∑ k ∈ Finset.Ico 0 m, f k := by
  subst hm
  rw [← finset_sum_Ico_flatten_3d_mix ha hb hc f]
  exact Finset.sum_congr rfl fun j₀ hj₀ => Finset.sum_congr rfl fun j₁ hj₁ =>
    Finset.sum_congr rfl fun j₂ hj₂ => hfg j₀ hj₀ j₁ hj₁ j₂ hj₂

/-- Guarded mixed-radix 3D flattening with `< N` cut:
`Σ_{j₀ < a} Σ_{j₁ < b} Σ_{j₂ < c} g j₀ j₁ j₂ = Σ_{k < min m (N + m - M)} f k`. -/
theorem finset_sum_Ico_flatten_3d_mix_lt_congr {a b c m M N : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : a * b * c = m)
    (g : ℤ → ℤ → ℤ → ℝ) (f : ℤ → ℝ)
    (hfg : ∀ j₀ ∈ Finset.Ico 0 a, ∀ j₁ ∈ Finset.Ico 0 b, ∀ j₂ ∈ Finset.Ico 0 c,
      g j₀ j₁ j₂ = if ((j₁ + j₀ * b) + j₂ * (a * b)) + M - m < N
                   then f ((j₁ + j₀ * b) + j₂ * (a * b)) else (0 : ℝ)) :
    (∑ j₀ ∈ Finset.Ico 0 a, ∑ j₁ ∈ Finset.Ico 0 b, ∑ j₂ ∈ Finset.Ico 0 c, g j₀ j₁ j₂) =
      ∑ k ∈ Finset.Ico 0 (min m (N + m - M)), f k := by
  rw [finset_sum_Ico_flatten_3d_mix_congr ha hb hc hm g
    (fun k => if k + M - m < N then f k else (0 : ℝ)) hfg]
  exact finset_sum_Ico_ite_add_sub_lt m M m N f

/-- Congruence form of `finset_sum_Ico_flatten_4d_mix` with arbitrary RHS upper bound `hi = n * (a * b * c)`. -/
theorem finset_sum_Ico_flatten_4d_mix_congr {a n b c hi : ℤ}
    (ha : 0 < a) (hn : 0 ≤ n) (hb : 0 < b) (hc : 0 < c) (hhi : n * (a * b * c) = hi)
    (g : ℤ → ℤ → ℤ → ℤ → ℝ) (f : ℤ → ℝ)
    (hfg : ∀ j₀ ∈ Finset.Ico 0 a, ∀ j₁ ∈ Finset.Ico 0 n, ∀ j₂ ∈ Finset.Ico 0 b, ∀ j₃ ∈ Finset.Ico 0 c,
      g j₀ j₁ j₂ j₃ = f (((j₂ + j₀ * b) + j₃ * (a * b)) + j₁ * (a * b * c))) :
    (∑ j₀ ∈ Finset.Ico 0 a, ∑ j₁ ∈ Finset.Ico 0 n, ∑ j₂ ∈ Finset.Ico 0 b, ∑ j₃ ∈ Finset.Ico 0 c,
        g j₀ j₁ j₂ j₃) =
      ∑ k ∈ Finset.Ico 0 hi, f k := by
  subst hhi
  rw [← finset_sum_Ico_flatten_4d_mix ha hn hb hc f]
  exact Finset.sum_congr rfl fun j₀ hj₀ => Finset.sum_congr rfl fun j₁ hj₁ =>
    Finset.sum_congr rfl fun j₂ hj₂ => Finset.sum_congr rfl fun j₃ hj₃ =>
      hfg j₀ hj₀ j₁ hj₁ j₂ hj₂ j₃ hj₃

/-- `exp ((s * (a - b)) * c) = exp ((s * a) * c) / exp ((s * b) * c)`. -/
theorem real_exp_mul_sub_mul (s a b c : ℝ) :
    Real.exp ((s * (a - b)) * c) = Real.exp ((s * a) * c) / Real.exp ((s * b) * c) := by
  rw [mul_sub, sub_mul, Real.exp_sub]

/-- Direct O(1) congruence lemmas for `ℝ` and `Max` (avoiding `congr` lemma synthesis on large terms). -/
theorem real_add_congr {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : a + b = c + d := by rw [h1, h2]
theorem real_sub_congr {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : a - b = c - d := by rw [h1, h2]
theorem real_mul_congr {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : a * b = c * d := by rw [h1, h2]
theorem real_div_congr {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : a / b = c / d := by rw [h1, h2]
theorem max_congr {α : Type*} [Max α] {a b c d : α} (h1 : a = c) (h2 : b = d) :
    max a b = max c d := by rw [h1, h2]

/-- O(1) constant-branch integer `ite` bounds: if `b ≤ a` then `b ≤ (if p then a else b) ≤ a`,
and symmetrically if `a ≤ b`. Allows linear integer arithmetic (`omega`) to bound 0/1 indicator
expressions without case-splitting on their condition `p`. -/
theorem int_ite_const_bounds_ge {p : Prop} [Decidable p] {a b : ℤ}
    (h : @decide (b ≤ a) (Int.decLe b a) = true) :
    b ≤ (if p then a else b) ∧ (if p then a else b) ≤ a := by
  have hba : b ≤ a := of_decide_eq_true h
  split_ifs <;> omega

theorem int_ite_const_bounds_le {p : Prop} [Decidable p] {a b : ℤ}
    (h : @decide (a ≤ b) (Int.decLe a b) = true) :
    a ≤ (if p then a else b) ∧ (if p then a else b) ≤ b := by
  have hab : a ≤ b := of_decide_eq_true h
  split_ifs <;> omega

/-- Disjoint bitmasks add without carry on `ℕ`: if `p &&& q = 0` then `p + q = p ||| q`. -/
private theorem nat_add_eq_or_of_and_eq_zero : ∀ p q : Nat, (p &&& q) = 0 → p + q = (p ||| q) := by
  intro p
  induction p using Nat.binaryRec with
  | zero => intro q _; simp
  | bit b p ih =>
    intro q h
    induction q using Nat.binaryRec with
    | zero => simp
    | bit c q _ =>
      have hlsb : (Nat.bit b p &&& Nat.bit c q).testBit 0 = false := by rw [h]; rfl
      rw [Nat.testBit_and, Nat.testBit_bit_zero, Nat.testBit_bit_zero] at hlsb
      have hhi : (p &&& q) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have hsucc : (Nat.bit b p &&& Nat.bit c q).testBit (i + 1) = false := by
          rw [h]; exact Nat.zero_testBit (i + 1)
        rw [Nat.testBit_and, Nat.testBit_bit_succ, Nat.testBit_bit_succ] at hsucc
        simpa [Nat.testBit_and] using hsucc
      have hrec : p + q = (p ||| q) := ih q hhi
      have hor : (Nat.bit b p ||| Nat.bit c q) = Nat.bit (b || c) (p ||| q) := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp
        | succ k => simp [Nat.testBit_or, Nat.testBit_bit_succ]
      rw [hor, ← hrec]
      cases b <;> cases c <;> simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Nat.bit, Bool.cond_false, Bool.cond_true] at hlsb ⊢ <;> first | contradiction | omega

/-- Bitwise complement partition on `BitVec`: for `0 ≤ x < 2^min(w1, w2)` and `m < 2^min(w1, w2)`
with `c = 2^w1 - 1 - m`, knowing `(x &&& m) = v` (at width `w2`) determines `(x &&& c) = x - v`
(at width `w1`). Discharges `withThreadBits` (`tid = (tid &&& ~m) + v`) directly from `htid_guard`. -/
theorem int_bitvec_and_compl_eq_of_eq {w1 w2 m c : Nat} {x v : ℤ}
    (hx0 : 0 ≤ x)
    (hx1 : x < ((2 ^ w1 : Nat) : ℤ))
    (hx2 : x < ((2 ^ w2 : Nat) : ℤ))
    (hm1 : m < 2 ^ w1) (hm2 : m < 2 ^ w2)
    (hc : c = 2 ^ w1 - 1 - m)
    (hguard : ((BitVec.ofNat w2 x.toNat &&& BitVec.ofNat w2 m).toNat : ℤ) = v) :
    ((BitVec.ofNat w1 x.toNat &&& BitVec.ofNat w1 c).toNat : ℤ) = x - v := by
  have hx1n : x.toNat < 2 ^ w1 := by omega
  have hx2n : x.toNat < 2 ^ w2 := by omega
  have hc_lt : c < 2 ^ w1 := by omega
  have hbv_not : BitVec.ofNat w1 c = ~~~(BitVec.ofNat w1 m) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc_lt, Nat.mod_eq_of_lt hm1, hc]
  have h1 : (BitVec.ofNat w1 x.toNat &&& BitVec.ofNat w1 c).toNat =
      (BitVec.ofNat w1 x.toNat &&& ~~~(BitVec.ofNat w1 m)).toNat := by rw [hbv_not]
  have h2 : (BitVec.ofNat w2 x.toNat &&& BitVec.ofNat w2 m).toNat =
      (BitVec.ofNat w1 x.toNat &&& BitVec.ofNat w1 m).toNat := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx1n, Nat.mod_eq_of_lt hx2n, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2]
  set a := BitVec.ofNat w1 x.toNat
  set b := BitVec.ofNat w1 m
  have hand0 : ((a &&& ~~~b).toNat &&& (a &&& b).toNat) = 0 := by
    have : (a &&& ~~~b) &&& (a &&& b) = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
      cases a.getLsbD i <;> cases b.getLsbD i <;> simp
    have hto := congrArg BitVec.toNat this
    simpa [BitVec.toNat_and] using hto
  have hor_eq : ((a &&& ~~~b).toNat ||| (a &&& b).toNat) = a.toNat := by
    have : (a &&& ~~~b) ||| (a &&& b) = a := by
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
      cases a.getLsbD i <;> cases b.getLsbD i <;> simp
    have hto := congrArg BitVec.toNat this
    simpa [BitVec.toNat_or] using hto
  have hsum : (a &&& ~~~b).toNat + (a &&& b).toNat = x.toNat := by
    rw [nat_add_eq_or_of_and_eq_zero _ _ hand0, hor_eq]
    simp [a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx1n]
  rw [h1]
  rw [h2] at hguard
  omega

/-- Modulo-wrapped variant of `int_bitvec_and_compl_eq_of_eq` for `((x % 2^w1).toNat)`. -/
theorem int_bitvec_and_compl_emod_eq_of_eq {w1 w2 m c : Nat} {mod1 x v : ℤ}
    (hx0 : 0 ≤ x)
    (hx1 : x < ((2 ^ w1 : Nat) : ℤ))
    (hx2 : x < ((2 ^ w2 : Nat) : ℤ))
    (hm1 : m < 2 ^ w1) (hm2 : m < 2 ^ w2)
    (hc : c = 2 ^ w1 - 1 - m)
    (hmod1 : mod1 = ((2 ^ w1 : Nat) : ℤ))
    (hguard : ((BitVec.ofNat w2 x.toNat &&& BitVec.ofNat w2 m).toNat : ℤ) = v) :
    ((BitVec.ofNat w1 (x % mod1).toNat &&& BitVec.ofNat w1 c).toNat : ℤ) = x - v := by
  subst hmod1
  rw [Int.emod_eq_of_lt hx0 hx1]
  exact int_bitvec_and_compl_eq_of_eq hx0 hx1 hx2 hm1 hm2 hc hguard

/-- `¬ ((if ¬ P then ⊥ else ofReal x) = ⊥) ↔ P`. -/
theorem not_ite_not_bot_ofReal_eq_bot {P : Prop} [Decidable P] {x : ℝ} :
    (¬ ((if ¬ P then (⊥ : ExtReal ℝ) else SymValue.ofReal x) = (⊥ : ExtReal ℝ))) ↔ P := by
  by_cases h : P <;> simp [h, SymValue.ofReal]

/-- `¬ ((if P then ⊥ else ofReal x) = ⊥) ↔ ¬ P`. -/
theorem not_ite_bot_ofReal_eq_bot {P : Prop} [Decidable P] {x : ℝ} :
    (¬ ((if P then (⊥ : ExtReal ℝ) else SymValue.ofReal x) = (⊥ : ExtReal ℝ))) ↔ ¬ P := by
  by_cases h : P <;> simp [h, SymValue.ofReal]

/-- Collapse guarded `extExp` over `if ¬ P then ⊥ else ofReal x` directly to `if P then Real.exp x else 0`. -/
theorem ite_not_ite_not_bot_extExp {P : Prop} [Decidable P] {x : ℝ} :
    (if ¬ ((if ¬ P then (⊥ : ExtReal ℝ) else SymValue.ofReal x) = (⊥ : ExtReal ℝ)) then
      extExp (if (if ¬ P then (⊥ : ExtReal ℝ) else SymValue.ofReal x) = (⊥ : ExtReal ℝ)
              then SymValue.ofReal (0 : ℝ)
              else if ¬ P then (⊥ : ExtReal ℝ) else SymValue.ofReal x)
     else (0 : ℝ)) = if P then Real.exp x else (0 : ℝ) := by
  by_cases h : P
  · simp [h, extExp_ofReal]
  · simp [h]

/-- Collapse guarded `extExp` over `if P then ⊥ else ofReal x` directly to `if ¬ P then Real.exp x else 0`. -/
theorem ite_not_ite_bot_extExp {P : Prop} [Decidable P] {x : ℝ} :
    (if ¬ ((if P then (⊥ : ExtReal ℝ) else SymValue.ofReal x) = (⊥ : ExtReal ℝ)) then
      extExp (if (if P then (⊥ : ExtReal ℝ) else SymValue.ofReal x) = (⊥ : ExtReal ℝ)
              then SymValue.ofReal (0 : ℝ)
              else if P then (⊥ : ExtReal ℝ) else SymValue.ofReal x)
     else (0 : ℝ)) = if ¬ P then Real.exp x else (0 : ℝ) := by
  by_cases h : P
  · simp [h]
  · simp [h, extExp_ofReal]

/-- `(if (if P then ofReal x else ⊥) = ⊥ then a else b) = if P then b else a`. -/
theorem ite_ite_ofReal_bot_eq_bot {α : Sort _} {P : Prop} [Decidable P] {x : ℝ} {a b : α} :
    (if (if P then SymValue.ofReal x else (⊥ : ExtReal ℝ)) = (⊥ : ExtReal ℝ) then a else b) =
      if P then b else a := by
  by_cases h : P <;> simp [h, SymValue.ofReal]

/-- Nested same-condition `if`: `(if P then (if P then a else b) else c) = if P then a else c`. -/
theorem ite_ite_same {α : Sort _} {P : Prop} [Decidable P] {a b c : α} :
    (if P then (if P then a else b) else c) = if P then a else c := by
  by_cases h : P <;> simp [h]

/-- Exact extraction of contiguous bitfield `[s, s + k)` via `&&& ((2^k - 1) * 2^s)`. -/
theorem nat_and_shifted_mask {s k y : Nat} :
    (y &&& ((2 ^ k - 1) * 2 ^ s)) = ((y / 2 ^ s) % 2 ^ k) * 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hs : s ≤ i
  · by_cases hik : i - s < k
    · simp [hs, hik, Nat.sub_add_cancel hs]
    · simp [hs, hik]
  · simp [hs]

/-- Exact clearing of contiguous bitfield `[s, s + k)` in a `w`-bit word:
`((BitVec.ofNat w (x % 2^w).toNat &&& BitVec.ofNat w (2^w - 1 - (2^k - 1) * 2^s)).toNat : ℤ) =
  x % 2^w - (((x % 2^w) / 2^s) % 2^k) * 2^s`. -/
theorem int_bitvec_and_compl_shifted_mask_emod_lit {w s k c : Nat} {pS pW pK x : ℤ}
    (hsk : s + k ≤ w)
    (hpS : pS = (2 : ℤ) ^ s) (hpW : pW = (2 : ℤ) ^ w) (hpK : pK = (2 : ℤ) ^ k)
    (hc : c = 2 ^ w - 1 - (2 ^ k - 1) * 2 ^ s) :
    ((BitVec.ofNat w (x % pW).toNat &&& BitVec.ofNat w c).toNat : ℤ) =
      x % pW - (((x % pW) / pS) % pK) * pS := by
  subst hpS hpW hpK
  set y : ℤ := x % (2 : ℤ) ^ w
  have hy0 : 0 ≤ y := Int.emod_nonneg x (by positivity)
  have hy1 : y < ((2 ^ w : Nat) : ℤ) := by
    have := Int.emod_lt_of_pos x (by positivity : (0 : ℤ) < (2 : ℤ) ^ w)
    exact_mod_cast this
  have hm_lt : (2 ^ k - 1) * 2 ^ s < 2 ^ w := by
    have h1 : (2 ^ k - 1) * 2 ^ s < 2 ^ k * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos) (Nat.two_pow_pos s)
    rw [← Nat.pow_add] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hguard : ((BitVec.ofNat w y.toNat &&& BitVec.ofNat w ((2 ^ k - 1) * 2 ^ s)).toNat : ℤ) =
      ((y / (2 : ℤ) ^ s) % (2 : ℤ) ^ k) * (2 : ℤ) ^ s := by
    have hyEq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy0
    have hyLtN : y.toNat < 2 ^ w := by omega
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hyLtN, Nat.mod_eq_of_lt hm_lt]
    rw [nat_and_shifted_mask]
    push_cast
    rw [hyEq]
  exact int_bitvec_and_compl_eq_of_eq hy0 hy1 hy1 hm_lt hm_lt hc hguard

/-- Bounded form of `int_bitvec_and_compl_shifted_mask_emod_lit`: when `0 ≤ x < 2^w`, the
inner `% 2^w` simplifies away completely so downstream linear arithmetic sees bare `x`. -/
theorem int_bitvec_and_compl_shifted_mask_emod_of_bounds_lit {w s k c : Nat} {pS pW pK x : ℤ}
    (hsk : s + k ≤ w)
    (hx0 : 0 ≤ x) (hx1 : x < pW)
    (hpS : pS = (2 : ℤ) ^ s) (hpW : pW = (2 : ℤ) ^ w) (hpK : pK = (2 : ℤ) ^ k)
    (hc : c = 2 ^ w - 1 - (2 ^ k - 1) * 2 ^ s) :
    ((BitVec.ofNat w (x % pW).toNat &&& BitVec.ofNat w c).toNat : ℤ) =
      x - ((x / pS) % pK) * pS := by
  rw [int_bitvec_and_compl_shifted_mask_emod_lit hsk hpS hpW hpK hc, Int.emod_eq_of_lt hx0 hx1]

/-- Drop a zero prefix `[a, s)` of a `Finset.Ico a b` sum and shift the remaining `[s, b)`
to `[0, b' - s)` via `j ↦ s + j`. -/
theorem finset_sum_Ico_prefix_zero_shift_congr {a b b' s : ℤ} {f g : ℤ → ℝ}
    (has : a ≤ s) (hsb : s ≤ b) (hbb : b' = b)
    (hpre : ∀ j ∈ Finset.Ico a s, f j = 0)
    (hbody : ∀ j ∈ Finset.Ico 0 (b' - s), f (s + j) = g j) :
    (∑ j ∈ Finset.Ico a b, f j) = ∑ j ∈ Finset.Ico 0 (b' - s), g j := by
  subst hbb
  have hdisj : Disjoint (Finset.Ico a s) (Finset.Ico s b') := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [← Finset.Ico_union_Ico_eq_Ico has hsb, Finset.sum_union hdisj, Finset.sum_eq_zero hpre, zero_add]
  symm
  refine Finset.sum_nbij (fun j => s + j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · intro x _ y _ hxy
    dsimp only at hxy
    omega
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Ico] at hy
    exact ⟨y - s, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro j hj
    exact (hbody j (Finset.mem_coe.mp hj)).symm

/-! ## General Modular, Euclidean, and BitVec Congruence / XOR Reduction Rules -/

/-- Unconditional nonnegativity of `a % b` for `0 ≤ a` and ANY `b : ℤ` (including `b = 0` or `b < 0`). -/
theorem int_emod_nonneg_of_nonneg {a : ℤ} (ha : 0 ≤ a) (b : ℤ) : 0 ≤ a % b := by
  by_cases hb : b = 0
  · subst hb; simpa using ha
  · exact Int.emod_nonneg a hb

/-- Congruence for `BitVec` XOR lifted to `ℤ`. -/
theorem int_bitvec_xor_congr {w : Nat} {a a' b b' : ℤ} (ha : a = a') (hb : b = b') :
    ((BitVec.ofNat w a.toNat ^^^ BitVec.ofNat w b.toNat).toNat : ℤ) =
    ((BitVec.ofNat w a'.toNat ^^^ BitVec.ofNat w b'.toNat).toNat : ℤ) := by
  rw [ha, hb]

/-- Congruence for `BitVec` AND lifted to `ℤ`. -/
theorem int_bitvec_and_congr {w : Nat} {a a' b b' : ℤ} (ha : a = a') (hb : b = b') :
    ((BitVec.ofNat w a.toNat &&& BitVec.ofNat w b.toNat).toNat : ℤ) =
    ((BitVec.ofNat w a'.toNat &&& BitVec.ofNat w b'.toNat).toNat : ℤ) := by
  rw [ha, hb]

/-- Any `w`-bit `BitVec` lifted to `ℤ` is nonnegative. -/
theorem int_bitvec_toNat_nonneg {w : Nat} (bv : BitVec w) : (0 : ℤ) ≤ (bv.toNat : ℤ) :=
  Int.natCast_nonneg bv.toNat

/-- Any `w`-bit `BitVec` lifted to `ℤ` is strictly below `2^w`. -/
theorem int_bitvec_toNat_lt {w : Nat} (bv : BitVec w) : (bv.toNat : ℤ) < (2 : ℤ) ^ w := by
  have h : bv.toNat < 2 ^ w := bv.isLt
  exact_mod_cast h

/-- Literal-modulus form of `int_bitvec_toNat_lt` (`pW = 2^w`). -/
theorem int_bitvec_toNat_lt_lit {w : Nat} {pW : ℤ} (hpW : pW = (2 : ℤ) ^ w) (bv : BitVec w) :
    (bv.toNat : ℤ) < pW := by
  rw [hpW]; exact int_bitvec_toNat_lt bv

/-- Exact 1-bit XOR over `w`-bit `BitVec` (`w ≥ 1`): for `0 ≤ a < 2` and `0 ≤ b < 2`,
`((BitVec.ofNat w a.toNat ^^^ BitVec.ofNat w b.toNat).toNat : ℤ) = (a + b) % 2`. -/
theorem int_bitvec_xor_bit {w : Nat} (hw : 1 ≤ w) {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 2) (hb0 : 0 ≤ b) (hb1 : b < 2) :
    ((BitVec.ofNat w a.toNat ^^^ BitVec.ofNat w b.toNat).toNat : ℤ) = (a + b) % 2 := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Int.toNat_zero, Int.toNat_one,
      Nat.mod_eq_of_lt (by omega : 0 < 2 ^ w), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w)] <;>
    decide

/-- Unconditional 1-bit `BitVec` XOR on `% 2` residues (`w ≥ 1`). -/
theorem int_bitvec_xor_mod2 {w : Nat} (hw : 1 ≤ w) (a b : ℤ) :
    ((BitVec.ofNat w (a % 2).toNat ^^^ BitVec.ofNat w (b % 2).toNat).toNat : ℤ) = (a + b) % 2 := by
  rw [int_bitvec_xor_bit hw (by omega) (by omega) (by omega) (by omega)]
  omega

/-- Unconditional 1-bit `BitVec` XOR on `((a % 2) % M)` residues (`w ≥ 1`, `2 ∣ M`, `M > 0`). -/
theorem int_bitvec_xor_mod2_emod {w : Nat} {M : ℤ} (hw : 1 ≤ w) (hM : 2 ≤ M) (a b : ℤ) :
    ((BitVec.ofNat w ((a % 2) % M).toNat ^^^ BitVec.ofNat w ((b % 2) % M).toNat).toNat : ℤ) =
      (a + b) % 2 := by
  rw [Int.emod_eq_of_lt (by omega) (by omega : a % 2 < M),
      Int.emod_eq_of_lt (by omega) (by omega : b % 2 < M)]
  exact int_bitvec_xor_mod2 hw a b

/-- Unconditional 1-bit `BitVec` XOR of `a % 2` with constant `1` (`w ≥ 1`). -/
theorem int_bitvec_xor_mod2_const1 {w : Nat} (hw : 1 ≤ w) (a : ℤ) :
    ((BitVec.ofNat w (a % 2).toNat ^^^ BitVec.ofNat w (1 : ℤ).toNat).toNat : ℤ) = (a + 1) % 2 := by
  rw [int_bitvec_xor_bit hw (by omega) (by omega) (by omega) (by omega)]
  omega

/-- Unconditional 1-bit `BitVec` XOR of constant `1` with `a % 2` (`w ≥ 1`). -/
theorem int_bitvec_xor_const1_mod2 {w : Nat} (hw : 1 ≤ w) (a : ℤ) :
    ((BitVec.ofNat w (1 : ℤ).toNat ^^^ BitVec.ofNat w (a % 2).toNat).toNat : ℤ) = (a + 1) % 2 := by
  rw [int_bitvec_xor_bit hw (by omega) (by omega) (by omega) (by omega)]
  omega

/-- Unconditional 1-bit `BitVec` XOR of `(a % 2) % M` with `(1 : ℤ) % M` (`w ≥ 1`, `2 ≤ M`). -/
theorem int_bitvec_xor_mod2_const1_emod {w : Nat} {M : ℤ} (hw : 1 ≤ w) (hM : 2 ≤ M) (a : ℤ) :
    ((BitVec.ofNat w ((a % 2) % M).toNat ^^^ BitVec.ofNat w ((1 : ℤ) % M).toNat).toNat : ℤ) =
      (a + 1) % 2 := by
  rw [Int.emod_eq_of_lt (by omega) (by omega : a % 2 < M),
      Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < M)]
  exact int_bitvec_xor_mod2_const1 hw a

/-- Unconditional 1-bit `BitVec` XOR of `(1 : ℤ) % M` with `(a % 2) % M` (`w ≥ 1`, `2 ≤ M`). -/
theorem int_bitvec_xor_const1_mod2_emod {w : Nat} {M : ℤ} (hw : 1 ≤ w) (hM : 2 ≤ M) (a : ℤ) :
    ((BitVec.ofNat w ((1 : ℤ) % M).toNat ^^^ BitVec.ofNat w ((a % 2) % M).toNat).toNat : ℤ) =
      (a + 1) % 2 := by
  rw [Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < M),
      Int.emod_eq_of_lt (by omega) (by omega : a % 2 < M)]
  exact int_bitvec_xor_const1_mod2 hw a

/-- Unconditional 1-bit `BitVec` XOR of `(if p then 1 else 0)` with constant `1` (`w ≥ 1`). -/
theorem int_bitvec_xor_ite01_const1 {w : Nat} (hw : 1 ≤ w) (p : Prop) [Decidable p] :
    ((BitVec.ofNat w (if p then (1 : ℤ) else 0).toNat ^^^ BitVec.ofNat w (1 : ℤ).toNat).toNat : ℤ) =
      if p then 0 else 1 := by
  split_ifs
  · rw [int_bitvec_xor_bit hw (by omega) (by omega) (by omega) (by omega)]; norm_num
  · rw [int_bitvec_xor_bit hw (by omega) (by omega) (by omega) (by omega)]; norm_num

/-- Unconditional 1-bit `BitVec` XOR of `(if p then 1 else 0) % M` with `(1 : ℤ) % M` (`w ≥ 1`, `2 ≤ M`). -/
theorem int_bitvec_xor_ite01_const1_emod {w : Nat} {M : ℤ} (hw : 1 ≤ w) (hM : 2 ≤ M)
    (p : Prop) [Decidable p] :
    ((BitVec.ofNat w ((if p then (1 : ℤ) else 0) % M).toNat ^^^
      BitVec.ofNat w ((1 : ℤ) % M).toNat).toNat : ℤ) = if p then 0 else 1 := by
  rw [Int.emod_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega),
      Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < M)]
  exact int_bitvec_xor_ite01_const1 hw p

/-- Unconditional 1-bit `BitVec` XOR of `(1 : ℤ) % M` with `(if p then 1 else 0) % M` (`w ≥ 1`, `2 ≤ M`). -/
theorem int_bitvec_xor_const1_ite01_emod {w : Nat} {M : ℤ} (hw : 1 ≤ w) (hM : 2 ≤ M)
    (p : Prop) [Decidable p] :
    ((BitVec.ofNat w ((1 : ℤ) % M).toNat ^^^
      BitVec.ofNat w ((if p then (1 : ℤ) else 0) % M).toNat).toNat : ℤ) = if p then 0 else 1 := by
  rw [BitVec.xor_comm]
  exact int_bitvec_xor_ite01_const1_emod hw hM p

/-- Unconditional 1-bit `BitVec` XOR of `(if p then 0 else 1) % M` with `(1 : ℤ) % M` (`w ≥ 1`, `2 ≤ M`). -/
theorem int_bitvec_xor_ite10_const1_emod {w : Nat} {M : ℤ} (hw : 1 ≤ w) (hM : 2 ≤ M)
    (p : Prop) [Decidable p] :
    ((BitVec.ofNat w ((if p then (0 : ℤ) else 1) % M).toNat ^^^
      BitVec.ofNat w ((1 : ℤ) % M).toNat).toNat : ℤ) = if p then 1 else 0 := by
  split_ifs
  · rw [Int.emod_eq_of_lt (by omega) (by omega : (0 : ℤ) < M),
        Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < M),
        int_bitvec_xor_bit hw (by omega) (by omega) (by omega) (by omega)]; norm_num
  · rw [Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < M),
        int_bitvec_xor_bit hw (by omega) (by omega) (by omega) (by omega)]; norm_num

/-- Unconditional 1-bit `BitVec` XOR of `(if p then 1 else 0) % M` with `(b % 2) % M` (`w ≥ 1`, `2 ≤ M`). -/
theorem int_bitvec_xor_ite01_mod2_emod {w : Nat} {M : ℤ} (hw : 1 ≤ w) (hM : 2 ≤ M)
    (p : Prop) [Decidable p] (b : ℤ) :
    ((BitVec.ofNat w ((if p then (1 : ℤ) else 0) % M).toNat ^^^
      BitVec.ofNat w ((b % 2) % M).toNat).toNat : ℤ) = ((if p then (1 : ℤ) else 0) + b) % 2 := by
  rw [Int.emod_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega),
      Int.emod_eq_of_lt (by omega) (by omega : b % 2 < M),
      int_bitvec_xor_bit hw (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) (by omega)]
  split_ifs <;> omega

/-- Unconditional 1-bit `BitVec` XOR of `(b % 2) % M` with `(if p then 1 else 0) % M` (`w ≥ 1`, `2 ≤ M`). -/
theorem int_bitvec_xor_mod2_ite01_emod {w : Nat} {M : ℤ} (hw : 1 ≤ w) (hM : 2 ≤ M)
    (b : ℤ) (p : Prop) [Decidable p] :
    ((BitVec.ofNat w ((b % 2) % M).toNat ^^^
      BitVec.ofNat w ((if p then (1 : ℤ) else 0) % M).toNat).toNat : ℤ) =
      (b + (if p then (1 : ℤ) else 0)) % 2 := by
  rw [BitVec.xor_comm, int_bitvec_xor_ite01_mod2_emod hw hM p b]
  ring_nf

/-- Exact 2-bit `BitVec` XOR on `((a % 4) % M)` residues (`w ≥ 2`, `4 ≤ M`). -/
theorem int_bitvec_xor_mod4_emod {w : Nat} {M : ℤ} (hw : 2 ≤ w) (hM : 4 ≤ M) (a b : ℤ) :
    ((BitVec.ofNat w ((a % 4) % M).toNat ^^^ BitVec.ofNat w ((b % 4) % M).toNat).toNat : ℤ) =
      ((a + b) % 2) + 2 * (((a / 2) + (b / 2)) % 2) := by
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have haM : (a % 4) % M = a % 4 := Int.emod_eq_of_lt (by omega) (by omega)
  have hbM : (b % 4) % M = b % 4 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [haM, hbM]
  set r1 : ℤ := a % 4
  set r2 : ℤ := b % 4
  have hr1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3 := by omega
  have hr2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 := by omega
  have h_rhs : ((a + b) % 2) + 2 * (((a / 2) + (b / 2)) % 2) =
      ((r1 + r2) % 2) + 2 * (((r1 / 2) + (r2 / 2)) % 2) := by omega
  rw [h_rhs]
  rcases hr1 with h1 | h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;>
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat] <;>
    (try rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ w)]) <;>
    (try rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ w)]) <;>
    decide

/-- Nested Euclidean shift/mod/div identity:
for `d₁ > 0`, `d₂ > 0`, `m > 0`, `((x / d₁ + c * d₂) % (d₂ * m)) / d₂ = (c + y / (d₁ * d₂)) % m`
whenever `x = y`. -/
theorem int_ediv_add_emod_ediv_eq {x y d₁ d₂ c m cd2 d2m d1d2 : ℤ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm : 0 < m)
    (hcd2 : cd2 = c * d₂) (hd2m : d2m = d₂ * m) (hd1d2 : d1d2 = d₁ * d₂)
    (hxy : x = y) :
    ((x / d₁ + cd2) % d2m) / d₂ = (c + y / d1d2) % m := by
  subst hxy hcd2 hd2m hd1d2
  set q : ℤ := x / d₁ + c * d₂
  have h1 : (q % (d₂ * m)) / d₂ = (q / d₂) % m := by
    have hdiv : q = (d₂ * m) * (q / (d₂ * m)) + q % (d₂ * m) := by
      linarith [Int.emod_add_mul_ediv q (d₂ * m)]
    have hrem0 : 0 ≤ q % (d₂ * m) := Int.emod_nonneg q (by positivity)
    have hrem1 : q % (d₂ * m) < d₂ * m := Int.emod_lt_of_pos q (by positivity)
    have hqdiv : q / d₂ = m * (q / (d₂ * m)) + (q % (d₂ * m)) / d₂ := by
      conv_lhs => rw [hdiv]
      rw [show d₂ * m * (q / (d₂ * m)) = (m * (q / (d₂ * m))) * d₂ by ring,
          Int.mul_add_ediv_right _ _ (ne_of_gt hd₂)]
    rw [hqdiv, Int.mul_add_emod_self_left]
    exact (Int.emod_eq_of_lt (Int.ediv_nonneg hrem0 (le_of_lt hd₂))
      (Int.ediv_lt_of_lt_mul hd₂ (by linarith))).symm
  rw [h1]
  have h2 : q / d₂ = c + x / (d₁ * d₂) := by
    simp only [q]
    rw [Int.add_mul_ediv_right _ _ (ne_of_gt hd₂), Int.ediv_ediv_of_nonneg (le_of_lt hd₁), add_comm]
  rw [h2]

/-- Low-bit XOR does not change bits at or above `2^k`:
when `0 ≤ b % 2^w < 2^k` and `k ≤ w`, `((BitVec.ofNat w (a % 2^w).toNat ^^^ BitVec.ofNat w (b % 2^w).toNat).toNat : ℤ) / 2^k = (a % 2^w) / 2^k`. -/
theorem int_bitvec_xor_div_two_pow {w k : Nat} {a b pW pK : ℤ}
    (hkw : k ≤ w) (hpW : pW = (2 : ℤ) ^ w) (hpK : pK = (2 : ℤ) ^ k)
    (hb0 : 0 ≤ b % pW) (hb1 : b % pW < pK) :
    ((BitVec.ofNat w (a % pW).toNat ^^^ BitVec.ofNat w (b % pW).toNat).toNat : ℤ) / pK =
      (a % pW) / pK := by
  subst hpW hpK
  set x : ℤ := a % (2 : ℤ) ^ w
  set y : ℤ := b % (2 : ℤ) ^ w
  have hx0 : 0 ≤ x := Int.emod_nonneg a (by positivity)
  have hx1 : x < ((2 ^ w : Nat) : ℤ) := by
    have := Int.emod_lt_of_pos a (by positivity : (0 : ℤ) < (2 : ℤ) ^ w)
    exact_mod_cast this
  have hy1 : y < ((2 ^ k : Nat) : ℤ) := by exact_mod_cast hb1
  have hkwPow : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hkw
  have hxN : x.toNat < 2 ^ w := by omega
  have hyN : y.toNat < 2 ^ k := by omega
  have hyNw : y.toNat < 2 ^ w := lt_of_lt_of_le hyN hkwPow
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyNw]
  have hnat : (x.toNat ^^^ y.toNat) / 2 ^ k = x.toNat / 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_div_two_pow, Nat.testBit_xor]
    have hbit : y.toNat.testBit (i + k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hyN (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left k i)))
    rw [hbit, Bool.xor_false]
  have hcast : ((x.toNat ^^^ y.toNat : Nat) : ℤ) / ((2 ^ k : Nat) : ℤ) =
      (((x.toNat ^^^ y.toNat) / 2 ^ k : Nat) : ℤ) :=
    (Int.natCast_ediv (x.toNat ^^^ y.toNat) (2 ^ k)).symm
  have hcast2 : (x.toNat : ℤ) / ((2 ^ k : Nat) : ℤ) = ((x.toNat / 2 ^ k : Nat) : ℤ) :=
    (Int.natCast_ediv x.toNat (2 ^ k)).symm
  have hxEq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
  have h2kEq : ((2 ^ k : Nat) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  rw [← h2kEq, hcast, hnat, ← hcast2, hxEq]

/-- Power-of-two shift-mask invariance modulo `2^64`: `(x % 2^64) / 16 % 8 = (x / 16) % 8`. -/
theorem int_emod_64_ediv16_mod8 (x : ℤ) :
    (x % (18446744073709551616 : ℤ)) / (16 : ℤ) % (8 : ℤ) = (x / (16 : ℤ)) % (8 : ℤ) := by
  omega

/-- Power-of-two shift-mask invariance modulo `2^64`: `(x % 2^64) / 32 % 8 = (x / 32) % 8`. -/
theorem int_emod_64_ediv32_mod8 (x : ℤ) :
    (x % (18446744073709551616 : ℤ)) / (32 : ℤ) % (8 : ℤ) = (x / (32 : ℤ)) % (8 : ℤ) := by
  omega

/-- Power-of-two shift-mask invariance modulo `2^64`: `(x % 2^64) / 128 % 8 = (x / 128) % 8`. -/
theorem int_emod_64_ediv128_mod8 (x : ℤ) :
    (x % (18446744073709551616 : ℤ)) / (128 : ℤ) % (8 : ℤ) = (x / (128 : ℤ)) % (8 : ℤ) := by
  omega

/-- Power-of-two shift-mask invariance modulo `2^64`: `(x % 2^64) / 256 % 8 = (x / 256) % 8`. -/
theorem int_emod_64_ediv256_mod8 (x : ℤ) :
    (x % (18446744073709551616 : ℤ)) / (256 : ℤ) % (8 : ℤ) = (x / (256 : ℤ)) % (8 : ℤ) := by
  omega

/-- Nested Euclidean shift-mask collapse (`Int.ediv_ediv`): `(x / a) % 8 / 2 = (x / (a * 2)) % 4` for `0 < a`. -/
theorem int_ediv_emod_8_2 (x a : ℤ) (ha : 0 < a) :
    (x / a) % (8 : ℤ) / (2 : ℤ) = (x / (a * 2)) % (4 : ℤ) := by
  have h : x / a / 2 = x / (a * 2) := by rw [Int.ediv_ediv]; simp [show ¬ a < 0 by omega]
  rw [← h]; omega

/-- Nested Euclidean shift-mask collapse (`Int.ediv_ediv`): `(x / a) % 8 / 4 = (x / (a * 4)) % 2` for `0 < a`. -/
theorem int_ediv_emod_8_4 (x a : ℤ) (ha : 0 < a) :
    (x / a) % (8 : ℤ) / (4 : ℤ) = (x / (a * 4)) % (2 : ℤ) := by
  have h : x / a / 4 = x / (a * 4) := by rw [Int.ediv_ediv]; simp [show ¬ a < 0 by omega]
  rw [← h]; omega

/-- Nested Euclidean shift-mask collapse (`Int.ediv_ediv`): `(x / a) % 4 / 2 = (x / (a * 2)) % 2` for `0 < a`. -/
theorem int_ediv_emod_4_2 (x a : ℤ) (ha : 0 < a) :
    (x / a) % (4 : ℤ) / (2 : ℤ) = (x / (a * 2)) % (2 : ℤ) := by
  have h : x / a / 2 = x / (a * 2) := by rw [Int.ediv_ediv]; simp [show ¬ a < 0 by omega]
  rw [← h]; omega

/-- Unconditional modular shift-mask collapse: `(y % 8) / 2 = (y / 2) % 4`. -/
theorem int_emod_8_ediv_2 (y : ℤ) : y % (8 : ℤ) / (2 : ℤ) = (y / (2 : ℤ)) % (4 : ℤ) := by omega

/-- Unconditional modular shift-mask collapse: `(y % 8) / 4 = (y / 4) % 2`. -/
theorem int_emod_8_ediv_4 (y : ℤ) : y % (8 : ℤ) / (4 : ℤ) = (y / (4 : ℤ)) % (2 : ℤ) := by omega

/-- Unconditional modular shift-mask collapse: `(y % 4) / 2 = (y / 2) % 2`. -/
theorem int_emod_4_ediv_2 (y : ℤ) : y % (4 : ℤ) / (2 : ℤ) = (y / (2 : ℤ)) % (2 : ℤ) := by omega

/-- Remainder divided by its own positive modulus is zero: `(x % m) / m = 0`. -/
theorem int_emod_ediv_self (x m : ℤ) (hm : 0 < m) : (x % m) / m = 0 :=
  Int.ediv_eq_zero_of_lt (Int.emod_nonneg x (by omega)) (Int.emod_lt_of_pos x hm)

/-- Euclidean scaling of modular division: `((x / a + k) % m) / c = (b + x / ac) % d`
when `0 < a, 0 < c, 0 < d`, `k = b * c`, `m = d * c`, `ac = a * c`
(`Int.ediv_ediv`, `Int.add_mul_ediv_right`, `Int.ediv_add_emod`). -/
theorem int_ediv_add_mul_emod_mul_ediv {x a b c d k m ac : ℤ}
    (ha : 0 < a) (hc : 0 < c) (_hd : 0 < d)
    (hk : k = b * c) (hm : m = d * c) (hac : ac = a * c) :
    ((x / a + k) % m) / c = (b + x / ac) % d := by
  subst hk; subst hm; subst hac
  have hc0 : c ≠ 0 := by omega
  have h1 : x / a / c = x / (a * c) := by
    rw [Int.ediv_ediv]; simp [show ¬ a < 0 by omega]
  have hy : (x / a + b * c) / c = b + x / (a * c) := by
    rw [Int.add_mul_ediv_right _ _ hc0, h1, Int.add_comm]
  have hk2 : (x / a + b * c) / (d * c) = (b + x / (a * c)) / d := by
    have h : (x / a + b * c) / c / d = (x / a + b * c) / (c * d) := by
      rw [Int.ediv_ediv]; simp [show ¬ c < 0 by omega]
    rw [Int.mul_comm d c, ← h, hy]
  have hrem : (x / a + b * c) % (d * c) = (x / a + b * c) + (-(d * ((b + x / (a * c)) / d))) * c := by
    have hdiv := Int.emod_add_mul_ediv (x / a + b * c) (d * c)
    rw [hk2] at hdiv
    linarith
  rw [hrem, Int.add_mul_ediv_right _ _ hc0, hy]
  have hdiv2 := Int.emod_add_mul_ediv (b + x / (a * c)) d
  linarith

/-- Congruence form of `int_ediv_add_mul_emod_mul_ediv`: peels the outer Euclidean scaling directly to `x = y`. -/
theorem int_ediv_add_mul_emod_mul_ediv_congr {x y a b c d k m ac : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hk : k = b * c) (hm : m = d * c) (hac : ac = a * c)
    (hxy : x = y) :
    ((x / a + k) % m) / c = (b + y / ac) % d := by
  rw [hxy]; exact int_ediv_add_mul_emod_mul_ediv ha hc hd hk hm hac

/-- If `x % m1 = x` (so `0 ≤ x < m1` when `0 < m1`), `m1 ≤ m2`, and `0 < d`, then
`(x % m1) / d = (x / d) % m2` (`Int.emod_nonneg`, `Int.emod_lt_of_pos`, `Int.ediv_le_self`, `Int.emod_eq_of_lt`). -/
theorem int_emod_ediv_eq_ediv_emod_of_le {x d m1 m2 : ℤ}
    (hm1 : 0 < m1) (hm12 : m1 ≤ m2) (hd : 0 < d) (h : x % m1 = x) :
    (x % m1) / d = (x / d) % m2 := by
  have hx0 : 0 ≤ x := by rw [← h]; exact Int.emod_nonneg x (by omega)
  have hxm : x < m1 := by rw [← h]; exact Int.emod_lt_of_pos x hm1
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hqm : x / d < m2 := lt_of_le_of_lt (Int.ediv_le_self d hx0) (lt_of_lt_of_le hxm hm12)
  rw [h, Int.emod_eq_of_lt hq0 hqm]

/-- For `0 ≤ x < 2^31`, `toSigned .w64 (toSigned .w32 ((1 - x) % 2^32) % 2^64) ≤ 1`. -/
theorem toSigned_w64_w32_one_sub_le_one {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2147483648) :
    toSigned .w64 (toSigned .w32 ((1 - x) % 4294967296) % 18446744073709551616) ≤ 1 := by
  rw [toSigned_w32_emod_of_bounds (by omega) (by omega),
      toSigned_w64_emod_of_bounds (by omega) (by omega)]
  omega

/-- For `0 ≤ x < 2^31`, `(2 - toSigned .w32 ((1 - x) % 2^32)) % 2^64 = (x + 1) % 2^64`. -/
theorem two_sub_toSigned_w32_one_sub_emod {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2147483648) :
    (2 - toSigned .w32 ((1 - x) % 4294967296)) % 18446744073709551616 =
      (x + 1) % 18446744073709551616 := by
  rw [toSigned_w32_emod_of_bounds (by omega) (by omega)]
  congr 1; ring

/-- Extract `x < 2^31` from `x < 2^32` and `0 ≤ (x - 2^32) + if 2^31 ≤ x then 0 else 2^32`. -/
theorem int_lt_half32_of_sub_add_ite_nonneg {x : ℤ} (hx : x < 4294967296)
    (h : 0 ≤ (x - 4294967296) + if 2147483648 ≤ x then 0 else 4294967296) :
    x < 2147483648 := by
  split_ifs at h <;> omega

/-- Extract `x < u` from `x < 2^31` and `(x - 2^32) + (if 2^31 ≤ x then 0 else 2^32) < u`. -/
theorem int_lt_of_sub_add_ite_lt {x u : ℤ} (hx : x < 2147483648)
    (h : (x - 4294967296) + (if 2147483648 ≤ x then 0 else 4294967296) < u) :
    x < u := by
  rw [if_neg (by omega)] at h; omega

/-- Helper: `0 ≤ (a % m) / d` when `0 < m` and `0 < d`. -/
theorem int_emod_ediv_nonneg_pos {a m d : ℤ} (hm : 0 < m) (hd : 0 < d) :
    0 ≤ (a % m) / d :=
  Int.ediv_nonneg (Int.emod_nonneg a (by omega)) (by omega)

/-- Helper: `(a % m) / d < bound` when `0 < m`, `0 < d`, and `m ≤ bound * d`. -/
theorem int_emod_ediv_lt_of_mul {a m d bound : ℤ} (hm : 0 < m) (hd : 0 < d) (hle : m ≤ bound * d) :
    (a % m) / d < bound :=
  Int.ediv_lt_of_lt_mul hd (lt_of_lt_of_le (Int.emod_lt_of_pos a hm) hle)

/-- Strip a redundant `% 2^w` wrapper inside `BitVec.ofNat w (x % 2^w).toNat` for non-negative `x`.
Law: `Nat.mod_mod`, `Int.ofNat_emod`. -/
theorem int_bv_ofNat_emod {w : Nat} {x m : ℤ}
    (hx : 0 ≤ x) (hm : m = ((2 ^ w : Nat) : ℤ)) :
    BitVec.ofNat w (x % m).toNat = BitVec.ofNat w x.toNat := by
  subst hm
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have h : (x % ((2 ^ w : Nat) : ℤ)).toNat = x.toNat % 2 ^ w := by
    have hmpos : (0 : ℤ) < ((2 ^ w : Nat) : ℤ) := by exact_mod_cast Nat.two_pow_pos w
    have hrem0 : 0 ≤ x % ((2 ^ w : Nat) : ℤ) := Int.emod_nonneg x (by omega)
    exact_mod_cast (by
      rw [Int.toNat_of_nonneg hrem0, Int.natCast_emod, Int.toNat_of_nonneg hx] :
      (((x % ((2 ^ w : Nat) : ℤ)).toNat : Nat) : ℤ) = ((x.toNat % 2 ^ w : Nat) : ℤ))
  rw [h, Nat.mod_mod]

/-- Truncating a non-negative integer modulo `2^k` before taking its low `w` bits (`w ≤ k`) is
redundant (`Nat.pow_dvd_pow`, `Nat.mod_mod_of_dvd`). -/
theorem int_bv_ofNat_emod_of_le {w k : Nat} {x m : ℤ}
    (hwk : w ≤ k) (hx : 0 ≤ x) (hm : m = ((2 ^ k : Nat) : ℤ)) :
    BitVec.ofNat w (x % m).toNat = BitVec.ofNat w x.toNat := by
  subst hm
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have h : (x % ((2 ^ k : Nat) : ℤ)).toNat = x.toNat % 2 ^ k := by
    have hmpos : (0 : ℤ) < ((2 ^ k : Nat) : ℤ) := by exact_mod_cast Nat.two_pow_pos k
    have hrem0 : 0 ≤ x % ((2 ^ k : Nat) : ℤ) := Int.emod_nonneg x (by omega)
    exact_mod_cast (by
      rw [Int.toNat_of_nonneg hrem0, Int.natCast_emod, Int.toNat_of_nonneg hx] :
      (((x % ((2 ^ k : Nat) : ℤ)).toNat : Nat) : ℤ) = ((x.toNat % 2 ^ k : Nat) : ℤ))
  rw [h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hwk)]

/-- Bitwise OR of zero with a `w`-bit unsigned integer in `[0, 2^w)` is itself (`BitVec.zero_or`). -/
theorem int_bv_or_zero_left {w : Nat} {mw b : ℤ}
    (hmw : mw = ((2 ^ w : Nat) : ℤ)) (hb0 : 0 ≤ b) (hb1 : b < mw) :
    ((BitVec.ofNat w (0 : ℤ).toNat ||| BitVec.ofNat w b.toNat).toNat : ℤ) = b := by
  subst hmw
  have hbn : b.toNat < 2 ^ w := by
    exact_mod_cast (by rwa [Int.toNat_of_nonneg hb0] : (b.toNat : ℤ) < ((2 ^ w : Nat) : ℤ))
  simp only [Int.toNat_zero, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or,
    Nat.mod_eq_of_lt hbn, Int.toNat_of_nonneg hb0]

/-- Bitwise OR of a `w`-bit unsigned integer in `[0, 2^w)` with zero is itself (`BitVec.or_zero`). -/
theorem int_bv_or_zero_right {w : Nat} {mw a : ℤ}
    (hmw : mw = ((2 ^ w : Nat) : ℤ)) (ha0 : 0 ≤ a) (ha1 : a < mw) :
    ((BitVec.ofNat w a.toNat ||| BitVec.ofNat w (0 : ℤ).toNat).toNat : ℤ) = a := by
  rw [BitVec.or_comm, int_bv_or_zero_left hmw ha0 ha1]

/-- Bitwise OR of two disjoint `w`-bit unsigned integers (`a % 2^k = 0` and `0 ≤ b < 2^k`)
equals their sum (`Nat.testBit_or`, `Nat.testBit_two_pow_mul_add`, `Nat.eq_of_testBit_eq`). -/
theorem int_bv_or_eq_add_of_pow2_disjoint {w k : Nat} {mw mk a b : ℤ}
    (hkw : k ≤ w)
    (hmw : mw = ((2 ^ w : Nat) : ℤ))
    (hmk : mk = ((2 ^ k : Nat) : ℤ))
    (ha0 : 0 ≤ a) (ha1 : a < mw)
    (hb0 : 0 ≤ b) (hb1 : b < mk)
    (hmod : a % mk = 0) :
    ((BitVec.ofNat w a.toNat ||| BitVec.ofNat w b.toNat).toNat : ℤ) = a + b := by
  subst hmw; subst hmk
  have han : a.toNat < 2 ^ w := by
    exact_mod_cast (by rwa [Int.toNat_of_nonneg ha0] : (a.toNat : ℤ) < ((2 ^ w : Nat) : ℤ))
  have hbn : b.toNat < 2 ^ k := by
    exact_mod_cast (by rwa [Int.toNat_of_nonneg hb0] : (b.toNat : ℤ) < ((2 ^ k : Nat) : ℤ))
  have hbw : b.toNat < 2 ^ w := lt_of_lt_of_le hbn (Nat.pow_le_pow_right (by decide) hkw)
  have hdvd : 2 ^ k ∣ a.toNat := by
    apply Nat.dvd_of_mod_eq_zero
    exact_mod_cast (by rwa [Int.natCast_emod, Int.toNat_of_nonneg ha0] : ((a.toNat % 2 ^ k : Nat) : ℤ) = 0)
  rcases hdvd with ⟨q, hq⟩
  have hand : (a.toNat &&& b.toNat) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < k
    · have ha_bit : a.toNat.testBit i = false := by
        rw [hq, ← Nat.add_zero (2 ^ k * q), Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos k)]
        simp [hi]
      simp [ha_bit]
    · have hb_bit : b.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hbn (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      simp [hb_bit]
  have hor := (nat_add_eq_or_of_and_eq_zero a.toNat b.toNat hand).symm
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbw,
    hor, Nat.cast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]

/-- Symmetric form of `int_bv_or_eq_add_of_pow2_disjoint` (`a` in low `k` bits, `b` a multiple of `2^k`). -/
theorem int_bv_or_eq_add_of_pow2_disjoint_comm {w k : Nat} {mw mk a b : ℤ}
    (hkw : k ≤ w)
    (hmw : mw = ((2 ^ w : Nat) : ℤ))
    (hmk : mk = ((2 ^ k : Nat) : ℤ))
    (ha0 : 0 ≤ a) (ha1 : a < mk)
    (hb0 : 0 ≤ b) (hb1 : b < mw)
    (hmod : b % mk = 0) :
    ((BitVec.ofNat w a.toNat ||| BitVec.ofNat w b.toNat).toNat : ℤ) = a + b := by
  rw [BitVec.or_comm, int_bv_or_eq_add_of_pow2_disjoint hkw hmw hmk hb0 hb1 ha0 ha1 hmod]
  ring

/-- `Rules.prefixSum` (`j < D` masked form for `ExtReal ℝ` maxima with `D ≤ h`). -/
theorem finset_sup_Ico_ite_lt_le {l h D : ℤ} (hDh : D ≤ h) (f : ℤ → ExtReal ℝ) :
    (Finset.Ico l h).sup (fun j => if j < D then f j else (⊥ : ExtReal ℝ)) =
      (Finset.Ico l D).sup f := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    by_cases hlt : j < D
    · simp only [hlt, ↓reduceIte]
      apply Finset.le_sup (f := f)
      simp only [Finset.mem_Ico] at hj ⊢
      exact ⟨hj.1, hlt⟩
    · simp [hlt]
  · apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hmem : j ∈ Finset.Ico l h := Finset.mem_Ico.mpr ⟨hj.1, lt_of_lt_of_le hj.2 hDh⟩
    have hle := Finset.le_sup (f := fun j => if j < D then f j else (⊥ : ExtReal ℝ)) hmem
    simpa [hj.2] using hle

/-- Bitvector XOR preserves power-of-two upper bounds (`a < 2^k ∧ b < 2^k → a ^^^ b < 2^k`). -/
theorem int_bitvec_xor_lt_pow2_lit {w k : Nat} {pK : ℤ} {a b : BitVec w}
    (hpK : pK = (2 : ℤ) ^ k)
    (ha : (a.toNat : ℤ) < pK) (hb : (b.toNat : ℤ) < pK) :
    ((a ^^^ b).toNat : ℤ) < pK := by
  rw [hpK] at ha hb ⊢
  have ha' : a.toNat < 2 ^ k := by exact_mod_cast ha
  have hb' : b.toNat < 2 ^ k := by exact_mod_cast hb
  have h : (a ^^^ b).toNat < 2 ^ k := by
    rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow ha' hb'
  exact_mod_cast h

/-- Low-bit swizzle XOR cancellation under power-of-two division:
if `a < 2^k`, then `(a ^^^ b) / 2^k = b / 2^k`. -/
theorem int_bitvec_xor_div_pow2_lit {w k : Nat} {pK : ℤ} {a b : BitVec w}
    (hpK : pK = (2 : ℤ) ^ k)
    (ha : (a.toNat : ℤ) < pK) :
    (((a ^^^ b).toNat : ℤ) / pK) = ((b.toNat : ℤ) / pK) := by
  rw [hpK] at ha ⊢
  have ha' : a.toNat < 2 ^ k := by exact_mod_cast ha
  have hNat : (a ^^^ b).toNat / 2 ^ k = b.toNat / 2 ^ k := by
    rw [BitVec.toNat_xor]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor]
    have h0 : a.toNat.testBit (k + i) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by omega) (Nat.le_add_right k i)))
    rw [h0, Bool.false_xor]
  exact_mod_cast hNat

/-- Integer-bounded form of `int_bitvec_xor_lt_pow2_lit` for `BitVec.ofNat w x.toNat ^^^ BitVec.ofNat w y.toNat`. -/
theorem int_bitvec_ofNat_xor_lt_pow2_lit {w k : Nat} {pK x y : ℤ}
    (hpK : pK = (2 : ℤ) ^ k) (hkw : k ≤ w)
    (hx0 : 0 ≤ x) (hx1 : x < pK) (hy0 : 0 ≤ y) (hy1 : y < pK) :
    ((BitVec.ofNat w x.toNat ^^^ BitVec.ofNat w y.toNat).toNat : ℤ) < pK := by
  have hle : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ w := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hkw
  have hxlt : x.toNat < 2 ^ w := by
    have h1 : (x.toNat : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hx0, Nat.cast_pow, Nat.cast_ofNat]
      omega
    exact_mod_cast h1
  have hylt : y.toNat < 2 ^ w := by
    have h1 : (y.toNat : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hy0, Nat.cast_pow, Nat.cast_ofNat]
      omega
    exact_mod_cast h1
  have ha : ((BitVec.ofNat w x.toNat).toNat : ℤ) < pK := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxlt, Int.toNat_of_nonneg hx0]
    exact hx1
  have hb : ((BitVec.ofNat w y.toNat).toNat : ℤ) < pK := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hylt, Int.toNat_of_nonneg hy0]
    exact hy1
  exact int_bitvec_xor_lt_pow2_lit hpK ha hb

/-- Integer-bounded form of `int_bitvec_xor_div_pow2_lit`:
if `0 ≤ x < 2^k` and `0 ≤ y < 2^w` (`k ≤ w`), then `(ofNat w x.toNat ^^^ ofNat w y.toNat) / 2^k = y / 2^k`. -/
theorem int_bitvec_ofNat_xor_div_pow2_lit {w k : Nat} {pK pW x y : ℤ}
    (hpK : pK = (2 : ℤ) ^ k) (hpW : pW = (2 : ℤ) ^ w) (hkw : k ≤ w)
    (hx0 : 0 ≤ x) (hx1 : x < pK) (hy0 : 0 ≤ y) (hy1 : y < pW) :
    (((BitVec.ofNat w x.toNat ^^^ BitVec.ofNat w y.toNat).toNat : ℤ) / pK) = y / pK := by
  have hle : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ w := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hkw
  have hxlt : x.toNat < 2 ^ w := by
    have h1 : (x.toNat : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hx0, Nat.cast_pow, Nat.cast_ofNat]
      omega
    exact_mod_cast h1
  have hylt : y.toNat < 2 ^ w := by
    have h1 : (y.toNat : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hy0, Nat.cast_pow, Nat.cast_ofNat]
      omega
    exact_mod_cast h1
  have ha : ((BitVec.ofNat w x.toNat).toNat : ℤ) < pK := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxlt, Int.toNat_of_nonneg hx0]
    exact hx1
  rw [int_bitvec_xor_div_pow2_lit hpK ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hylt,
      Int.toNat_of_nonneg hy0]

/-- Redundant `⊥`-guard elimination around `extExp`: `(if x = ⊥ then 0 else extExp x) = extExp x`. -/
theorem ite_eq_bot_zero_extExp (x : ExtReal ℝ) :
    (if x = (⊥ : ExtReal ℝ) then (((0 : ℤ)) : ℝ) else extExp x) = extExp x := by
  by_cases h : x = ⊥
  · simp [h]
  · simp [h]

/-- Redundant non-positive weight guard elimination: `0 ≤ w → (if w ≤ 0 then 0 else w * v) = w * v`. -/
theorem ite_le_zero_mul_eq_of_nonneg {w v : ℝ} (hw : 0 ≤ w) :
    (if w ≤ (((0 : ℤ)) : ℝ) then (((0 : ℤ)) : ℝ) else w * v) = w * v := by
  by_cases h : w ≤ (((0 : ℤ)) : ℝ)
  · simp only [h, ↓reduceIte]
    have hw0 : w = 0 := le_antisymm (by simpa using h) hw
    simp [hw0]
  · simp only [h, ↓reduceIte]

/-- Pull a guarded `ExtReal` shift `M` out of `Real.log (∑ extExp (extSub (f j) (if M = ⊥ then 0 else M)))`. -/
theorem log_sum_extExp_extSub_ite_bot (s : Finset ℤ) (f : ℤ → ExtReal ℝ)
    (hf : ∀ j ∈ s, f j ≠ ⊤) (M : ExtReal ℝ) (hM : M ≠ ⊤) :
    Real.log (∑ j ∈ s, extExp (extSub (f j) (if M = ⊥ then SymValue.ofReal (((0 : ℤ)) : ℝ) else M))) =
      if M = ⊥ then Real.log (∑ j ∈ s, extExp (f j))
      else Real.log ((∑ j ∈ s, extExp (f j)) / extExp M) := by
  by_cases hbot : M = ⊥
  · simp only [hbot, ↓reduceIte, Int.cast_zero, extSub_ofReal_zero_right]
  · simp only [hbot, ↓reduceIte]
    rcases extReal_cases_ne_top hM with h | ⟨m, rfl⟩
    · exact absurd h hbot
    · congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [extExp_extSub_ofReal (hf j hj) m, extExp_ofReal]

/-- `0 : ℝ` (post-`Int.cast_zero`) form of `log_sum_extExp_extSub_ite_bot`. -/
theorem log_sum_extExp_extSub_ite_bot_zero (s : Finset ℤ) (f : ℤ → ExtReal ℝ)
    (hf : ∀ j ∈ s, f j ≠ ⊤) (M : ExtReal ℝ) (hM : M ≠ ⊤) :
    Real.log (∑ j ∈ s, extExp (extSub (f j) (if M = ⊥ then SymValue.ofReal (0 : ℝ) else M))) =
      if M = ⊥ then Real.log (∑ j ∈ s, extExp (f j))
      else Real.log ((∑ j ∈ s, extExp (f j)) / extExp M) := by
  simpa only [Int.cast_zero] using log_sum_extExp_extSub_ite_bot s f hf M hM

/-- Pull a common denominator out of a zero-guarded product `if p then 0 else a * (b / d)`. -/
theorem ite_zero_mul_div_eq_div (p : Prop) [Decidable p] (a b d : ℝ) :
    (if p then (0 : ℝ) else a * (b / d)) = (if p then (0 : ℝ) else a * b) / d := by
  by_cases hp : p <;> simp [hp, mul_div_assoc]

/-- Pull a common denominator out of a zero-guarded product `if p then 0 else (a / d) * b`. -/
theorem ite_zero_div_mul_eq_div (p : Prop) [Decidable p] (a b d : ℝ) :
    (if p then (0 : ℝ) else (a / d) * b) = (if p then (0 : ℝ) else a * b) / d := by
  by_cases hp : p <;> simp [hp, div_mul_eq_mul_div]

/-- Unconditional softmax-weight zero-guard elimination inside a normalized sum over `extExp`:
`(∑ i ∈ s, if extExp (f i) / S ≤ 0 then 0 else extExp (f i) * y i) / S = (∑ i ∈ s, extExp (f i) * y i) / S`. -/
theorem finset_sum_ite_extExp_div_le_zero_div {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ExtReal ℝ) (g : β → ExtReal ℝ) (y : α → ℝ) :
    (∑ i ∈ s, if extExp (f i) / (∑ j ∈ t, extExp (g j)) ≤ 0 then (0 : ℝ) else extExp (f i) * y i) /
      (∑ j ∈ t, extExp (g j)) =
      (∑ i ∈ s, extExp (f i) * y i) / (∑ j ∈ t, extExp (g j)) := by
  by_cases hden : (∑ j ∈ t, extExp (g j)) = 0
  · simp [hden]
  · have hden_pos : 0 < ∑ j ∈ t, extExp (g j) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => extExp_nonneg (g j)) (Ne.symm hden)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hle
    · have hfi : extExp (f i) ≤ 0 :=
        (div_nonpos_iff.mp hle).elim (fun h => absurd h.2 (not_le.mpr hden_pos)) (fun h => h.1)
      have hfi0 : extExp (f i) = 0 := le_antisymm hfi (extExp_nonneg (f i))
      simp [hfi0]
    · rfl

/-- Unconditional softmax-weight zero-guard elimination with additive accumulator over `extExp`:
`(if extExp x / S ≤ 0 then acc else (extExp x * y) / S + acc) = (extExp x * y) / S + acc`. -/
theorem ite_extExp_div_sum_le_zero_mul_add {α : Type*} (s : Finset α) (x : ExtReal ℝ)
    (g : α → ExtReal ℝ) (y acc : ℝ) :
    (if extExp x / (∑ j ∈ s, extExp (g j)) ≤ 0 then acc
      else (extExp x * y) / (∑ j ∈ s, extExp (g j)) + acc) =
      (extExp x * y) / (∑ j ∈ s, extExp (g j)) + acc := by
  by_cases hden : (∑ j ∈ s, extExp (g j)) = 0
  · simp [hden]
  · have hden_pos : 0 < ∑ j ∈ s, extExp (g j) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => extExp_nonneg (g j)) (Ne.symm hden)
    split_ifs with hle
    · have hx : extExp x ≤ 0 :=
        (div_nonpos_iff.mp hle).elim (fun h => absurd h.2 (not_le.mpr hden_pos)) (fun h => h.1)
      have hx0 : extExp x = 0 := le_antisymm hx (extExp_nonneg x)
      simp [hx0]
    · rfl

/-- Absorb the `k`-th normalized term into a prefix normalized sum over `Finset.Ico l k`. -/
theorem div_add_finset_sum_Ico_div {l k : ℤ} (hlk : l ≤ k) (f : ℤ → ℝ) (d : ℝ) :
    f k / d + (∑ j ∈ Finset.Ico l k, f j) / d = (∑ j ∈ Finset.Ico l (k + 1), f j) / d := by
  rw [← add_div, add_comm, ← finset_sum_Ico_consecutive_int hlk (by omega : k ≤ k + 1) f,
      finset_sum_Ico_single_eq (rfl : k + 1 = k + 1)]

/-- Contiguous bit-slice mask on 32-bit unsigned integers:
`((ofNat 32 a.toNat) &&& (ofNat 32 (2^hi - 2^lo))).toNat = ((a % 2^hi) / 2^lo) * 2^lo`
for `0 ≤ a` and `lo ≤ hi ≤ 32`. -/
private theorem nat_and_pow2_range (n lo hi : Nat) (hle : lo ≤ hi) :
    n &&& (2 ^ hi - 2 ^ lo) = ((n % 2 ^ hi) / 2 ^ lo) * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow]
  by_cases hlo : i < lo
  · have hmask : (2 ^ hi - 2 ^ lo).testBit i = false := by
      have hdiv : (2 ^ hi - 2 ^ lo) = 2 ^ lo * (2 ^ (hi - lo) - 1) := by
        rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le hle]
      rw [hdiv, Nat.testBit_two_pow_mul]
      simp [hlo]
    simp [hlo, hmask]
  · have hle_i : lo ≤ i := Nat.not_lt.mp hlo
    rw [show (decide (lo ≤ i)) = true by simp [hle_i]]
    simp only [Bool.true_and, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    rw [Nat.sub_add_cancel hle_i]
    have hmask : (2 ^ hi - 2 ^ lo).testBit i = decide (i < hi) := by
      have hdiv : (2 ^ hi - 2 ^ lo) = 2 ^ lo * (2 ^ (hi - lo) - 1) := by
        rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le hle]
      rw [hdiv, Nat.testBit_two_pow_mul]
      simp only [hle_i, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
      have : (i - lo < hi - lo) ↔ (i < hi) := by omega
      simp [this]
    rw [hmask, Bool.and_comm]

theorem bitvec32_and_mask_112 {a : ℤ} (ha : 0 ≤ a) :
    (((BitVec.ofNat 32 a.toNat &&& BitVec.ofNat 32 112).toNat : ℤ)) = ((a % 128) / 16) * 16 := by
  have h1 : (BitVec.ofNat 32 a.toNat &&& BitVec.ofNat 32 112).toNat = (a.toNat % 2 ^ 32) &&& (2 ^ 7 - 2 ^ 4) := by
    simp [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [h1, nat_and_pow2_range _ 4 7 (by omega)]
  have hmod : (a.toNat % 2 ^ 32) % 2 ^ 7 = a.toNat % 128 := by
    have hdvd : (128 : Nat) ∣ 2 ^ 32 := by decide
    exact Nat.mod_mod_of_dvd a.toNat hdvd
  rw [hmod]
  omega

theorem bitvec32_and_mask_240 {a : ℤ} (ha : 0 ≤ a) :
    (((BitVec.ofNat 32 a.toNat &&& BitVec.ofNat 32 240).toNat : ℤ)) = ((a % 256) / 16) * 16 := by
  have h1 : (BitVec.ofNat 32 a.toNat &&& BitVec.ofNat 32 240).toNat = (a.toNat % 2 ^ 32) &&& (2 ^ 8 - 2 ^ 4) := by
    simp [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [h1, nat_and_pow2_range _ 4 8 (by omega)]
  have hmod : (a.toNat % 2 ^ 32) % 2 ^ 8 = a.toNat % 256 := by
    have hdvd : (256 : Nat) ∣ 2 ^ 32 := by decide
    exact Nat.mod_mod_of_dvd a.toNat hdvd
  rw [hmod]
  omega

private theorem nat_swizzle4_bit (x k : Nat) (hk : k < 4) :
    let y := ((x % 256) / 16) ^^^ x
    ((y / 2 ^ k) + (y / 2 ^ (k + 4))) % 2 = (x / 2 ^ k) % 2 := by
  intro y
  have hbit : ∀ n j, (n / 2 ^ j) % 2 = if n.testBit j then 1 else 0 := by
    intro n j
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h0 | h1
    · simp [h0]
    · simp [h1]
  have h1 : y.testBit k = (((x % 256) / 16).testBit k ^^ x.testBit k) := Nat.testBit_xor _ _ k
  have h2 : y.testBit (k + 4) = x.testBit (k + 4) := by
    rw [Nat.testBit_xor]
    have hlt : ((x % 256) / 16) < 2 ^ (k + 4) := by
      have : (x % 256) / 16 < 16 := by omega
      have : 16 ≤ 2 ^ (k + 4) := by
        have h4 : 4 ≤ k + 4 := by omega
        exact Nat.pow_le_pow_right (by omega : 0 < 2) h4
      omega
    rw [Nat.testBit_lt_two_pow hlt, Bool.false_xor]
  have h3 : ((x % 256) / 16).testBit k = x.testBit (k + 4) := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_div_two_pow,
        show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    have hk8 : k + 4 < 8 := by omega
    simp [hk8]
  have h00 : (y / 2 ^ k) % 2 = if (x.testBit (k + 4) ^^ x.testBit k) then 1 else 0 := by
    rw [hbit, h1, h3]
  have h01 : (y / 2 ^ (k + 4)) % 2 = if x.testBit (k + 4) then 1 else 0 := by
    rw [hbit, h2]
  have h02 : (x / 2 ^ k) % 2 = if x.testBit k then 1 else 0 := hbit x k
  have hadd : ((y / 2 ^ k) + (y / 2 ^ (k + 4))) % 2 = ((y / 2 ^ k) % 2 + (y / 2 ^ (k + 4)) % 2) % 2 := by
    omega
  rw [hadd, h00, h01, h02]
  cases x.testBit (k + 4) <;> cases x.testBit k <;> rfl

/-- 4-bit row-XOR-column swizzle preserves quotient by 16 (`(swizzle4 x) / 16 = x / 16`). -/
theorem bitvec32_xor_swizzle4_ediv16 {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    (((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ) / 16) = x / 16 :=
  int_bitvec_ofNat_xor_div_pow2_lit (w := 32) (k := 4) rfl rfl (by omega)
    (by omega) (by omega) hx0 hx1

private theorem bitvec32_xor_swizzle4_eq_nat {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    (((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ)) =
      ((((x.toNat % 256) / 16) ^^^ x.toNat : Nat) : ℤ) := by
  have hlt1 : (x.toNat % 256) / 16 < 2 ^ 32 := by omega
  have hlt2 : x.toNat < 2 ^ 32 := by omega
  have heq1 : ((x % 256) / 16).toNat = (x.toNat % 256) / 16 := by omega
  rw [heq1]
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]

/-- 4-bit row-XOR-column swizzle unswizzles bits 0..3 via `(y / 2^k + y / 2^(k+4)) % 2 = (x / 2^k) % 2`. -/
theorem bitvec32_xor_swizzle4_bit0 {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    let y : ℤ := ((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ)
    (y + y / 16) % 2 = x % 2 := by
  intro y
  have hy : y = ((((x.toNat % 256) / 16) ^^^ x.toNat : Nat) : ℤ) := bitvec32_xor_swizzle4_eq_nat hx0 hx1
  rw [hy]
  have hnat := nat_swizzle4_bit x.toNat 0 (by omega)
  dsimp only at hnat
  norm_num at hnat
  have hcast : ((((x.toNat % 256 / 16 ^^^ x.toNat : Nat) : ℤ) + ((x.toNat % 256 / 16 ^^^ x.toNat : Nat) : ℤ) / 16) % 2) =
      (((x.toNat % 256 / 16 ^^^ x.toNat) + (x.toNat % 256 / 16 ^^^ x.toNat) / 16) % 2 : Nat) := by omega
  rw [hcast, hnat]
  omega

theorem bitvec32_xor_swizzle4_bit1 {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    let y : ℤ := ((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ)
    (y / 32 + y / 2) % 2 = (x / 2) % 2 := by
  intro y
  have hy : y = ((((x.toNat % 256) / 16) ^^^ x.toNat : Nat) : ℤ) := bitvec32_xor_swizzle4_eq_nat hx0 hx1
  rw [hy]
  have hnat := nat_swizzle4_bit x.toNat 1 (by omega)
  dsimp only at hnat
  norm_num at hnat
  have hcast : ((((x.toNat % 256 / 16 ^^^ x.toNat : Nat) : ℤ) / 32 + ((x.toNat % 256 / 16 ^^^ x.toNat : Nat) : ℤ) / 2) % 2) =
      (((x.toNat % 256 / 16 ^^^ x.toNat) / 2 + (x.toNat % 256 / 16 ^^^ x.toNat) / 32) % 2 : Nat) := by omega
  rw [hcast, hnat]
  omega

theorem bitvec32_xor_swizzle4_bit2 {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    let y : ℤ := ((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ)
    (y / 64 + y / 4) % 2 = (x / 4) % 2 := by
  intro y
  have hy : y = ((((x.toNat % 256) / 16) ^^^ x.toNat : Nat) : ℤ) := bitvec32_xor_swizzle4_eq_nat hx0 hx1
  rw [hy]
  have hnat := nat_swizzle4_bit x.toNat 2 (by omega)
  dsimp only at hnat
  norm_num at hnat
  have hcast : ((((x.toNat % 256 / 16 ^^^ x.toNat : Nat) : ℤ) / 64 + ((x.toNat % 256 / 16 ^^^ x.toNat : Nat) : ℤ) / 4) % 2) =
      (((x.toNat % 256 / 16 ^^^ x.toNat) / 4 + (x.toNat % 256 / 16 ^^^ x.toNat) / 64) % 2 : Nat) := by omega
  rw [hcast, hnat]
  omega

theorem bitvec32_xor_swizzle4_bit3 {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    let y : ℤ := ((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ)
    (y / 8 + y / 128) % 2 = (x / 8) % 2 := by
  intro y
  have hy : y = ((((x.toNat % 256) / 16) ^^^ x.toNat : Nat) : ℤ) := bitvec32_xor_swizzle4_eq_nat hx0 hx1
  rw [hy]
  have hnat := nat_swizzle4_bit x.toNat 3 (by omega)
  dsimp only at hnat
  norm_num at hnat
  have hcast : ((((x.toNat % 256 / 16 ^^^ x.toNat : Nat) : ℤ) / 8 + ((x.toNat % 256 / 16 ^^^ x.toNat : Nat) : ℤ) / 128) % 2) =
      (((x.toNat % 256 / 16 ^^^ x.toNat) / 8 + (x.toNat % 256 / 16 ^^^ x.toNat) / 128) % 2 : Nat) := by omega
  rw [hcast, hnat]
  omega

theorem bitvec32_xor_swizzle4_bit1_comm {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    let y : ℤ := ((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ)
    (y / 2 + y / 32) % 2 = (x / 2) % 2 := by
  simpa [add_comm] using bitvec32_xor_swizzle4_bit1 hx0 hx1

theorem bitvec32_xor_swizzle4_bit2_comm {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    let y : ℤ := ((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ)
    (y / 4 + y / 64) % 2 = (x / 4) % 2 := by
  simpa [add_comm] using bitvec32_xor_swizzle4_bit2 hx0 hx1

theorem bitvec32_xor_swizzle4_bit3_comm {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 4294967296) :
    let y : ℤ := ((BitVec.ofNat 32 ((x % 256) / 16).toNat ^^^ BitVec.ofNat 32 x.toNat).toNat : ℤ)
    (y / 128 + y / 8) % 2 = (x / 8) % 2 := by
  simpa [add_comm] using bitvec32_xor_swizzle4_bit3 hx0 hx1

/-- Unconditional 32-bit modulo forms of bit-slice masks and 4-bit row-XOR-col swizzle identities
(zero side conditions, so rewriting never invokes `omega` on deep subterms). -/
theorem bitvec32_and_mask_112_emod (a : ℤ) :
    (((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 112).toNat : ℤ)) =
      (((a % 4294967296) % 128) / 16) * 16 :=
  bitvec32_and_mask_112 (Int.emod_nonneg a (by decide))

/-- Recombine high 128-stride bits and mid `[4..6]` bits into a 16-aligned quotient:
`(a / 128) * 128 + ((a % 128) / 16) * 16 = (a / 16) * 16`. -/
theorem int_ediv128_mul128_add_emod128_ediv16_mul16 (a : ℤ) :
    (a / 128) * 128 + ((a % 128) / 16) * 16 = (a / 16) * 16 := by
  omega

theorem int_mul16_ediv16 (a : ℤ) : (a * 16) / 16 = a := by
  omega

theorem int_emod256_ediv16_emod32 (a : ℤ) : ((a % 256) / 16) % 4294967296 = (a % 256) / 16 := by
  omega

theorem int_emod256_ediv16_nonneg (a : ℤ) : (0 : ℤ) ≤ (a % 256) / 16 := by
  omega

theorem int_emod256_ediv16_lt_65536 (a : ℤ) : (a % 256) / 16 < 65536 := by
  omega

theorem bitvec32_and_mask_240_emod (a : ℤ) :
    (((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ)) =
      (((a % 4294967296) % 256) / 16) * 16 :=
  bitvec32_and_mask_240 (Int.emod_nonneg a (by decide))

private theorem bitvec32_swizzle4_arg_eq (a : ℤ) :
    (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296)) =
      ((a % 4294967296) % 256) / 16 := by
  rw [bitvec32_and_mask_240_emod]
  have h0 : 0 ≤ (a % 4294967296) % 256 := Int.emod_nonneg _ (by decide)
  have h1 : (a % 4294967296) % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem bitvec32_xor_swizzle4_ediv16_emod (a : ℤ) :
    (((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ) / 16) =
      (a % 4294967296) / 16 := by
  rw [bitvec32_swizzle4_arg_eq]
  exact bitvec32_xor_swizzle4_ediv16 (Int.emod_nonneg a (by decide)) (Int.emod_lt_of_pos a (by decide))

theorem bitvec32_xor_swizzle4_bit0_emod (a : ℤ) :
    let y : ℤ := ((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ)
    (y + y / 16) % 2 = a % 2 := by
  intro y
  have hy : y = ((BitVec.ofNat 32 (((a % 4294967296) % 256) / 16).toNat ^^^ BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ) := by
    simp only [y, bitvec32_swizzle4_arg_eq]
  rw [hy, bitvec32_xor_swizzle4_bit0 (Int.emod_nonneg a (by decide)) (Int.emod_lt_of_pos a (by decide))]
  omega

theorem bitvec32_xor_swizzle4_bit1_emod (a : ℤ) :
    let y : ℤ := ((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ)
    (y / 32 + y / 2) % 2 = (a / 2) % 2 := by
  intro y
  have hy : y = ((BitVec.ofNat 32 (((a % 4294967296) % 256) / 16).toNat ^^^ BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ) := by
    simp only [y, bitvec32_swizzle4_arg_eq]
  rw [hy, bitvec32_xor_swizzle4_bit1 (Int.emod_nonneg a (by decide)) (Int.emod_lt_of_pos a (by decide))]
  omega

theorem bitvec32_xor_swizzle4_bit2_emod (a : ℤ) :
    let y : ℤ := ((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ)
    (y / 64 + y / 4) % 2 = (a / 4) % 2 := by
  intro y
  have hy : y = ((BitVec.ofNat 32 (((a % 4294967296) % 256) / 16).toNat ^^^ BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ) := by
    simp only [y, bitvec32_swizzle4_arg_eq]
  rw [hy, bitvec32_xor_swizzle4_bit2 (Int.emod_nonneg a (by decide)) (Int.emod_lt_of_pos a (by decide))]
  omega

theorem bitvec32_xor_swizzle4_bit3_emod (a : ℤ) :
    let y : ℤ := ((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ)
    (y / 8 + y / 128) % 2 = (a / 8) % 2 := by
  intro y
  have hy : y = ((BitVec.ofNat 32 (((a % 4294967296) % 256) / 16).toNat ^^^ BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ) := by
    simp only [y, bitvec32_swizzle4_arg_eq]
  rw [hy, bitvec32_xor_swizzle4_bit3 (Int.emod_nonneg a (by decide)) (Int.emod_lt_of_pos a (by decide))]
  omega

theorem bitvec32_xor_swizzle4_bit1_emod_comm (a : ℤ) :
    let y : ℤ := ((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ)
    (y / 2 + y / 32) % 2 = (a / 2) % 2 := by
  simpa [add_comm] using bitvec32_xor_swizzle4_bit1_emod a

theorem bitvec32_xor_swizzle4_bit2_emod_comm (a : ℤ) :
    let y : ℤ := ((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ)
    (y / 4 + y / 64) % 2 = (a / 4) % 2 := by
  simpa [add_comm] using bitvec32_xor_swizzle4_bit2_emod a

theorem bitvec32_xor_swizzle4_bit3_emod_comm (a : ℤ) :
    let y : ℤ := ((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ)
    (y / 128 + y / 8) % 2 = (a / 8) % 2 := by
  simpa [add_comm] using bitvec32_xor_swizzle4_bit3_emod a

/-- Unconditional 4-bit swizzle row-plus-col low-bit extraction (`((s/128)*128 + (s &&& 112) + r) / 2^k % 2`). -/
theorem int_swizzle_row_mod2 (s r : ℤ) :
    ((((s % 4294967296) / 128) * 128 + (((BitVec.ofNat 32 (s % 4294967296).toNat &&& BitVec.ofNat 32 112).toNat : ℤ))) + r) % 2 = r % 2 := by
  rw [bitvec32_and_mask_112_emod]; omega

theorem int_swizzle_row_div2_mod2 (s r : ℤ) :
    (((((s % 4294967296) / 128) * 128 + (((BitVec.ofNat 32 (s % 4294967296).toNat &&& BitVec.ofNat 32 112).toNat : ℤ))) + r) / 2) % 2 = (r / 2) % 2 := by
  rw [bitvec32_and_mask_112_emod]; omega

theorem int_swizzle_row_div4_mod2 (s r : ℤ) :
    (((((s % 4294967296) / 128) * 128 + (((BitVec.ofNat 32 (s % 4294967296).toNat &&& BitVec.ofNat 32 112).toNat : ℤ))) + r) / 4) % 2 = (r / 4) % 2 := by
  rw [bitvec32_and_mask_112_emod]; omega

theorem int_swizzle_row_div8_mod2 (s r : ℤ) :
    (((((s % 4294967296) / 128) * 128 + (((BitVec.ofNat 32 (s % 4294967296).toNat &&& BitVec.ofNat 32 112).toNat : ℤ))) + r) / 8) % 2 = (r / 8) % 2 := by
  rw [bitvec32_and_mask_112_emod]; omega

theorem int_swizzle_row_ediv16 (s r : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 16) :
    (((((s % 4294967296) / 128) * 128 + (((BitVec.ofNat 32 (s % 4294967296).toNat &&& BitVec.ofNat 32 112).toNat : ℤ))) + r) % 4294967296) / 16 =
      (s % 4294967296) / 16 := by
  rw [bitvec32_and_mask_112_emod]
  have h0 : 0 ≤ s % 4294967296 := Int.emod_nonneg s (by decide)
  have h1 : s % 4294967296 < 4294967296 := Int.emod_lt_of_pos s (by decide)
  omega

theorem bitvec32_xor_swizzle4_lt_65536 {a : ℤ} (ha0 : 0 ≤ a) (ha1 : a < 65536) :
    (((BitVec.ofNat 32 (((((BitVec.ofNat 32 (a % 4294967296).toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat) ^^^
        BitVec.ofNat 32 (a % 4294967296).toNat).toNat : ℤ)) < 65536 := by
  rw [bitvec32_swizzle4_arg_eq]
  exact int_bitvec_ofNat_xor_lt_pow2_lit (w := 32) (k := 16) (pK := 65536) rfl (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- For `0 ≤ a` and `0 < b`, Euclidean division satisfies `a / b ≤ a`. -/
theorem int_ediv_le_self {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : a / b ≤ a := by
  have h1 : 1 ≤ b := hb
  have hq : 0 ≤ a / b := Int.ediv_nonneg ha (le_of_lt hb)
  have hr : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  nlinarith

/-- For `0 ≤ a` and `0 < b`, ceiling division `(a + b - 1) / b` is at most `a`. -/
theorem int_ceildiv_le_self {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : (a + b - 1) / b ≤ a := by
  have h1 : 1 ≤ b := hb
  have hba : a + b - 1 < b * (a + 1) := by nlinarith
  have hlt : (a + b - 1) / b < a + 1 := (Int.ediv_lt_iff_lt_mul hb).mpr (by linarith)
  omega

/-- For `0 ≤ a` and `0 < b`, ceiling division `(a + b - 1) / b` is nonnegative. -/
theorem int_ceildiv_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ (a + b - 1) / b :=
  Int.ediv_nonneg (by omega) (le_of_lt hb)

/-- General 32-bit mask clearing a `2^s`-aligned base offset while preserving the low `s` bits:
if `base ≤ n < base + 2^s`, `base % 2^s = 0`, `base + 2^s ≤ 2^32`, `(base &&& mask) = 0`, and
`(mask % 2^s) = 2^s - 1`, then `(BitVec.ofNat 32 n &&& BitVec.ofNat 32 mask).toNat = n - base`. -/
theorem bitvec32_and_clear_base {n base mask s : ℕ}
    (_hs : s ≤ 32) (hdiv : base % 2 ^ s = 0) (hbase : base + 2 ^ s ≤ 4294967296)
    (hlo : base ≤ n) (hhi : n < base + 2 ^ s)
    (hclear : BitVec.ofNat 32 base &&& BitVec.ofNat 32 mask = 0)
    (hkeep : mask % 2 ^ s = 2 ^ s - 1) :
    (BitVec.ofNat 32 n &&& BitVec.ofNat 32 mask).toNat = n - base := by
  set r := n - base with hr_def
  have hr_lt : r < 2 ^ s := by omega
  have hn_eq : n = base + r := by omega
  have hbv : BitVec.ofNat 32 n &&& BitVec.ofNat 32 mask = BitVec.ofNat 32 r := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases his : i < s
    · have hmi : mask.testBit i = true := by
        have h1 : (mask % 2 ^ s).testBit i = mask.testBit i := (Nat.testBit_mod_two_pow mask s i).trans (by simp [his])
        rw [← h1, hkeep]
        exact (Nat.testBit_two_pow_sub_one s i).trans (by simp [his])
      have hni : n.testBit i = r.testBit i := by
        have hmod : n % 2 ^ s = r := by
          rw [hn_eq, Nat.add_mod, hdiv, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr_lt]
        have h1 : (n % 2 ^ s).testBit i = n.testBit i := (Nat.testBit_mod_two_pow n s i).trans (by simp [his])
        rw [← h1, hmod]
      simp [hmi, hni]
    · have hri : r.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      have hni : n.testBit i = base.testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have h2s_dvd : 2 ^ s ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
        rcases h2s_dvd with ⟨m, hm⟩
        have hb_eq : base = 2 ^ s * (base / 2 ^ s) := by
          have := Nat.div_add_mod base (2 ^ s); omega
        have hq : n / 2 ^ i = base / 2 ^ i := by
          rw [hn_eq, hb_eq, hm]
          have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
          have hadd : (2 ^ s * (base / 2 ^ s) + r) / 2 ^ s = base / 2 ^ s := by
            rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          rw [← Nat.div_div_eq_div_mul, hadd, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hpos]
        rw [hq]
      have hcl := congrArg (fun x => x.getLsbD i) hclear
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and] at hcl
      rw [hni, hcl, hri]
      simp
  rw [hbv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- Drop a redundant inner `% m` inside `((a + (b % m) * c) + d) % m`. -/
theorem int_emod_add_mul_emod (a b c d m : ℤ) :
    ((a + (b % m) * c) + d) % m = ((a + b * c) + d) % m := by
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- Drop a redundant inner `% m` inside `(a + (b % m) * c) % m`. -/
theorem int_emod_add_mul_emod_right (a b c m : ℤ) :
    (a + (b % m) * c) % m = (a + b * c) % m := by
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- Drop a redundant inner `% m` inside `(a + (b + (c % m)) * d) % m`. -/
theorem int_emod_add_emod_mul (a b c d m : ℤ) :
    (a + (b + (c % m)) * d) % m = (a + (b + c) * d) % m := by
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- For `0 ≤ a < hi` and `0 ≤ b < d` (`0 < d`), the high quotient `(a * b) / d` is `< hi`. -/
theorem int_mul_ediv_lt_of_lt {a b d hi : ℤ}
    (ha0 : 0 ≤ a) (ha : a < hi) (hb0 : 0 ≤ b) (hb : b < d) (hd : 0 < d) :
    (a * b) / d < hi := by
  rw [Int.ediv_lt_iff_lt_mul hd]
  have h1 : a * b ≤ (hi - 1) * b := Int.mul_le_mul_of_nonneg_right (by omega) hb0
  have h2 : (hi - 1) * b ≤ (hi - 1) * d := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h3 : (hi - 1) * d < hi * d := by nlinarith
  omega

/-- For `0 ≤ a`, `0 ≤ b`, `0 < d`, `(a * b) / d` is non-negative. -/
theorem int_mul_ediv_nonneg {a b d : ℤ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hd : 0 < d) :
    0 ≤ (a * b) / d :=
  Int.ediv_nonneg (Int.mul_nonneg ha0 hb0) (le_of_lt hd)

/-- Every power of `2` in `ℤ` is strictly positive. -/
theorem int_two_pow_pos (n : ℕ) : (0 : ℤ) < (2 : ℤ) ^ n :=
  pow_pos (by decide : (0 : ℤ) < 2) n

/-- Granlund–Montgomery's round-up method for CUTLASS `FastDivmod` on `ℕ`:
when `2^s < d ≤ 2^(s+1)`, `m = ⌈2^(32+s)/d⌉`, and `x < 2^31`,
`__umulhi(x, m) >> s = x / d`. -/
theorem fastDivmod_quotient_nat (x d s m : ℕ) (hd : 2 ^ s < d) (hd' : d ≤ 2 ^ (s + 1))
    (hm : m = (2 ^ (32 + s) + d - 1) / d) (hx : x < 2 ^ 31) :
    x * m / 2 ^ 32 / 2 ^ s = x / d := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
  obtain ⟨e, he, hmd⟩ : ∃ e, e < d ∧ m * d = 2 ^ (32 + s) + e := by
    have h1 := Nat.div_add_mod (2 ^ (32 + s) + d - 1) d
    have h2 := Nat.mod_lt (2 ^ (32 + s) + d - 1) hdpos
    rw [← hm] at h1
    generalize 2 ^ (32 + s) = p at h1 h2 ⊢
    generalize (p + d - 1) % d = r at h1 h2
    have : m * d = d * m := Nat.mul_comm m d
    generalize d * m = dm at h1 this
    exact ⟨m * d - p, by omega, by omega⟩
  have hxe : x * e < 2 ^ (32 + s) := by
    calc x * e < 2 ^ 31 * 2 ^ (s + 1) := Nat.mul_lt_mul'' hx (lt_of_lt_of_le he hd')
      _ = 2 ^ (32 + s) := by rw [← pow_add]; ring_nf
  have hmod := Nat.div_add_mod x d
  have hr := Nat.mod_lt x hdpos
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hdpos
    calc x / d * 2 ^ (32 + s) * d = d * (x / d) * 2 ^ (32 + s) := by ring
      _ ≤ x * 2 ^ (32 + s) := Nat.mul_le_mul_right _ (Nat.mul_div_le x d)
      _ ≤ x * (m * d) := Nat.mul_le_mul_left _ (by omega)
      _ = x * m * d := by ring
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    have hx1 : x + 1 ≤ (x / d + 1) * d := by
      have h : (x / d + 1) * d = d * (x / d) + d := by ring
      generalize d * (x / d) = q at h hmod
      omega
    calc x * m * d = x * 2 ^ (32 + s) + x * e := by rw [Nat.mul_assoc, hmd]; ring
      _ < (x + 1) * 2 ^ (32 + s) := by nlinarith [hxe]
      _ ≤ (x / d + 1) * d * 2 ^ (32 + s) := Nat.mul_le_mul_right _ hx1
      _ = (x / d + 1) * 2 ^ (32 + s) * d := by ring

/-- Signed `ℤ` wrapper for `fastDivmod_quotient_nat` matching PTX `mul.hi.u32` + `shr.u32`
and lowered CUTLASS `FastDivmod` preconditions. -/
theorem fastDivmod_quotient_int {x d s m : ℤ}
    (hx0 : 0 ≤ x) (hx : x < 2147483648)
    (hd1 : 1 < d) (hdHi : d < 2147483648)
    (hs0 : 0 ≤ s) (hm0 : 0 ≤ m) (hmHi : m < 4294967296)
    (hlo : (2 : ℤ) ^ (max s 0).toNat < d)
    (hhi : d ≤ (2 : ℤ) ^ (max (s + 1) 0).toNat)
    (hm : m = Int.tdiv (((2 : ℤ) ^ (max (32 + s) 0).toNat + d) - 1) d) :
    ((((x * m) / 4294967296) % 4294967296) / (2 : ℤ) ^ (min s.toNat 32)) % 4294967296 =
      (Int.tdiv x d) % 4294967296 := by
  have hms : (max s 0).toNat = s.toNat := by omega
  have hms1 : (max (s + 1) 0).toNat = s.toNat + 1 := by omega
  have hms32 : (max (32 + s) 0).toNat = 32 + s.toNat := by omega
  have hsLt31 : s.toNat < 31 := by
    by_contra h
    have hge : 31 ≤ s.toNat := by omega
    have hpow : (2 : ℤ) ^ 31 ≤ (2 : ℤ) ^ s.toNat := pow_le_pow_right₀ (by norm_num) hge
    rw [hms] at hlo
    norm_num at hpow
    omega
  have hmin : min s.toNat 32 = s.toNat := Nat.min_eq_left (by omega)
  have hxm0 : 0 ≤ (x * m) / 4294967296 := Int.ediv_nonneg (Int.mul_nonneg hx0 hm0) (by norm_num)
  have hxmHi : (x * m) / 4294967296 < 4294967296 :=
    lt_trans (int_mul_ediv_lt_of_lt hx0 hx hm0 hmHi (by norm_num)) (by norm_num)
  rw [Int.emod_eq_of_lt hxm0 hxmHi, hmin]
  have hq0 : 0 ≤ ((x * m) / 4294967296) / (2 : ℤ) ^ s.toNat :=
    Int.ediv_nonneg hxm0 (le_of_lt (int_two_pow_pos _))
  have hqHi : ((x * m) / 4294967296) / (2 : ℤ) ^ s.toNat < 4294967296 :=
    lt_of_le_of_lt (int_ediv_le_self hxm0 (int_two_pow_pos _)) hxmHi
  rw [Int.emod_eq_of_lt hq0 hqHi, int_tdiv_eq_ediv_of_nonneg hx0 (by omega)]
  have hxd0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hxdHi : x / d < 4294967296 :=
    lt_of_le_of_lt (int_ediv_le_self hx0 (by omega)) (by omega)
  rw [Int.emod_eq_of_lt hxd0 hxdHi]
  have hxEq : x = (x.toNat : ℤ) := (Int.toNat_of_nonneg hx0).symm
  have hdEq : d = (d.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hmEq : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm0).symm
  have hloN : 2 ^ s.toNat < d.toNat := by
    rw [hms] at hlo
    have h1 : ((2 ^ s.toNat : ℕ) : ℤ) < (d.toNat : ℤ) := by push_cast; omega
    exact Int.ofNat_lt.mp h1
  have hhiN : d.toNat ≤ 2 ^ (s.toNat + 1) := by
    rw [hms1] at hhi
    have h1 : (d.toNat : ℤ) ≤ ((2 ^ (s.toNat + 1) : ℕ) : ℤ) := by push_cast; omega
    exact Int.ofNat_le.mp h1
  have hmN : m.toNat = (2 ^ (32 + s.toNat) + d.toNat - 1) / d.toNat := by
    rw [hms32] at hm
    have hnum0 : 0 ≤ ((2 : ℤ) ^ (32 + s.toNat) + d) - 1 := by
      have := int_two_pow_pos (32 + s.toNat); omega
    rw [int_tdiv_eq_ediv_of_nonneg hnum0 (by omega)] at hm
    have hnumEq : ((2 : ℤ) ^ (32 + s.toNat) + d) - 1 = (((2 ^ (32 + s.toNat) + d.toNat - 1 : ℕ) : ℤ)) := by
      have hpos : 1 ≤ 2 ^ (32 + s.toNat) + d.toNat := by
        have := Nat.two_pow_pos (32 + s.toNat); omega
      rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_pow]
      push_cast; omega
    rw [hnumEq] at hm
    have hm' : (m.toNat : ℤ) = (((2 ^ (32 + s.toNat) + d.toNat - 1 : ℕ) : ℤ)) / (d.toNat : ℤ) := by
      rw [← hmEq, ← hdEq]; exact hm
    rw [← Int.natCast_ediv] at hm'
    exact Int.ofNat.inj hm'
  have hmain := fastDivmod_quotient_nat x.toNat d.toNat s.toNat m.toNat hloN hhiN hmN (by omega)
  have h2_32 : (4294967296 : ℤ) = ((2 ^ 32 : ℕ) : ℤ) := by norm_num
  rw [hxEq, hdEq, hmEq, h2_32]
  have hcast : (((x.toNat * m.toNat / 2 ^ 32 / 2 ^ s.toNat : ℕ) : ℤ)) =
      (((x.toNat / d.toNat : ℕ) : ℤ)) := by
    exact_mod_cast hmain
  simpa [Int.natCast_mul, Int.natCast_ediv, Nat.cast_pow] using hcast

/-- Non-wrapping signed 32-bit → unsigned 64-bit identity for a FastDivmod quotient
`((x * m / 2^32) % 2^32) / 2^(min s 32)`: whenever `0 ≤ x < 2^31` and `0 ≤ m < 2^32`,
the quotient lies in `[0, 2^31)`. -/
theorem toSigned_w32_fastDivmod_emod_w64 {x m s : ℤ}
    (hx0 : 0 ≤ x) (hx : x < 2147483648) (hm0 : 0 ≤ m) (hm : m < 4294967296) :
    (toSigned .w32 (((((x * m) / 4294967296) % 4294967296) / (2 : ℤ) ^ (min s.toNat 32)) % 4294967296)) % 18446744073709551616 =
      ((((x * m) / 4294967296) % 4294967296) / (2 : ℤ) ^ (min s.toNat 32)) % 4294967296 := by
  have hxm0 : 0 ≤ (x * m) / 4294967296 := Int.ediv_nonneg (Int.mul_nonneg hx0 hm0) (by norm_num)
  have hxmHi : (x * m) / 4294967296 < 2147483648 :=
    int_mul_ediv_lt_of_lt hx0 hx hm0 hm (by norm_num)
  have hxmMod : ((x * m) / 4294967296) % 4294967296 = (x * m) / 4294967296 :=
    Int.emod_eq_of_lt hxm0 (lt_trans hxmHi (by norm_num))
  rw [hxmMod]
  have hq0 : 0 ≤ ((x * m) / 4294967296) / (2 : ℤ) ^ (min s.toNat 32) :=
    Int.ediv_nonneg hxm0 (le_of_lt (int_two_pow_pos _))
  have hqHi : ((x * m) / 4294967296) / (2 : ℤ) ^ (min s.toNat 32) < 2147483648 :=
    lt_of_le_of_lt (int_ediv_le_self hxm0 (int_two_pow_pos _)) hxmHi
  rw [toSigned_w32_emod_w64_of_bounds hq0 hqHi, Int.emod_eq_of_lt hq0 (lt_trans hqHi (by norm_num))]

/-- Polarity-flipped integer comparison congruence: `(a > b) = ¬ (c ≤ d)` when `a = c` and `b = d`. -/
theorem prop_gt_eq_not_le {a b c d : ℤ} (h1 : a = c) (h2 : b = d) :
    (a > b) = (¬ (c ≤ d)) := by
  subst h1; subst h2; exact propext (not_le.symm)

/-- Polarity-flipped integer comparison congruence: `(¬ (a ≤ b)) = (c > d)` when `a = c` and `b = d`. -/
theorem prop_not_le_eq_gt {a b c d : ℤ} (h1 : a = c) (h2 : b = d) :
    (¬ (a ≤ b)) = (c > d) := by
  subst h1; subst h2; exact propext not_le

/-- A 32-bit unsigned value `0 ≤ c < 2^32` whose signed-representation equals a nonnegative `v ≥ 0`
must equal `v` directly (since `c ≥ 2^31` would yield a negative signed value). -/
theorem int_eq_of_signed_repr_eq_nonneg {c v : ℤ}
    (hlo : 0 ≤ c) (hhi : c < 4294967296) (hv : 0 ≤ v)
    (heq : (c - 4294967296) + (if 2147483648 ≤ c then 0 else 4294967296) = v) :
    c = v := by
  split_ifs at heq <;> omega

/-- `ite`-form variant of `int_eq_of_signed_repr_eq_nonneg`. -/
theorem int_eq_of_signed_ite_eq_nonneg {c v : ℤ}
    (hlo : 0 ≤ c) (hhi : c < 4294967296) (hv : 0 ≤ v)
    (heq : (if 2147483648 ≤ c then c - 4294967296 else c) = v) :
    c = v := by
  split_ifs at heq <;> omega


/-- Add-then-sub variant of `int_lt_half_of_shifted_signed_nonneg`:
`0 ≤ (c + if h ≤ c then 0 else m) - m` with `c < m = 2 * h` implies `c < h`. -/
theorem int_lt_half_of_add_ite_sub_nonneg {c h m : ℤ} (hc : c < m) (hm : m = 2 * h)
    (hs : 0 ≤ (c + if h ≤ c then (0 : ℤ) else m) - m) : c < h := by
  by_cases hle : h ≤ c
  · simp [hle] at hs; omega
  · omega

/-- Bounds on a nonnegative clamp of sign-extended 32-bit integer `max 0 (toSigned .w64 (toSigned .w32 (x % 2^32) % 2^64))`. -/
theorem max_zero_toSigned_w64_toSigned_w32_emod_bounds (x : ℤ) :
    0 ≤ max (0 : ℤ) (PtxSem.Semantics.toSigned .w64 (PtxSem.Semantics.toSigned .w32 (x % 4294967296) % 18446744073709551616)) ∧
    max (0 : ℤ) (PtxSem.Semantics.toSigned .w64 (PtxSem.Semantics.toSigned .w32 (x % 4294967296) % 18446744073709551616)) < 2147483648 := by
  have h1 : 0 ≤ x % 4294967296 := Int.emod_nonneg x (by norm_num)
  have h2 : x % 4294967296 < 4294967296 := Int.emod_lt_of_pos x (by norm_num)
  simp only [toSigned_w32, toSigned_w64, max_def]
  split_ifs <;> omega

/-- `exp ((x * (s / log 2) - (s / log 2) * m) * log 2) = exp (x * s) / exp (m * s)`. -/
theorem real_exp_mul_div_log2_sub_mul_log2 (x m s : ℝ) :
    Real.exp ((x * (s / Real.log 2) - (s / Real.log 2) * m) * Real.log 2) =
      Real.exp (x * s) / Real.exp (m * s) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [← Real.exp_sub]; congr 1; field_simp [hlog2]

/-- `exp (((s / log 2) * (a - b)) * log 2) = exp (a * s) / exp (b * s)`. -/
theorem real_exp_div_log2_mul_sub_mul_log2 (a b s : ℝ) :
    Real.exp (((s / Real.log 2) * (a - b)) * Real.log 2) =
      Real.exp (a * s) / Real.exp (b * s) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [← Real.exp_sub]; congr 1; field_simp [hlog2]

/-- `exp (((s / log 2) * x - (s / log 2) * m) * log 2) = exp (s * x) / exp (s * m)`. -/
theorem real_exp_div_log2_mul_sub_div_log2_mul_log2 (x m s : ℝ) :
    Real.exp (((s / Real.log 2) * x - (s / Real.log 2) * m) * Real.log 2) =
      Real.exp (s * x) / Real.exp (s * m) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [← Real.exp_sub]; congr 1; field_simp [hlog2]

/-- `log (S / exp c) + c = log S` for `0 < S`. -/
theorem real_log_div_exp_add {S c : ℝ} (hS : 0 < S) :
    Real.log (S / Real.exp c) + c = Real.log S := by
  rw [Real.log_div (ne_of_gt hS) (Real.exp_ne_zero c), Real.log_exp]; ring

/-- `c' + log (S / exp c) = log S` when `0 < S` and `c' = c`. -/
theorem real_add_log_div_exp_of_eq {S c c' : ℝ} (hS : 0 < S) (hc : c' = c) :
    c' + Real.log (S / Real.exp c) = Real.log S := by
  subst hc; exact real_add_log_div_exp hS

/-- `log (S / exp c) + c' = log S` when `0 < S` and `c = c'`. -/
theorem real_log_div_exp_add_of_eq {S c c' : ℝ} (hS : 0 < S) (hc : c = c') :
    Real.log (S / Real.exp c) + c' = Real.log S := by
  subst hc; exact real_log_div_exp_add hS

/-- Rescaling cancellation `(exp a / exp b) * S / exp c = S / exp b` when `a = c`. -/
theorem real_exp_div_exp_mul_div_exp_of_eq {a b c : ℝ} (h : a = c) (S : ℝ) :
    Real.exp a / Real.exp b * S / Real.exp c = S / Real.exp b := by
  subst h; have ha : Real.exp a ≠ 0 := Real.exp_ne_zero a; field_simp [ha]

/-- Commuted rescaling cancellation `S * (exp a / exp b) / exp c = S / exp b` when `a = c`. -/
theorem real_mul_exp_div_exp_div_exp_of_eq {a b c : ℝ} (h : a = c) (S : ℝ) :
    S * (Real.exp a / Real.exp b) / Real.exp c = S / Real.exp b := by
  rw [mul_comm]; exact real_exp_div_exp_mul_div_exp_of_eq h S

/-- Pull a common denominator out of a scaled finite sum. -/
theorem real_sum_div_mul (S : Finset ℤ) (f : ℤ → ℝ) (d p : ℝ) :
    (∑ j ∈ S, f j / d) * p = p * (∑ j ∈ S, f j) / d := by
  rw [← Finset.sum_div, div_mul_eq_mul_div, mul_comm]

/-- Pull a common denominator out of a scaled nested finite sum. -/
theorem real_sum2_div_mul (S1 S2 : Finset ℤ) (f : ℤ → ℤ → ℝ) (d p : ℝ) :
    (∑ i ∈ S1, ∑ j ∈ S2, f i j / d) * p = p * (∑ i ∈ S1, ∑ j ∈ S2, f i j) / d := by
  simp_rw [← Finset.sum_div]; rw [div_mul_eq_mul_div, mul_comm]

/-- Combine two fractions with a common denominator. -/
theorem real_add_div_eq_div (a b d : ℝ) : a / d + b / d = (a + b) / d := (add_div a b d).symm

/-- Nonemptiness of `Finset.Ico a b` from `a < b`. -/
theorem finset_Ico_nonempty_of_lt {a b : ℤ} (h : a < b) : (Finset.Ico a b).Nonempty :=
  Finset.nonempty_Ico.mpr h

/-- Quotient upper bound from strict product bound `a < b * d` with `0 < d`. -/
theorem int_ediv_lt_of_lt_mul_pos {a b d : ℤ} (hd : 0 < d) (hlt : a < b * d) :
    a / d < b :=
  Int.ediv_lt_of_lt_mul hd (by linarith)

/-- Commuted quotient upper bound from strict product bound `a < d * b` with `0 < d`. -/
theorem int_ediv_lt_of_lt_mul_pos_comm {a b d : ℤ} (hd : 0 < d) (hlt : a < d * b) :
    a / d < b :=
  Int.ediv_lt_of_lt_mul hd (by linarith)

/-- Product range bound from non-negative upper bounds `0 ≤ a ≤ A` and `0 ≤ b ≤ B`. -/
theorem int_mul_le_mul_nonneg {a b A B : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ A) (hb0 : 0 ≤ b) (hb1 : b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha0 hb0, mul_le_mul ha1 hb1 hb0 (le_trans ha0 ha1)⟩

/-- Empty-interval sum ratio equals zero when `hi ≤ lo`. -/
theorem zero_eq_sum_Ico_div_of_le {α : Type*} [Field α] {lo hi : ℤ} {f g : ℤ → α}
    (h : hi ≤ lo) :
    (0 : α) = (∑ j ∈ Finset.Ico lo hi, f j) / (∑ j ∈ Finset.Ico lo hi, g j) := by
  rw [Finset.Ico_eq_empty (not_lt.mpr h), Finset.sum_empty, Finset.sum_empty, zero_div]

/-- Cast zero equals an empty-interval real sum ratio when `hi ≤ lo`. -/
theorem int_cast_zero_eq_sum_Ico_div_of_le {lo hi : ℤ} {f g : ℤ → ℝ}
    (h : hi ≤ lo) :
    ((0 : ℤ) : ℝ) = (∑ j ∈ Finset.Ico lo hi, f j) / (∑ j ∈ Finset.Ico lo hi, g j) := by
  rw [Int.cast_zero]
  exact zero_eq_sum_Ico_div_of_le h

/-- Exact ceiling-quotient multiple identity `x = ((x + (c - 1)) / c) * c` when `x % c = 0` and `0 < c`. -/
theorem int_eq_ceil_div_mul_of_emod_zero {x c : ℤ} (hc : 0 < c) (hm : x % c = 0) :
    x = ((x + (c - 1)) / c) * c := by
  have hx : x / c * c = x := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hm)
  have h1 : (x + (c - 1)) / c = x / c := by
    have h2 : x + (c - 1) = (c - 1) + c * (x / c) := by linarith
    rw [h2, Int.add_mul_ediv_left _ _ (ne_of_gt hc), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  rw [h1]; exact hx.symm

/-- Multiply a defining equality `Q * c = v` by `k` to link `k * v = Q * k * c`. -/
theorem int_mul_eq_of_mul_const_eq {Q c v k : ℤ} (h : Q * c = v) :
    k * v = Q * k * c := by
  rw [← h]; ring

/-- Multiply a defining equality `Q * c = v` by `k` to link `k * v = k * Q * c`. -/
theorem int_mul_eq_of_mul_const_eq_left {Q c v k : ℤ} (h : Q * c = v) :
    k * v = k * Q * c := by
  rw [← h]; ring

/-- Multiply a defining equality `Q * c = v` by `k + 1` to link `(k + 1) * v = Q * k * c + Q * c`. -/
theorem int_succ_mul_eq_of_mul_const_eq {Q c v k : ℤ} (h : Q * c = v) :
    (k + 1) * v = Q * k * c + Q * c := by
  rw [← h]; ring

/-- Expand `(k + 1) * v = k * v + v` so linear arithmetic relates adjacent split multiples. -/
theorem int_succ_mul_eq_add (k v : ℤ) : (k + 1) * v = k * v + v := by ring

/-- Expand `(k + 1) * v = v + k * v` so linear arithmetic relates adjacent split multiples. -/
theorem int_succ_mul_eq_add_comm (k v : ℤ) : (k + 1) * v = v + k * v := by ring

/-- Congruence for integer Euclidean division. -/
theorem int_ediv_congr {a1 a2 d1 d2 : ℤ} (ha : a1 = a2) (hd : d1 = d2) : a1 / d1 = a2 / d2 := by
  rw [ha, hd]

/-- Push an upper-bound conjunct `j < D` from a guarded `Finset.Ico` sum into the interval bound:
`∑ j ∈ Ico l h, (if P j ∧ (Q j ∧ j < D) then f j else 0) = ∑ j ∈ Ico l (min h D), (if P j ∧ Q j then f j else 0)`. -/
theorem finset_sum_Ico_ite_and_lt
    (l h D : ℤ) (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, if (P j ∧ (Q j ∧ j < D)) then f j else (0 : ℝ)) =
    ∑ j ∈ Finset.Ico l (min h D), if (P j ∧ Q j) then f j else (0 : ℝ) := by
  have h1 : ∀ j, (if (P j ∧ (Q j ∧ j < D)) then f j else (0 : ℝ)) =
      (if j < D then (if (P j ∧ Q j) then f j else (0 : ℝ)) else (0 : ℝ)) := by
    intro j; by_cases hP : P j <;> by_cases hQ : Q j <;> by_cases hB : j < D <;> simp [hP, hQ, hB]
  simp_rw [h1]
  exact finset_sum_Ico_ite_lt l h D (fun j => if P j ∧ Q j then f j else (0 : ℝ))

/-- Positivity of left factor from positive product of nonnegative integers. -/
theorem int_pos_of_mul_pos_left {a b : ℤ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : 0 < a * b) : 0 < a := by
  by_contra h
  have ha0 : a = 0 := by omega
  rw [ha0, zero_mul] at hab
  omega

/-- Positivity of right factor from positive product of nonnegative integers. -/
theorem int_pos_of_mul_pos_right {a b : ℤ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a * b) : 0 < b := by
  by_contra h
  have hb0 : b = 0 := by omega
  rw [hb0, mul_zero] at hab
  omega

/-- Ceiling division upper bound: for `d > 0`, `n ≤ ((n + d - 1) / d) * d`. -/
theorem int_le_ceil_div_mul {n d : ℤ} (hd : 0 < d) : n ≤ ((n + d - 1) / d) * d := by
  have hdm : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 := Int.mul_ediv_add_emod (n + d - 1) d
  have hlt := Int.emod_lt_of_pos (n + d - 1) hd
  rw [mul_comm] at hdm
  linarith

/-- If `n ≤ q * d` with `d > 0`, `0 ≤ k`, `0 ≤ n`, and `¬ (k < min (k + q) n)`, then `n ≤ k`. -/
theorem int_le_of_not_lt_min_add_of_le_mul {k q n d : ℤ}
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hd : 0 < d) (hq : n ≤ q * d)
    (h : ¬(k < min (k + q) n)) : n ≤ k := by
  by_cases h0 : n = 0
  · omega
  · have hqpos : 0 < q := by
      by_contra hqle
      have hqd : q * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    omega

/-- Decidable-polymorphic variant of `finset_sum_Ico_ite_and_lt` matching arbitrary `Decidable`
instances (such as `Classical.propDecidable`). -/
theorem finset_sum_Ico_ite_and_lt_inst (l h D : ℤ) (P Q : ℤ → Prop)
    (d1 : ∀ j, Decidable (P j ∧ (Q j ∧ j < D))) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, @ite _ (P j ∧ (Q j ∧ j < D)) (d1 j) (f j) (0 : ℝ)) =
    ∑ j ∈ Finset.Ico l (min h D), @ite _ (P j ∧ Q j) (Classical.propDecidable _) (f j) (0 : ℝ) := by
  classical
  have h1 : ∀ j, @ite _ (P j ∧ (Q j ∧ j < D)) (d1 j) (f j) (0 : ℝ) =
      (if j < D then (@ite _ (P j ∧ Q j) (Classical.propDecidable _) (f j) (0 : ℝ)) else (0 : ℝ)) := fun j => by
    by_cases hP : P j <;> by_cases hQ : Q j <;> by_cases hB : j < D <;> simp [hP, hQ, hB]
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  exact finset_sum_Ico_ite_lt l h D (fun j => @ite _ (P j ∧ Q j) (Classical.propDecidable _) (f j) (0 : ℝ))

/-- Pull a loop-independent `if` condition outside a `Finset.sum`. -/
theorem finset_sum_ite_irrel {α : Type*} (s : Finset α) (p : Prop) [Decidable p] (f g : α → ℝ) :
    (∑ j ∈ s, if p then f j else g j) = if p then (∑ j ∈ s, f j) else (∑ j ∈ s, g j) := by
  by_cases hp : p <;> simp [hp]

/-- Drop a redundant `j < h` guard inside `Finset.Ico l h`. -/
theorem finset_sum_Ico_ite_lt_self (l h : ℤ) (f : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, if j < h then f j else (0 : ℝ)) = ∑ j ∈ Finset.Ico l h, f j :=
  Finset.sum_congr rfl fun _ hj => by simp [(Finset.mem_Ico.mp hj).2]

/-- Drop a redundant `j < h` guard on the right factor inside `Finset.Ico l h`. -/
theorem finset_sum_mul_ite_lt_self (l h : ℤ) (f g : ℤ → ℝ) :
    (∑ j ∈ Finset.Ico l h, f j * if j < h then g j else (0 : ℝ)) = ∑ j ∈ Finset.Ico l h, f j * g j :=
  Finset.sum_congr rfl fun _ hj => by simp [(Finset.mem_Ico.mp hj).2]

/-- Pull a loop-independent `if` out of the right factor of a `Finset.sum` without distributing
outer `if * if` products. -/
theorem finset_sum_mul_ite_irrel {α : Type*} (s : Finset α) (p : Prop) [Decidable p] (f g h : α → ℝ) :
    (∑ j ∈ s, f j * if p then g j else h j) = if p then (∑ j ∈ s, f j * g j) else (∑ j ∈ s, f j * h j) := by
  by_cases hp : p <;> simp [hp]

/-- Pull an `if` out of `Real.exp (a * if p then b else c)`. -/
theorem real_exp_mul_ite (p : Prop) [Decidable p] (a b c : ℝ) :
    Real.exp (a * if p then b else c) = if p then Real.exp (a * b) else Real.exp (a * c) := by
  by_cases hp : p <;> simp [hp]

/-- Push `Real.exp` through `if`. -/
theorem real_exp_ite (p : Prop) [Decidable p] (a b : ℝ) :
    Real.exp (if p then a else b) = if p then Real.exp a else Real.exp b :=
  apply_ite Real.exp p a b

/-- Fuse `(if p then a else 0) * (if p then b else c) = if p then a * b else 0`
(Decidable-polymorphic so `Classical.propDecidable` and `Int.decLt` fuse cleanly). -/
theorem ite_mul_ite_zero (p : Prop) (d1 d2 : Decidable p) (a b c : ℝ) :
    (@ite _ p d1 a (0 : ℝ)) * (@ite _ p d2 b c) = @ite _ p d1 (a * b) (0 : ℝ) := by
  by_cases hp : p <;> simp [hp]

/-- Fuse `(if p then a else b) * (if p then c else d) = if p then a * c else b * d`
(Decidable-polymorphic so `Classical.propDecidable` and `Int.decLt` fuse cleanly). -/
theorem ite_mul_ite_both (p : Prop) (d1 d2 : Decidable p) (a b c d : ℝ) :
    (@ite _ p d1 a b) * (@ite _ p d2 c d) = @ite _ p d1 (a * c) (b * d) := by
  by_cases hp : p <;> simp [hp]

/-- Universal bounds for `max 0 (toSigned .w64 (y % 2^64))`: always in `[0, 2^63)`. -/
theorem max_zero_toSigned_w64_bounds (y : ℤ) :
    0 ≤ max (0 : ℤ) (PtxSem.Semantics.toSigned .w64 (y % 18446744073709551616)) ∧
    max (0 : ℤ) (PtxSem.Semantics.toSigned .w64 (y % 18446744073709551616)) < 9223372036854775808 := by
  have h1 : 0 ≤ y % 18446744073709551616 := Int.emod_nonneg y (by norm_num)
  have h2 : y % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos y (by norm_num)
  simp only [toSigned_w64, max_def]
  split_ifs <;> omega

/-- Product upper bound from a Euclidean quotient bound: `0 < d → k ≤ a / d → k * d ≤ a`. -/
theorem int_mul_le_of_le_ediv {k a d : ℤ} (hd : 0 < d) (hk : k ≤ a / d) :
    k * d ≤ a := by
  have h1 : k * d ≤ (a / d) * d := Int.mul_le_mul_of_nonneg_right hk (le_of_lt hd)
  have h2 : (a / d) * d ≤ a := by
    have := Int.emod_nonneg a (ne_of_gt hd)
    have := Int.mul_ediv_add_emod a d
    nlinarith
  omega

/-- Commuted product upper bound from a Euclidean quotient bound: `0 < d → k ≤ a / d → d * k ≤ a`. -/
theorem int_mul_le_of_le_ediv_comm {k a d : ℤ} (hd : 0 < d) (hk : k ≤ a / d) :
    d * k ≤ a := by
  rw [Int.mul_comm]; exact int_mul_le_of_le_ediv hd hk

/-- Unwrap a 64-bit strided-loop trip-count guard when `0 ≤ D < 2^63` and `0 < d`:
yields `k ≤ D / d`, `k * d ≤ D`, and `d * k ≤ D`. -/
theorem int_trip_count_guard_w64_bounds {k D d : ℤ}
    (hD0 : 0 ≤ D) (hDhi : D < 9223372036854775808) (hd : 0 < d)
    (hG : k < (max 0 (PtxSem.Semantics.toSigned .w64 ((PtxSem.Semantics.toSigned .w64 (D % 18446744073709551616)).tdiv d % 18446744073709551616)) % 18446744073709551616 + 1) % 18446744073709551616) :
    k ≤ D / d ∧ k * d ≤ D ∧ d * k ≤ D := by
  have h1 : PtxSem.Semantics.toSigned .w64 (D % 18446744073709551616) = D :=
    toSigned_w64_emod_of_bounds (by omega) hDhi
  rw [h1, Int.tdiv_eq_ediv_of_nonneg hD0] at hG
  have hq0 : 0 ≤ D / d := Int.ediv_nonneg hD0 (le_of_lt hd)
  have hqle : D / d ≤ D := Int.ediv_le_self d hD0
  have h2 : PtxSem.Semantics.toSigned .w64 ((D / d) % 18446744073709551616) = D / d :=
    toSigned_w64_emod_of_bounds (by omega) (by omega)
  rw [h2, max_eq_right hq0, Int.emod_eq_of_lt hq0 (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hG
  have hk : k ≤ D / d := by omega
  exact ⟨hk, int_mul_le_of_le_ediv hd hk, int_mul_le_of_le_ediv_comm hd hk⟩

/-- Strict transitivity helper for integer bounds (`a ≤ b → b < c → a < c`). -/
theorem int_lt_of_le_trans {a b c : ℤ} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt h1 h2

/-- Quotient upper bound from `0 ≤ x`, `0 ≤ b`, and `x < c * b` (implies `0 < b` and `x / b < c`). -/
theorem int_ediv_lt_of_lt_mul_nonneg {x b c : ℤ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hlt : x < c * b) :
    x / b < c := by
  have hbpos : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | h
    · omega
    · exact h
  exact (Int.ediv_lt_iff_lt_mul hbpos).mpr hlt

/-- Commuted quotient upper bound from `0 ≤ x`, `0 ≤ b`, and `x < b * c`. -/
theorem int_ediv_lt_of_lt_mul_nonneg_comm {x b c : ℤ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hlt : x < b * c) :
    x / b < c :=
  int_ediv_lt_of_lt_mul_nonneg hx hb (by linarith)

/-- Unconditional lattice absorption (`min (min a b) (max c a) = min a b`). -/
theorem int_min_min_max_left (a b c : ℤ) : min (min a b) (max c a) = min a b :=
  min_eq_left (le_trans (min_le_left a b) (le_max_right c a))

/-- Unconditional lattice absorption (`min (min a b) (max a c) = min a b`). -/
theorem int_min_min_max_left_comm (a b c : ℤ) : min (min a b) (max a c) = min a b :=
  min_eq_left (le_trans (min_le_left a b) (le_max_left a c))

/-- Unconditional lattice absorption (`min (min a b) (max c b) = min a b`). -/
theorem int_min_min_max_right (a b c : ℤ) : min (min a b) (max c b) = min a b :=
  min_eq_left (le_trans (min_le_right a b) (le_max_right c b))

/-- Unconditional lattice absorption (`min (min a b) (max b c) = min a b`). -/
theorem int_min_min_max_right_comm (a b c : ℤ) : min (min a b) (max b c) = min a b :=
  min_eq_left (le_trans (min_le_right a b) (le_max_left b c))

/-- Unconditional split of `∑ j ∈ Ico 0 N, if j < L then f j else g j` at `min N (max 0 L)`. -/
theorem finset_sum_Ico_zero_ite_lt_split {α : Type*} [AddCommMonoid α]
    (N L : ℤ) (f g : ℤ → α) :
    (∑ j ∈ Finset.Ico (0 : ℤ) N, if j < L then f j else g j) =
      (∑ j ∈ Finset.Ico (0 : ℤ) (min N (max 0 L)), f j) +
      (∑ j ∈ Finset.Ico (0 : ℤ) (N - min N (max 0 L)), g (min N (max 0 L) + j)) := by
  by_cases hN : N ≤ 0
  · have hm : min N (max 0 L) = N := min_eq_left (le_trans hN (le_max_left 0 L))
    rw [hm, sub_self, Finset.Ico_eq_empty_of_le hN, Finset.Ico_self]
    simp
  · have hNpos : 0 < N := Int.lt_of_not_ge hN
    set m := min N (max 0 L)
    have h0m : (0 : ℤ) ≤ m := le_min (le_of_lt hNpos) (le_max_left 0 L)
    have hmN : m ≤ N := min_le_left N (max 0 L)
    have hunion : Finset.Ico (0 : ℤ) N = Finset.Ico (0 : ℤ) m ∪ Finset.Ico m N :=
      (Finset.Ico_union_Ico_eq_Ico h0m hmN).symm
    have hdisj : Disjoint (Finset.Ico (0 : ℤ) m) (Finset.Ico m N) :=
      Finset.Ico_disjoint_Ico_consecutive 0 m N
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hjL : j < L := by
        have : j < max 0 L := lt_of_lt_of_le hj.2 (min_le_right N (max 0 L))
        omega
      simp only [hjL, ↓reduceIte]
    · refine Finset.sum_nbij' (fun j => j - m) (fun k => m + k) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro j _; ring
      · intro k _; ring
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hnotL : ¬ (j < L) := by
          have : m = max 0 L := by
            by_cases h : N ≤ max 0 L
            · have : m = N := min_eq_left h
              omega
            · exact min_eq_right (le_of_not_ge h)
          omega
        simp only [hnotL, ↓reduceIte]
        congr 1; ring
/-- Strict upper bound `a % d < c` for any integer divisor `d` when `0 ≤ a` and `a < c`. -/
theorem int_emod_lt_of_nonneg_any {a d c : ℤ} (ha : 0 ≤ a) (hlt : a < c) : a % d < c := by
  have hle : a % d ≤ a := by
    rcases lt_trichotomy d 0 with hlt0 | rfl | hgt0
    · rw [← Int.emod_neg]
      have hdpos : 0 < -d := by omega
      have heq : (-d) * (a / (-d)) + a % (-d) = a := Int.mul_ediv_add_emod a (-d)
      have hq : 0 ≤ a / (-d) := Int.ediv_nonneg ha (le_of_lt hdpos)
      have hmul : 0 ≤ (-d) * (a / (-d)) := mul_nonneg (le_of_lt hdpos) hq
      omega
    · simp
    · have heq : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
      have hq : 0 ≤ a / d := Int.ediv_nonneg ha (le_of_lt hgt0)
      have hmul : 0 ≤ d * (a / d) := mul_nonneg (le_of_lt hgt0) hq
      omega
  omega

/-- Strict upper bound `a / d < c` when `0 ≤ a`, `0 ≤ d`, and `a < c`. -/
theorem int_ediv_lt_of_nonneg_nonneg {a d c : ℤ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hlt : a < c) :
    a / d < c := by
  rcases eq_or_lt_of_le hd with rfl | hdpos
  · simp; omega
  · have hle : a / d ≤ a := Int.ediv_le_self d ha
    omega

/-- Non-negativity of a `BitVec` XOR cast to `ℤ`. -/
theorem int_bitvec_xor_nonneg {w : Nat} (a b : BitVec w) :
    (0 : ℤ) ≤ ((a ^^^ b).toNat : ℤ) :=
  Nat.cast_nonneg _

/-- High-bits invariance of `BitVec` XOR under division by `2^k`:
when `0 ≤ a < 2^k` (`k ≤ w`) and `0 ≤ b < 2^w`, XORing `a` into `b` only alters bits `< k`,
leaving the Euclidean quotient by `2^k` unchanged. -/
theorem int_bitvec_xor_ediv_pow2 {w k : ℕ} {pK pW a b : ℤ}
    (hpK : pK = (2 : ℤ) ^ k) (hpW : pW = (2 : ℤ) ^ w) (hkw : k ≤ w)
    (ha0 : 0 ≤ a) (ha1 : a < pK) (hb0 : 0 ≤ b) (hb1 : b < pW) :
    (((BitVec.ofNat w a.toNat ^^^ BitVec.ofNat w b.toNat).toNat : ℤ) / pK) = b / pK := by
  subst hpK; subst hpW
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have haN : a.toNat < 2 ^ k := by
    have : ((a.toNat : ℤ)) < ((2 ^ k : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg ha0]; exact_mod_cast ha1
    exact_mod_cast this
  have haW : a.toNat < 2 ^ w := lt_of_lt_of_le haN (Nat.pow_le_pow_right (by omega) hkw)
  have hbW : b.toNat < 2 ^ w := by
    have : ((b.toNat : ℤ)) < ((2 ^ w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hb0]; exact_mod_cast hb1
    exact_mod_cast this
  rw [Nat.mod_eq_of_lt haW, Nat.mod_eq_of_lt hbW]
  have hdiv : (a.toNat ^^^ b.toNat) / 2 ^ k = b.toNat / 2 ^ k := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
    have h0 : a.toNat >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt haN
    rw [h0, Nat.zero_xor]
  have hbEq : b = (b.toNat : ℤ) := (Int.toNat_of_nonneg hb0).symm
  have hcast : ((a.toNat ^^^ b.toNat : ℕ) : ℤ) / (2 : ℤ) ^ k = (((a.toNat ^^^ b.toNat) / 2 ^ k : ℕ) : ℤ) := by
    norm_cast
  have hcast2 : b / (2 : ℤ) ^ k = ((b.toNat / 2 ^ k : ℕ) : ℤ) := by
    conv_lhs => rw [hbEq]
    norm_cast
  rw [hcast, hcast2, hdiv]

/-- Symmetric high-bits invariance of `BitVec` XOR when the RHS operand is `< 2^k`. -/
theorem int_bitvec_xor_ediv_pow2_right {w k : ℕ} {pK pW a b : ℤ}
    (hpK : pK = (2 : ℤ) ^ k) (hpW : pW = (2 : ℤ) ^ w) (hkw : k ≤ w)
    (ha0 : 0 ≤ a) (ha1 : a < pW) (hb0 : 0 ≤ b) (hb1 : b < pK) :
    (((BitVec.ofNat w a.toNat ^^^ BitVec.ofNat w b.toNat).toNat : ℤ) / pK) = a / pK := by
  rw [BitVec.xor_comm]
  exact int_bitvec_xor_ediv_pow2 hpK hpW hkw hb0 hb1 ha0 ha1

/-- Upper bound `x < 2^31` from `0 ≤ x < 2^32`, `0 ≤ k`, and `¬ (toSigned .w32 x < k)`. -/
theorem lt_half32_of_not_toSigned_w32_lt {k x : ℤ} (hk : (0 : ℤ) ≤ k) (h0 : 0 ≤ x)
    (hlt : x < 4294967296) (hs : ¬ (toSigned .w32 x < k)) : x < (2147483648 : ℤ) :=
  lt_half32_of_le_toSigned_w32 hk h0 hlt (Int.not_lt.mp hs)

/-- Extract `P` from `(toSigned .w32 ((if P then q else -1) % 2^32)) % m < b` when `0 < m` and `b < m`. -/
theorem prop_of_toSigned_w32_ite_neg_one_emod_lt {P : Prop} [Decidable P] {q m b : ℤ}
    (hm : 0 < m) (hb : b < m)
    (h : (toSigned .w32 ((if P then q else (-1 : ℤ)) % 4294967296)) % m < b) : P := by
  by_contra hnp
  rw [ite_eq_right_iff.mpr (fun hp => False.elim (hnp hp))] at h
  have h1 : toSigned .w32 ((-1 : ℤ) % 4294967296) = -1 := by decide
  have h2 : (-1 : ℤ) % m = m - 1 := by
    have hadd : (-1 : ℤ) % m = (-1 + m) % m := (Int.add_emod_right (-1) m).symm
    rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [h1, h2] at h
  omega

/-- Extract `x < u` from `((if 2^31 ≤ x then 0 else 2^32) + x) - 2^32 < u` when `x < 2^31`. -/
theorem int_lt_of_ite_add_sub_lt {x u : ℤ} (hx : x < 2147483648)
    (h : ((if 2147483648 ≤ x then (0 : ℤ) else 4294967296) + x) - 4294967296 < u) :
    x < u := by
  rw [ite_eq_right_iff.mpr (by omega)] at h; omega

/-- Extract `x < u` from `(if 2^31 ≤ x then x - 2^32 else x) < u` when `x < 2^31`. -/
theorem int_lt_of_ite_sub_lt {x u : ℤ} (hx : x < 2147483648)
    (h : (if 2147483648 ≤ x then x - 4294967296 else x) < u) :
    x < u := by
  rw [ite_eq_right_iff.mpr (by omega)] at h; exact h

/-- Strict upper bound `a % d < c` from positive divisor `0 < d` and `d ≤ c`. -/
theorem int_emod_lt_of_pos_le {a d c : ℤ} (hd : 0 < d) (hdc : d ≤ c) : a % d < c :=
  lt_of_lt_of_le (Int.emod_lt_of_pos a hd) hdc

/-- Non-negativity of dividend `x` from `0 < d` and `¬ (toSigned .w32 (x / d) < 0)`. -/
theorem nonneg_of_not_toSigned_w32_ediv_lt_zero {x d : ℤ} (hd : 0 < d)
    (h : ¬ (toSigned .w32 (x / d) < 0)) : 0 ≤ x := by
  by_contra hx
  have hdiv : x / d < 0 := by
    by_contra hge
    have h1 : 0 ≤ d * (x / d) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
    have h3 : d * (x / d) + x % d = x := Int.mul_ediv_add_emod x d
    omega
  have hts : toSigned .w32 (x / d) = x / d := by
    simp only [toSigned, Width.bits]
    exact ite_eq_right_iff.mpr (by omega)
  rw [hts] at h
  omega

/-- Non-negativity of `x` from `0 < d` and `¬ (toSigned .w32 (if P then x / d else 4294967295) < 0)`. -/
theorem nonneg_of_not_toSigned_w32_ite_max_ediv_lt_zero {P : Prop} [Decidable P] {x d : ℤ}
    (hd : 0 < d) (h : ¬ (toSigned .w32 (if P then x / d else (4294967295 : ℤ)) < 0)) : 0 ≤ x := by
  by_cases hP : P
  · simp only [hP, ite_true] at h
    exact nonneg_of_not_toSigned_w32_ediv_lt_zero hd h
  · simp only [hP, ite_false] at h
    exact absurd (by decide : toSigned .w32 (4294967295 : ℤ) < 0) h

/-- Commutativity of integer multiplication under strict upper bound. -/
theorem int_mul_comm_lt {a b c : ℤ} (h : a * b < c) : b * a < c := by
  rwa [Int.mul_comm]

/-- Product equality under equal factors (same order). -/
theorem int_mul_eq_of_eq {a b c d : ℤ} (h1 : a = c) (h2 : b = d) : a * b = c * d := by
  rw [h1, h2]

/-- Product equality under equal factors (commuted order). -/
theorem int_mul_eq_of_eq_comm {a b c d : ℤ} (h1 : a = c) (h2 : b = d) : b * a = c * d := by
  rw [h1, h2, Int.mul_comm]

/-- Collapse expanded signed 32-bit `if 2^31 ≤ x then x - 2^32 else x` when `x < 2^31`. -/
theorem ite_signed32_eq_of_lt {x : ℤ} (h : x < 2147483648) :
    (if 2147483648 ≤ x then x - 4294967296 else x) = x :=
  ite_eq_right_iff.mpr (by omega)

/-- Collapse expanded signed 32-bit `((if 2^31 ≤ x then 0 else 2^32) + x) - 2^32` when `x < 2^31`. -/
theorem ite_signed32_add_sub_eq_of_lt {x : ℤ} (h : x < 2147483648) :
    ((if 2147483648 ≤ x then (0 : ℤ) else 4294967296) + x) - 4294967296 = x := by
  rw [ite_eq_right_iff.mpr (by omega)]; omega

/-- Collapse expanded signed 32-bit `((if 2^31 ≤ x then 0 else 2^32) + x) - 2^32` when `x < 2^32`
and the signed value is nonnegative. -/
theorem ite_signed32_add_sub_eq_of_nonneg {x : ℤ} (hx : x < 4294967296)
    (h0 : 0 ≤ ((if 2147483648 ≤ x then (0 : ℤ) else 4294967296) + x) - 4294967296) :
    ((if 2147483648 ≤ x then (0 : ℤ) else 4294967296) + x) - 4294967296 = x := by
  split_ifs at h0 ⊢ <;> omega

/-- Collapse expanded signed 32-bit `if 2^31 ≤ x then x - 2^32 else x` when `x < 2^32`
and the signed value is nonnegative. -/
theorem ite_signed32_eq_of_nonneg {x : ℤ} (hx : x < 4294967296)
    (h0 : 0 ≤ (if 2147483648 ≤ x then x - 4294967296 else x)) :
    (if 2147483648 ≤ x then x - 4294967296 else x) = x := by
  split_ifs at h0 ⊢ <;> omega

/-- Dual of `lt_half32_of_not_toSigned_w32_lt`: `0 ≤ x → toSigned .w32 x < 0 → 2^31 ≤ x`. -/
theorem ge_half32_of_toSigned_w32_lt_zero {x : ℤ} (h0 : 0 ≤ x)
    (hs : toSigned .w32 x < 0) : (2147483648 : ℤ) ≤ x := by
  simp only [toSigned, Width.bits] at hs
  split_ifs at hs with hge
  · exact hge
  · omega

/-- Collapse expanded signed 32-bit `if 2^31 ≤ x then x - 2^32 else x` when `2^31 ≤ x`. -/
theorem ite_signed32_eq_of_ge {x : ℤ} (h : 2147483648 ≤ x) :
    (if 2147483648 ≤ x then x - 4294967296 else x) = x - 4294967296 :=
  ite_eq_left_iff.mpr (fun hn => absurd h hn)

/-- Collapse expanded signed 32-bit `((if 2^31 ≤ x then 0 else 2^32) + x) - 2^32` when `2^31 ≤ x`. -/
theorem ite_signed32_add_sub_eq_of_ge {x : ℤ} (h : 2147483648 ≤ x) :
    ((if 2147483648 ≤ x then (0 : ℤ) else 4294967296) + x) - 4294967296 = x - 4294967296 := by
  rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; omega

/-- Unwrap `toSigned .w32 (a % 2^32) < toSigned .w32 (b % 2^32)` to `a < b` when `0 ≤ a, b < 2^31`. -/
theorem lt_of_toSigned_w32_emod_lt {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 2147483648) (hb0 : 0 ≤ b) (hb1 : b < 2147483648)
    (h : toSigned .w32 (a % 4294967296) < toSigned .w32 (b % 4294967296)) : a < b := by
  rw [toSigned_w32_emod_of_bounds (by omega) ha1, toSigned_w32_emod_of_bounds (by omega) hb1] at h
  exact h

/-- Unwrap `toSigned .w32 ((a / b) % 2^32) = a / b` for symbolic `b ≥ 0` and `0 ≤ a < 2^31`. -/
theorem toSigned_w32_emod_ediv_of_bounds {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 2147483648) (hb0 : 0 ≤ b) :
    toSigned .w32 ((a / b) % 4294967296) = a / b := by
  have h0 : 0 ≤ a / b := Int.ediv_nonneg ha0 hb0
  exact toSigned_w32_emod_of_bounds (by omega) (int_ediv_lt_of_nonneg_nonneg ha0 hb0 ha1)

/-- Unwrap `(toSigned .w32 ((a / b) % 2^32)) % 2^64 = a / b` for symbolic `b ≥ 0` and `0 ≤ a < 2^31`. -/
theorem toSigned_w32_emod_w64_ediv_of_bounds {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 2147483648) (hb0 : 0 ≤ b) :
    (toSigned .w32 ((a / b) % 4294967296)) % 18446744073709551616 = a / b := by
  have h0 : 0 ≤ a / b := Int.ediv_nonneg ha0 hb0
  have h1 : a / b < 2147483648 := int_ediv_lt_of_nonneg_nonneg ha0 hb0 ha1
  rw [toSigned_w32_emod_of_bounds (by omega) h1, Int.emod_eq_of_lt h0 (by omega)]

/-- Unwrap `toSigned .w32 (a / b) = a / b` for symbolic `b ≥ 0` and `0 ≤ a < 2^31`. -/
theorem toSigned_w32_ediv_of_bounds {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 2147483648) (hb0 : 0 ≤ b) :
    toSigned .w32 (a / b) = a / b :=
  toSigned_w32_of_bounds (by have := Int.ediv_nonneg ha0 hb0; omega) (int_ediv_lt_of_nonneg_nonneg ha0 hb0 ha1)

/-- Strip outer `% m` from `(a / b) % m` when `0 ≤ a < m` and `0 ≤ b`. -/
theorem int_ediv_emod_eq_of_bounds {a b m : ℤ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ham : a < m) : (a / b) % m = a / b :=
  Int.emod_eq_of_lt (Int.ediv_nonneg ha0 hb0) (int_ediv_lt_of_nonneg_nonneg ha0 hb0 ham)

/-- Extract `k ≤ x` from `k ≤ if 2^31 ≤ x then x - 2^32 else x` when `0 ≤ k` and `x < 2^32`. -/
theorem le_of_le_ite_sub {k x : ℤ} (_hk : 0 ≤ k) (_hhi : x < 4294967296)
    (h : k ≤ if 2147483648 ≤ x then x - 4294967296 else x) : k ≤ x := by
  split_ifs at h <;> omega

/-- Extract `k ≤ x` from `k ≤ ((if 2^31 ≤ x then 0 else 2^32) + x) - 2^32` when `0 ≤ k` and `x < 2^32`. -/
theorem le_of_le_ite_add_sub {k x : ℤ} (_hk : 0 ≤ k) (_hhi : x < 4294967296)
    (h : k ≤ ((if 2147483648 ≤ x then (0 : ℤ) else 4294967296) + x) - 4294967296) : k ≤ x := by
  split_ifs at h <;> omega

private theorem nat_and_112_eq_mod_128 (n : ℕ) (hn : n % 16 = 0) : n &&& 112 = n % 128 := by
  change n &&& 112 = n % 2 ^ 7
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi7 : i < 7
  · by_cases hi4 : i < 4
    · have hbit0 : n.testBit i = false := by
        have hd : n = 2 ^ 4 * (n / 16) := by omega
        rw [hd, Nat.testBit_two_pow_mul]; simp [Nat.not_le.mpr hi4]
      have h112f : (112 : ℕ).testBit i = false := by interval_cases i <;> decide
      simp [hbit0, h112f, hi7]
    · have h112t : (112 : ℕ).testBit i = true := by interval_cases i <;> decide
      simp [h112t, hi7]
  · have h112f : (112 : ℕ).testBit i = false :=
      Nat.testBit_lt_two_pow (by
        have : 128 ≤ 2 ^ i := by
          calc (128 : ℕ) = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    simp [h112f, hi7]

/-- For any `0 ≤ x < 2^32` divisible by 16, `(x / 128) * 128 + (x &&& 112) = x`. -/
theorem bv32_and_112_add_div128 {x : ℤ} (h0 : 0 ≤ x) (hhi : x < 4294967296) (h16 : x % 16 = 0) :
    (x / 128) * 128 + (((BitVec.ofNat 32 x.toNat &&& BitVec.ofNat 32 112).toNat : ℤ)) = x := by
  have hto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  have hlt : x.toNat < 4294967296 := by omega
  have h16n : x.toNat % 16 = 0 := by omega
  have hmod : (BitVec.ofNat 32 x.toNat &&& BitVec.ofNat 32 112).toNat = x.toNat &&& 112 := by
    simp [BitVec.toNat_and, Nat.mod_eq_of_lt hlt]
  rw [hmod, nat_and_112_eq_mod_128 x.toNat h16n]
  omega

private theorem nat_swizzle_4bit_div16 (n : ℕ) :
    (((n &&& 240) / 16) ^^^ n) / 16 = n / 16 := by
  have hlt240 : (n &&& 240) / 16 < 16 := by
    have : n &&& 240 ≤ 240 := Nat.and_le_right
    omega
  change (((n &&& 240) / 16) ^^^ n) / 2 ^ 4 = n / 2 ^ 4
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
  have hzero' : ((n &&& 240) / 16).testBit (i + 4) = false :=
    Nat.testBit_lt_two_pow (by
      have : 16 ≤ 2 ^ (i + 4) := by
        calc (16 : ℕ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (i + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  simp [hzero']

private theorem nat_swizzle_4bit_bit (n k : ℕ) (hk : k < 4) :
    ((((n &&& 240) / 16) ^^^ n) / 2 ^ k + (((n &&& 240) / 16) ^^^ n) / 2 ^ (k + 4)) % 2 =
      (n / 2 ^ k) % 2 := by
  have hlt240 : (n &&& 240) / 16 < 16 := by
    have : n &&& 240 ≤ 240 := Nat.and_le_right
    omega
  generalize hm : ((n &&& 240) / 16) ^^^ n = m
  have hlo : (m / 2 ^ k) % 2 = if m.testBit k then 1 else 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; cases h : (m / 2 ^ k) % 2 <;> simp_all
    omega
  have hhi4 : (m / 2 ^ (k + 4)) % 2 = if m.testBit (k + 4) then 1 else 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; cases h : (m / 2 ^ (k + 4)) % 2 <;> simp_all
    omega
  have hq : (n / 2 ^ k) % 2 = if n.testBit k then 1 else 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; cases h : (n / 2 ^ k) % 2 <;> simp_all
    omega
  have hm1 : m.testBit k = (n.testBit (k + 4) ^^ n.testBit k) := by
    rw [← hm]
    change (((n &&& 240) / 2 ^ 4) ^^^ n).testBit k = _
    rw [Nat.testBit_xor, Nat.testBit_div_two_pow, Nat.testBit_and]
    have h240t' : (240 : ℕ).testBit (k + 4) = true := by interval_cases k <;> decide
    simp [h240t']
  have hm2 : m.testBit (k + 4) = n.testBit (k + 4) := by
    rw [← hm, Nat.testBit_xor]
    have hzero : ((n &&& 240) / 16).testBit (k + 4) = false :=
      Nat.testBit_lt_two_pow (by
        have : 16 ≤ 2 ^ (k + 4) := by
          calc (16 : ℕ) = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    simp [hzero]
  have hsum : (m / 2 ^ k + m / 2 ^ (k + 4)) % 2 = ((m / 2 ^ k) % 2 + (m / 2 ^ (k + 4)) % 2) % 2 := by omega
  rw [hsum, hlo, hhi4, hq, hm1, hm2]
  cases n.testBit (k + 4) <;> cases n.testBit k <;> decide

private theorem nat_mod16_bits (n : ℕ) :
    ((((n / 4 % 2) * 4) + ((n / 2 % 2) * 2)) + ((n / 8 % 2) * 8)) + (n % 2) = n % 16 := by
  omega

private theorem nat_swizzle_4bit_inv (n : ℕ) :
    let m : ℕ := ((n &&& 240) / 16) ^^^ n
    (((((m / 64 + m / 4) % 2) * 4) + (((m / 32 + m / 2) % 2) * 2)) + (((m / 8 + m / 128) % 2) * 8)) +
      ((m + m / 16) % 2) = n % 16 := by
  intro m
  have hb0 : (m + m / 16) % 2 = n % 2 := by simpa [m] using nat_swizzle_4bit_bit n 0 (by omega)
  have hb1 : (m / 2 + m / 32) % 2 = n / 2 % 2 := by simpa [m] using nat_swizzle_4bit_bit n 1 (by omega)
  have hb2 : (m / 4 + m / 64) % 2 = n / 4 % 2 := by simpa [m] using nat_swizzle_4bit_bit n 2 (by omega)
  have hb3 : (m / 8 + m / 128) % 2 = n / 8 % 2 := by simpa [m] using nat_swizzle_4bit_bit n 3 (by omega)
  rw [Nat.add_comm (m / 64) (m / 4), Nat.add_comm (m / 32) (m / 2), hb0, hb1, hb2, hb3]
  exact nat_mod16_bits n

/-- 4-bit XOR swizzle upper bits are unchanged: `(((q &&& 240) / 16) ^^^ q) / 16 = q / 16`. -/
theorem swizzle_xor_4bit_div16 {q : ℤ} (h0 : 0 ≤ q) (hhi : q < 4294967296) :
    ((((BitVec.ofNat 32 (((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat)) ^^^
      (BitVec.ofNat 32 q.toNat)).toNat : ℤ)) / 16 = q / 16 := by
  have hto : (q.toNat : ℤ) = q := Int.toNat_of_nonneg h0
  have hlt : q.toNat < 4294967296 := by omega
  have h240 : (BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat = (q.toNat &&& 240) := by
    simp [BitVec.toNat_and, Nat.mod_eq_of_lt hlt]
  have hlt240 : (q.toNat &&& 240) / 16 < 4294967296 := by
    have : q.toNat &&& 240 ≤ 240 := Nat.and_le_right
    omega
  rw [h240]
  have hmod1 : ((((q.toNat &&& 240 : ℕ) : ℤ) / 16) % 4294967296).toNat = (q.toNat &&& 240) / 16 := by omega
  rw [hmod1]
  have hxor : (BitVec.ofNat 32 ((q.toNat &&& 240) / 16) ^^^ BitVec.ofNat 32 q.toNat).toNat =
      ((q.toNat &&& 240) / 16) ^^^ q.toNat := by
    simp [BitVec.toNat_xor, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt240]
  rw [hxor]
  have hnat := nat_swizzle_4bit_div16 q.toNat
  omega

/-- Equality-parameterized form of `swizzle_xor_4bit_div16` (avoids zeta-unfolding `let` vars). -/
theorem swizzle_xor_4bit_div16_eq {s q : ℤ} (h0 : 0 ≤ q) (hhi : q < 4294967296)
    (hs : s = ((((BitVec.ofNat 32 (((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat)) ^^^
      (BitVec.ofNat 32 q.toNat)).toNat : ℤ))) :
    s / 16 = q / 16 := by
  subst hs; exact swizzle_xor_4bit_div16 h0 hhi

/-- 4-bit XOR swizzle self-inverse: bit-by-bit XOR of low 4 bits and bits 4..7 recovers `q % 16`. -/
theorem swizzle_xor_4bit_inv {q : ℤ} (h0 : 0 ≤ q) (hhi : q < 4294967296) :
    let s : ℤ :=
      ((((BitVec.ofNat 32 (((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat)) ^^^
        (BitVec.ofNat 32 q.toNat)).toNat : ℤ))
    (((((s / 64 + s / 4) % 2) * 4) + (((s / 32 + s / 2) % 2) * 2)) + (((s / 8 + s / 128) % 2) * 8)) + ((s + s / 16) % 2) = q % 16 := by
  intro s
  have hto : (q.toNat : ℤ) = q := Int.toNat_of_nonneg h0
  have hlt : q.toNat < 4294967296 := by omega
  have h240 : (BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat = (q.toNat &&& 240) := by
    simp [BitVec.toNat_and, Nat.mod_eq_of_lt hlt]
  have hlt240 : (q.toNat &&& 240) / 16 < 4294967296 := by
    have : q.toNat &&& 240 ≤ 240 := Nat.and_le_right
    omega
  have hs_nat : s = ((((q.toNat &&& 240) / 16) ^^^ q.toNat : ℕ) : ℤ) := by
    show ((((BitVec.ofNat 32 (((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat)) ^^^
      (BitVec.ofNat 32 q.toNat)).toNat : ℤ)) = _
    rw [h240]
    have hmod1 : ((((q.toNat &&& 240 : ℕ) : ℤ) / 16) % 4294967296).toNat = (q.toNat &&& 240) / 16 := by omega
    rw [hmod1]
    simp [BitVec.toNat_xor, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt240]
  rw [hs_nat]
  have hnat := nat_swizzle_4bit_inv q.toNat
  dsimp only at hnat
  have hcast : ∀ m : ℕ,
      ((((((m : ℤ) / 64 + (m : ℤ) / 4) % 2) * 4) + (((m : ℤ) / 32 + (m : ℤ) / 2) % 2) * 2) +
        ((((m : ℤ) / 8 + (m : ℤ) / 128) % 2) * 8)) + (((m : ℤ) + (m : ℤ) / 16) % 2) =
      ((((((m / 64 + m / 4) % 2) * 4) + (((m / 32 + m / 2) % 2) * 2)) + (((m / 8 + m / 128) % 2) * 8)) +
        ((m + m / 16) % 2) : ℕ) := by
    intro m
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_emod, Int.natCast_ediv]
    rfl
  rw [hcast, hnat]
  omega

/-- Left-associated additive form of `swizzle_xor_4bit_inv`. -/
theorem swizzle_xor_4bit_inv_add {x q : ℤ} (h0 : 0 ≤ q) (hhi : q < 4294967296) :
    let s : ℤ :=
      ((((BitVec.ofNat 32 (((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat)) ^^^
        (BitVec.ofNat 32 q.toNat)).toNat : ℤ))
    ((((x + (((s / 64 + s / 4) % 2) * 4)) + (((s / 32 + s / 2) % 2) * 2)) + (((s / 8 + s / 128) % 2) * 8)) + ((s + s / 16) % 2)) =
      x + q % 16 := by
  intro s
  have h := swizzle_xor_4bit_inv h0 hhi
  change _ = q % 16 at h
  linarith [h]

/-- Equality-parameterized additive form of `swizzle_xor_4bit_inv` (avoids zeta-unfolding `let` vars). -/
theorem swizzle_xor_4bit_inv_add_eq {x s q : ℤ} (h0 : 0 ≤ q) (hhi : q < 4294967296)
    (hs : s = ((((BitVec.ofNat 32 (((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat)) ^^^
      (BitVec.ofNat 32 q.toNat)).toNat : ℤ))) :
    ((((x + (((s / 64 + s / 4) % 2) * 4)) + (((s / 32 + s / 2) % 2) * 2)) + (((s / 8 + s / 128) % 2) * 8)) + ((s + s / 16) % 2)) =
      x + q % 16 := by
  subst hs; exact swizzle_xor_4bit_inv_add h0 hhi

/-- Eliminate a redundant `extExp a / d ≤ 0` branch on `c` vs `(extExp a * b) / d + c` when `0 ≤ d`. -/
theorem ite_extExp_div_le_zero_add {a : ExtReal ℝ} {b c d : ℝ} (hd : 0 ≤ d) :
    (if extExp a / d ≤ (0 : ℝ) then c else (extExp a * b) / d + c) = (extExp a * b) / d + c := by
  split_ifs with h
  · have ha : 0 ≤ extExp a := extExp_nonneg a
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      have ha0 : extExp a = 0 := le_antisymm (by nlinarith [div_nonneg ha hd, mul_div_cancel₀ (extExp a) hd0]) ha
      simp [ha0]
  · rfl

/-- Commuted variant of `ite_extExp_div_le_zero_add`: `c + (extExp a * b) / d`. -/
theorem ite_extExp_div_le_zero_add_right {a : ExtReal ℝ} {b c d : ℝ} (hd : 0 ≤ d) :
    (if extExp a / d ≤ (0 : ℝ) then c else c + (extExp a * b) / d) = c + (extExp a * b) / d := by
  simpa [add_comm] using ite_extExp_div_le_zero_add (a := a) (b := b) (c := c) hd

/-- Merge a single unrolled tail element `f n / d` into `(∑ j ∈ Ico 0 n, f j) / d` when `0 ≤ n`. -/
theorem div_add_sum_Ico_div_eq_succ {f : ℤ → ℝ} {n : ℤ} {d : ℝ} (hn : 0 ≤ n) :
    (f n / d) + (∑ j ∈ Finset.Ico (0 : ℤ) n, f j) / d =
      (∑ j ∈ Finset.Ico (0 : ℤ) (n + 1), f j) / d := by
  have h1 : Finset.Ico n (n + 1) = {n} := by ext x; simp; omega
  rw [← add_div, add_comm, ← finset_sum_Ico_consecutive_int hn (by omega : n ≤ n + 1) f, h1, Finset.sum_singleton]

/-- Commuted variant of `div_add_sum_Ico_div_eq_succ`: `(∑ j ∈ Ico 0 n, f j) / d + f n / d`. -/
theorem sum_Ico_div_add_div_eq_succ {f : ℤ → ℝ} {n : ℤ} {d : ℝ} (hn : 0 ≤ n) :
    (∑ j ∈ Finset.Ico (0 : ℤ) n, f j) / d + (f n / d) =
      (∑ j ∈ Finset.Ico (0 : ℤ) (n + 1), f j) / d := by
  rw [add_comm]; exact div_add_sum_Ico_div_eq_succ hn

/-- From `0 ≤ k`, `x < 2^32`, and `k ≤ toSigned .w32 x`, deduce `x < 2^31` (no `0 ≤ x` needed). -/
theorem lt_half32_of_le_toSigned_w32_hi {x k : ℤ} (hk : 0 ≤ k) (hhi : x < 4294967296)
    (hle : k ≤ PtxSem.Semantics.toSigned .w32 x) : x < 2147483648 := by
  simp only [PtxSem.Semantics.toSigned, PtxSem.Semantics.Width.bits] at hle
  split_ifs at hle <;> omega

/-- From `¬ toSigned .w32 (if c then a else 4294967295) < 0` (i.e. sentinel `-1` excluded), deduce `c`. -/
theorem cond_of_not_toSigned_w32_ite_neg1_lt_zero {c : Prop} [Decidable c] {a : ℤ}
    (h : ¬ PtxSem.Semantics.toSigned .w32 (if c then a else (4294967295 : ℤ)) < (0 : ℤ)) : c := by
  by_contra hc
  simp [hc, toSigned_w32] at h

/-- Extract `x < k` from `(if 2^31 ≤ x then x - 2^32 else x) < k` when `x < 2^31`. -/
theorem lt_of_ite_sub_lt {x k : ℤ} (hx : x < 2147483648)
    (h : (if 2147483648 ≤ x then x - 4294967296 else x) < k) : x < k := by
  split_ifs at h <;> omega

/-- Euclidean division identity `(x / a) % (b * c) / b = (x / (a * b)) % c` for `a, b, c > 0`. -/
theorem int_ediv_emod_ediv_eq {x a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (x / a) % (b * c) / b = (x / (a * b)) % c := by
  have h1 : x / (a * b) = (x / a) / b := by
    have hab : 0 < a * b := mul_pos ha hb
    have hq := Int.emod_add_mul_ediv x (a * b)
    have hlo := Int.emod_nonneg x (ne_of_gt hab)
    have hhi := Int.emod_lt_of_pos x hab
    have hr := Int.emod_add_mul_ediv (x % (a * b)) a
    have hrlo := Int.emod_nonneg (x % (a * b)) (ne_of_gt ha)
    have hrhi := Int.emod_lt_of_pos (x % (a * b)) ha
    have hxa : x / a = b * (x / (a * b)) + (x % (a * b)) / a := by
      have hdecomp : x = a * (b * (x / (a * b)) + (x % (a * b)) / a) + (x % (a * b)) % a := by linarith
      conv_lhs => rw [hdecomp]
      rw [Int.mul_add_ediv_left _ _ (ne_of_gt ha), Int.ediv_eq_zero_of_lt hrlo hrhi, add_zero]
    rw [hxa, Int.mul_add_ediv_left _ _ (ne_of_gt hb)]
    have hdivlt : (x % (a * b)) / a < b := (Int.ediv_lt_iff_lt_mul ha).mpr (by linarith)
    have hdivnn : 0 ≤ (x % (a * b)) / a := Int.ediv_nonneg hlo (le_of_lt ha)
    rw [Int.ediv_eq_zero_of_lt hdivnn hdivlt, add_zero]
  rw [h1]
  set q := x / a
  have hbc : 0 < b * c := mul_pos hb hc
  have hq := Int.emod_add_mul_ediv q (b * c)
  have hdiv : q / b = c * (q / (b * c)) + q % (b * c) / b := by
    have hdecomp : q = b * (c * (q / (b * c))) + q % (b * c) := by linarith
    conv_lhs => rw [hdecomp]
    rw [Int.mul_add_ediv_left _ _ (ne_of_gt hb)]
  have hlt : q % (b * c) / b < c := (Int.ediv_lt_iff_lt_mul hb).mpr (by linarith [Int.emod_lt_of_pos q hbc])
  have hnn : 0 ≤ q % (b * c) / b := Int.ediv_nonneg (Int.emod_nonneg q (ne_of_gt hbc)) (le_of_lt hb)
  rw [hdiv, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hnn hlt]

/-- Bit-slice specialization of `int_ediv_emod_ediv_eq` for `16 = 8 * 2`. -/
theorem int_ediv_emod_16_ediv_8 (x a : ℤ) (ha : 0 < a) :
    (x / a) % 16 / 8 = (x / (a * 8)) % 2 :=
  int_ediv_emod_ediv_eq (b := 8) (c := 2) ha (by norm_num) (by norm_num)

/-- Bit-slice specialization of `int_ediv_emod_ediv_eq` for `16 = 4 * 4`. -/
theorem int_ediv_emod_16_ediv_4 (x a : ℤ) (ha : 0 < a) :
    (x / a) % 16 / 4 = (x / (a * 4)) % 4 :=
  int_ediv_emod_ediv_eq (b := 4) (c := 4) ha (by norm_num) (by norm_num)

/-- Bit-slice specialization of `int_ediv_emod_ediv_eq` for `16 = 2 * 8`. -/
theorem int_ediv_emod_16_ediv_2 (x a : ℤ) (ha : 0 < a) :
    (x / a) % 16 / 2 = (x / (a * 2)) % 8 :=
  int_ediv_emod_ediv_eq (b := 2) (c := 8) ha (by norm_num) (by norm_num)

/-- 4-bit XOR swizzle upper bits with `* 4` byte-offset scaling: `(swiz * 4) / 64 = q / 16`. -/
theorem swizzle_xor_4bit_mul4_div64_eq {s q : ℤ} (hq0 : 0 ≤ q) (hqhi : q < 4294967296)
    (hs : s = ((BitVec.ofNat 32 ((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat ^^^ BitVec.ofNat 32 q.toNat).toNat : ℤ) * 4) :
    s / 64 = q / 16 := by
  have h0 := swizzle_xor_4bit_div16 hq0 hqhi
  rw [hs]; omega

/-- 4-bit XOR unswizzle in `(b0, b3, b2, b1)` summand order. -/
theorem swizzle_xor_4bit_inv_add_b0321_eq {x s q : ℤ} (hq0 : 0 ≤ q) (hqhi : q < 4294967296)
    (hs : s = ((BitVec.ofNat 32 ((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat ^^^ BitVec.ofNat 32 q.toNat).toNat : ℤ)) :
    ((((x + (s + s / 16) % 2) + ((s / 8 + s / 128) % 2) * 8) +
      ((s / 64 + s / 4) % 2) * 4) +
     ((s / 32 + s / 2) % 2) * 2) = x + q % 16 := by
  have h := swizzle_xor_4bit_inv_add_eq (x := x) hq0 hqhi hs
  omega

/-- 4-bit XOR unswizzle in `(b0, b3, b2, b1)` order with inner `% 4` / `% 8` reductions. -/
theorem swizzle_xor_4bit_inv_add_b0321_mod_eq {x s q : ℤ} (hq0 : 0 ≤ q) (hqhi : q < 4294967296)
    (hs : s = ((BitVec.ofNat 32 ((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat ^^^ BitVec.ofNat 32 q.toNat).toNat : ℤ)) :
    ((((x + (s + s / 16) % 2) + ((s / 8 + s / 128) % 2) * 8) +
      (((s / 64) % 4 + (s / 4) % 4) % 2) * 4) +
     (((s / 32) % 8 + (s / 2) % 8) % 2) * 2) = x + q % 16 := by
  have h := swizzle_xor_4bit_inv_add_b0321_eq (x := x) hq0 hqhi hs
  have h2 : ((s / 64) % 4 + (s / 4) % 4) % 2 = (s / 64 + s / 4) % 2 := by omega
  have h1 : ((s / 32) % 8 + (s / 2) % 8) % 2 = (s / 32 + s / 2) % 2 := by omega
  rw [h2, h1]; exact h

/-- 4-bit XOR unswizzle in `(b0, b3, b2, b1)` order on `* 4` byte-scaled `s` with `% 4` / `% 8`. -/
theorem swizzle_xor_4bit_inv_add_mul4_b0321_mod_eq {x s q : ℤ} (hq0 : 0 ≤ q) (hqhi : q < 4294967296)
    (hs : s = ((BitVec.ofNat 32 ((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat ^^^ BitVec.ofNat 32 q.toNat).toNat : ℤ) * 4) :
    ((((x + (s / 4 + s / 64) % 2) + ((s / 32 + s / 512) % 2) * 8) +
      (((s / 256) % 4 + (s / 16) % 4) % 2) * 4) +
     (((s / 128) % 8 + (s / 8) % 8) % 2) * 2) = x + q % 16 := by
  set s0 : ℤ := ((BitVec.ofNat 32 ((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat ^^^ BitVec.ofNat 32 q.toNat).toNat : ℤ)
  have h := swizzle_xor_4bit_inv_add_b0321_eq (x := x) (s := s0) hq0 hqhi rfl
  rw [hs]
  have h0 : (s0 * 4 / 4 + s0 * 4 / 64) % 2 = (s0 + s0 / 16) % 2 := by omega
  have h3 : (s0 * 4 / 32 + s0 * 4 / 512) % 2 = (s0 / 8 + s0 / 128) % 2 := by omega
  have h2 : ((s0 * 4 / 256) % 4 + (s0 * 4 / 16) % 4) % 2 = (s0 / 64 + s0 / 4) % 2 := by omega
  have h1 : ((s0 * 4 / 128) % 8 + (s0 * 4 / 8) % 8) % 2 = (s0 / 32 + s0 / 2) % 2 := by omega
  rw [h0, h3, h2, h1]; exact h

/-- 4-bit XOR unswizzle in `(b0, b3, b2, b1)` order on `* 4` byte-scaled `s` with `% 16` slices. -/
theorem swizzle_xor_4bit_inv_add_mul4_mod16_eq {x s q : ℤ} (hq0 : 0 ≤ q) (hqhi : q < 4294967296)
    (hs : s = ((BitVec.ofNat 32 ((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat ^^^ BitVec.ofNat 32 q.toNat).toNat : ℤ) * 4) :
    ((((x + (s / 4 + s / 64) % 2) + ((((s / 4) % 16) / 8 + ((s / 64) % 16) / 8) % 2) * 8) +
      ((((s / 64) % 16) / 4 + ((s / 4) % 16) / 4) % 2) * 4) +
     ((((s / 64) % 16) / 2 + ((s / 4) % 16) / 2) % 2) * 2) = x + q % 16 := by
  set s0 : ℤ := ((BitVec.ofNat 32 ((((BitVec.ofNat 32 q.toNat &&& BitVec.ofNat 32 240).toNat : ℤ) / 16) % 4294967296).toNat ^^^ BitVec.ofNat 32 q.toNat).toNat : ℤ)
  have h := swizzle_xor_4bit_inv_add_b0321_eq (x := x) (s := s0) hq0 hqhi rfl
  rw [hs]
  have h0 : (s0 * 4 / 4 + s0 * 4 / 64) % 2 = (s0 + s0 / 16) % 2 := by omega
  have h3 : ((s0 * 4 / 4 % 16) / 8 + (s0 * 4 / 64 % 16) / 8) % 2 = (s0 / 8 + s0 / 128) % 2 := by
    have a : s0 * 4 / 4 = s0 := by omega
    have b : s0 * 4 / 64 = s0 / 16 := by omega
    rw [a, b, int_ediv_emod_16_ediv_8 s0 16 (by norm_num)]; omega
  have h2 : ((s0 * 4 / 64 % 16) / 4 + (s0 * 4 / 4 % 16) / 4) % 2 = (s0 / 64 + s0 / 4) % 2 := by
    have a : s0 * 4 / 4 = s0 := by omega
    have b : s0 * 4 / 64 = s0 / 16 := by omega
    rw [a, b, int_ediv_emod_16_ediv_4 s0 16 (by norm_num)]; omega
  have h1 : ((s0 * 4 / 64 % 16) / 2 + (s0 * 4 / 4 % 16) / 2) % 2 = (s0 / 32 + s0 / 2) % 2 := by
    have a : s0 * 4 / 4 = s0 := by omega
    have b : s0 * 4 / 64 = s0 / 16 := by omega
    rw [a, b, int_ediv_emod_16_ediv_2 s0 16 (by norm_num)]; omega
  rw [h0, h3, h2, h1]; exact h

/-- O(1) non-negativity of `x % 2^32`. -/
theorem int_mod32_nonneg (x : ℤ) : (0 : ℤ) ≤ x % 4294967296 :=
  Int.emod_nonneg x (by norm_num)

/-- O(1) upper bound of `x % 2^32`. -/
theorem int_mod32_lt (x : ℤ) : x % 4294967296 < 4294967296 :=
  Int.emod_lt_of_pos x (by norm_num)

/-- O(1) non-negativity of `x % 16`. -/
theorem int_mod16_nonneg (x : ℤ) : (0 : ℤ) ≤ x % 16 :=
  Int.emod_nonneg x (by norm_num)

/-- O(1) upper bound of `x % 16`. -/
theorem int_mod16_lt (x : ℤ) : x % 16 < 16 :=
  Int.emod_lt_of_pos x (by norm_num)

/-- Low 4 bits of `(a + r) % 2^32` when `a` is 16-aligned and `0 ≤ r < 16`. -/
theorem int_add_mod32_mod16_of_mod16_zero {a r : ℤ}
    (ha16 : a % 16 = 0) (hr0 : 0 ≤ r) (hr16 : r < 16) :
    (a + r) % 4294967296 % 16 = r := by
  omega

/-- Upper bits of `(a + r) % 2^32` divided by 16 when `a` is 16-aligned in `[0, 2^32)` and `0 ≤ r < 16`. -/
theorem int_add_mod32_div16_of_mod16_zero {a r : ℤ}
    (ha0 : 0 ≤ a) (hahi : a < 4294967296) (ha16 : a % 16 = 0)
    (hr0 : 0 ≤ r) (hr16 : r < 16) :
    (a + r) % 4294967296 / 16 = a / 16 := by
  omega

/-- Implicit-`Decidable` elimination of redundant `ite` under `¬ p ∧ ... ≤ c` (avoids `Decidable` synthesis unfolding `let`s). -/
theorem not_and_ite_le {p : Prop} {d : Decidable p} {a b c : ℝ} :
    (¬ p ∧ (@ite ℝ p d a b) ≤ c) ↔ (¬ p ∧ b ≤ c) := by
  cases d with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

/-- Implicit-`Decidable` collapse of `if p then a else if p then a else b`. -/
theorem ite_else_ite_same {α : Sort*} {p : Prop} {d1 d2 : Decidable p} (a b : α) :
    (@ite α p d1 a (@ite α p d2 a b)) = (@ite α p d1 a b) := by
  cases d1 <;> cases d2 <;> simp_all

/-- Implicit-`Decidable` right-addition distribution over `ite` on `ℝ` (avoids `Decidable` synthesis unfolding `let`s). -/
theorem ite_add_dec {p : Prop} {d : Decidable p} (a b c : ℝ) :
    (@ite ℝ p d a b) + c = @ite ℝ p d (a + c) (b + c) := by
  cases d <;> rfl

/-- Reassociate `a * b = (c * d) / e` when `a = c / e` and `b = d` (works when `a` is a `let`-bound quotient). -/
theorem mul_eq_mul_div_of_eq_div {a b c d e : ℝ} (h1 : a = c / e) (h2 : b = d) :
    a * b = (c * d) / e := by
  rw [h1, h2, div_mul_eq_mul_div]

/-- Exact division reduction for masked 32-bit `BitVec` under `toSigned .w64` + `Int.tdiv` + `% 2^64`.
Law: `Nat.and_le_right`, `Int.tdiv_eq_ediv_of_nonneg`, `Int.emod_eq_of_lt`. -/
theorem int_tdiv_toSigned_w64_bv_and_emod_w64 {n : ℕ} {d : ℤ} (x : BitVec 32)
    (hd : 0 < d) :
    (Int.tdiv (toSigned .w64 ((x &&& BitVec.ofNat 32 n).toNat : ℤ)) d) % 18446744073709551616 =
    ((x &&& BitVec.ofNat 32 n).toNat : ℤ) / d := by
  have h0 : (0 : ℤ) ≤ ((x &&& BitVec.ofNat 32 n).toNat : ℤ) := Int.natCast_nonneg _
  have hlt : ((x &&& BitVec.ofNat 32 n).toNat : ℤ) < 4294967296 := by
    exact_mod_cast (x &&& BitVec.ofNat 32 n).isLt
  have hts : toSigned .w64 ((x &&& BitVec.ofNat 32 n).toNat : ℤ) = ((x &&& BitVec.ofNat 32 n).toNat : ℤ) := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  rw [hts, Int.tdiv_eq_ediv_of_nonneg h0]
  have hdiv_lo : (0 : ℤ) ≤ ((x &&& BitVec.ofNat 32 n).toNat : ℤ) / d := Int.ediv_nonneg h0 (by omega)
  have hdiv_hi : ((x &&& BitVec.ofNat 32 n).toNat : ℤ) / d < 18446744073709551616 := by
    have := Int.ediv_le_self d h0; omega
  exact Int.emod_eq_of_lt hdiv_lo hdiv_hi

/-- Nonnegativity of clamping negative integers to zero. -/
theorem int_nonneg_ite_lt_zero (x : ℤ) : (0 : ℤ) ≤ if x < 0 then 0 else x := by
  split_ifs <;> omega

/-- Clamping negative integers to zero and taking `max · 0` equals `max 0 ·`. -/
theorem int_max_ite_lt_zero (x : ℤ) : max (if x < 0 then 0 else x) 0 = max 0 x := by
  split_ifs <;> omega

/-- Symmetric form `max 0 (if x < 0 then 0 else x) = max 0 x`. -/
theorem int_max_zero_ite_lt_zero (x : ℤ) : max 0 (if x < 0 then 0 else x) = max 0 x := by
  split_ifs <;> omega

/-- Congruence on `Finset.sum` over `Finset.Ico` keeping the LHS bounds in the body's hypotheses,
matching `equalBy`'s `reduceSameBounds` binder context. -/
theorem finset_sum_Ico_congr_lhs {α : Type*} [AddCommMonoid α] {a₁ b₁ a₂ b₂ : ℤ} {f g : ℤ → α}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hfg : ∀ x, a₁ ≤ x → x < b₁ → f x = g x) :
    ∑ x ∈ Finset.Ico a₁ b₁, f x = ∑ x ∈ Finset.Ico a₂ b₂, g x := by
  subst ha; subst hb
  exact Finset.sum_congr rfl fun x hx => hfg x (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2

/-- Congruence on two-sided `ite` keeping the LHS condition in the branch hypotheses,
matching `equalBy`'s `choiceSplit` given context. -/
theorem ite_congr_iff_lhs {α : Type*} {p q : Prop} [Decidable p] [Decidable q] {a b c d : α}
    (hpq : p ↔ q) (ht : p → a = b) (he : ¬p → c = d) :
    (if p then a else c) = (if q then b else d) := by
  by_cases hp : p
  · simp [hp, hpq.mp hp, ht hp]
  · simp [hp, mt hpq.mpr hp, he hp]

/-- One-sided `ite` split on the RHS (`x = if p then a else b`), matching `equalBy`'s `choiceSplit`. -/
theorem eq_ite_of_pos_neg {α : Type*} {p : Prop} [Decidable p] {x a b : α}
    (ht : p → x = a) (he : ¬p → x = b) : x = (if p then a else b) := by
  by_cases hp : p <;> simp [hp, ht, he]

/-- One-sided `ite` split on the LHS (`(if p then a else b) = y`), matching `equalBy`'s `choiceSplit`. -/
theorem ite_eq_of_pos_neg {α : Type*} {p : Prop} [Decidable p] {a b y : α}
    (ht : p → a = y) (he : ¬p → b = y) : (if p then a else b) = y := by
  by_cases hp : p <;> simp [hp, ht, he]

/-- Suffix-masked `Finset.Ico 0 n` sum shift when `0 ≤ D` and `D ≤ n` are already known. -/
theorem finset_sum_Ico_ite_ge_shift_of_le {n D : ℤ} {f : ℤ → ℝ} (h0 : 0 ≤ D) (hle : D ≤ n) :
    (∑ j ∈ Finset.Ico 0 n, if D ≤ j then f j else (0 : ℝ)) =
      ∑ j ∈ Finset.Ico 0 (n - D), f (D + j) := by
  rw [finset_sum_Ico_ite_ge_shift, max_eq_right h0, min_eq_right hle]

/-- Witness for unused-variable guard `a + x < b`: `a + (b - a - 1) < b`. -/
theorem add_sub_sub_one_lt (a b : ℤ) : a + (b - a - 1) < b := by omega

/-- Witness for unused-variable guard `x + a < b`: `(b - a - 1) + a < b`. -/
theorem sub_sub_one_add_lt (a b : ℤ) : (b - a - 1) + a < b := by omega

/-- Split a masked `Finset.Ico` sum at a prefix bound when `P j ↔ j < k` on `[lo, hi)`. -/
theorem finset_sum_Ico_ite_iff_lt {lo hi k : ℤ} {P : ℤ → Prop} {inst : DecidablePred P}
    {f : ℤ → ℝ}
    (hiff : ∀ j, lo ≤ j → j < hi → (P j ↔ j < k)) :
    (∑ j ∈ Finset.Ico lo hi, @ite ℝ (P j) (inst j) (f j) 0) =
    ∑ j ∈ Finset.Ico lo (min hi (max lo k)), f j := by
  have h1 : (∑ j ∈ Finset.Ico lo hi, @ite ℝ (P j) (inst j) (f j) 0) =
      ∑ j ∈ Finset.Ico lo hi, if j < k then f j else 0 :=
    Finset.sum_congr rfl fun j hj => by
      have hmem := Finset.mem_Ico.mp hj
      by_cases hlt : j < k
      · have hp : P j := (hiff j hmem.1 hmem.2).mpr hlt
        simp only [hp, hlt, ↓reduceIte]
      · have hnp : ¬ P j := mt (hiff j hmem.1 hmem.2).mp hlt
        simp only [hnp, hlt, ↓reduceIte]
  rw [h1]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · have hmem := Finset.mem_Ico.mp hj
    exact Finset.mem_Ico.mpr ⟨hmem.1, lt_of_lt_of_le hmem.2 (min_le_left hi _)⟩
  · simp only [Finset.mem_sdiff, Finset.mem_Ico] at hj
    have hnot : ¬ (j < k) := by omega
    simp only [hnot, ↓reduceIte]
  · simp only [Finset.mem_Ico] at hj
    have hlt : j < k := by omega
    simp only [hlt, ↓reduceIte]

/-- Restrict a masked `Finset.Ico` supremum over `ExtReal ℝ` to the subinterval `[max lo a, min hi b)`
when `P j ↔ a ≤ j ∧ j < b` on `[lo, hi)`. -/
theorem finset_sup_Ico_ite_iff_interval {lo hi a b : ℤ} {P : ℤ → Prop} {inst : DecidablePred P}
    {f : ℤ → ExtReal ℝ}
    (hiff : ∀ j, lo ≤ j → j < hi → (P j ↔ a ≤ j ∧ j < b)) :
    ((Finset.Ico lo hi).sup fun j => @ite (ExtReal ℝ) (P j) (inst j) (f j) ⊥) =
    (Finset.Ico (max lo a) (min hi b)).sup f := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    have hmem := Finset.mem_Ico.mp hj
    by_cases hp : P j
    · simp only [hp, ↓reduceIte]
      have hab := (hiff j hmem.1 hmem.2).mp hp
      exact Finset.le_sup (f := f) (Finset.mem_Ico.mpr ⟨max_le hmem.1 hab.1, lt_min hmem.2 hab.2⟩)
    · simp only [hp, ↓reduceIte, bot_le]
  · refine Finset.sup_le fun j hj => ?_
    have hmem := Finset.mem_Ico.mp hj
    have hlo : lo ≤ j := le_trans (le_max_left lo a) hmem.1
    have ha : a ≤ j := le_trans (le_max_right lo a) hmem.1
    have hhi : j < hi := lt_of_lt_of_le hmem.2 (min_le_left hi b)
    have hb : j < b := lt_of_lt_of_le hmem.2 (min_le_right hi b)
    have hp : P j := (hiff j hlo hhi).mpr ⟨ha, hb⟩
    have hle := Finset.le_sup (f := fun j => @ite (ExtReal ℝ) (P j) (inst j) (f j) ⊥)
      (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)
    simpa only [hp, ↓reduceIte] using hle

/-- Instance-agnostic one-sided `ite` split on the LHS (`@ite α p inst a b = y`). -/
theorem ite_eq_of_pos_neg_inst {α : Sort*} {p : Prop} {inst : Decidable p} {a b y : α}
    (ht : p → a = y) (he : ¬p → b = y) : @ite α p inst a b = y := by
  cases inst with
  | isFalse h => exact he h
  | isTrue h => exact ht h

/-- Instance-agnostic `ite` on `Prop` equivalence to disjunction `(P ∧ A) ∨ (¬P ∧ B)`. -/
theorem ite_prop_eq_or_inst {P A B : Prop} {inst : Decidable P} :
    (@ite Prop P inst A B) = ((P ∧ A) ∨ (¬ P ∧ B)) := by
  apply propext
  cases inst with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

/-- General dead-branch elimination: if `f a = v`, then `¬ (f (if C then a else b) = v) ∧ C` is `False`
because under `C` the inner conditional evaluates to `a`. -/
theorem recon_not_app_ite_eq_and_false {α β : Sort*} {C : Prop} {inst : Decidable C}
    (f : α → β) (a b : α) (v : β) (h : f a = v) :
    (¬ (f (@ite α C inst a b) = v) ∧ C) ↔ False := by
  constructor
  · rintro ⟨hNe, hC⟩
    apply hNe
    cases inst with
    | isTrue _ => exact h
    | isFalse hN => exact absurd hC hN
  · exact False.elim

/-- Specialization of `recon_not_app_ite_eq_and_false` to `toSigned .w32` on unsigned `-1` (`2^32 - 1`),
which appears in PTX `setp`/`selp` guard encodings of optional pointer offsets. -/
theorem recon_not_toSigned_w32_ite_and_false {C : Prop} {inst : Decidable C} (e : ℤ) :
    (¬ (toSigned .w32 (@ite ℤ C inst (4294967295 : ℤ) e) = (-1 : ℤ)) ∧ C) ↔ False :=
  recon_not_app_ite_eq_and_false (toSigned .w32) 4294967295 e (-1) (by
    rw [toSigned_w32_of_ge (by omega)]; omega)

/-- Complementary split-sum collapse: `(if p then a else a + b) + (if p then b else 0) = a + b`. -/
theorem recon_ite_add_complement {p : Prop} {inst1 inst2 : Decidable p} (a b : ℤ) :
    @ite ℤ p inst1 a (a + b) + @ite ℤ p inst2 b 0 = a + b := by
  cases inst1 <;> cases inst2 <;> simp_all <;> ring

/-- Swapped complementary split-sum collapse: `(if p then a + b else a) + (if p then 0 else b) = a + b`. -/
theorem recon_ite_add_complement_swap {p : Prop} {inst1 inst2 : Decidable p} (a b : ℤ) :
    @ite ℤ p inst1 (a + b) a + @ite ℤ p inst2 0 b = a + b := by
  cases inst1 <;> cases inst2 <;> simp_all <;> ring

/-- Signed 32-bit modular subtraction without overflow: when `a, b ∈ [0, 2^32)` and
`toSigned .w32 a - toSigned .w32 b ∈ [-2^31, 2^31)`, `toSigned .w32 ((a - b) % 2^32) = toSigned .w32 a - toSigned .w32 b`. -/
theorem toSigned_w32_sub_emod_eq (a b : ℤ)
    (ha0 : (0 : ℤ) ≤ a) (ha1 : a < (4294967296 : ℤ))
    (hb0 : (0 : ℤ) ≤ b) (hb1 : b < (4294967296 : ℤ))
    (hd0 : (-2147483648 : ℤ) ≤ toSigned .w32 a - toSigned .w32 b)
    (hd1 : toSigned .w32 a - toSigned .w32 b < (2147483648 : ℤ)) :
    toSigned .w32 ((a - b) % (4294967296 : ℤ)) = toSigned .w32 a - toSigned .w32 b := by
  simp only [toSigned_w32] at *
  split_ifs at * <;> omega

/-- Nested same-condition `ite` inside an `else` branch:
`(if p then t else (((if p then a else 0) + m1) - (if p then b else m2)) % M) = (if p then t else (m1 - m2) % M)`. -/
theorem recon_ite_else_sub_zero {p : Prop} {inst1 inst2 inst3 : Decidable p} {t a b m1 m2 M : ℤ} :
    (@ite ℤ p inst1 t ((((@ite ℤ p inst2 a (0 : ℤ)) + m1) - (@ite ℤ p inst3 b m2)) % M)) =
    (@ite ℤ p inst1 t ((m1 - m2) % M)) := by
  by_cases hp : p <;> simp [hp]

/-- Nested same-condition `ite` inside an `else` subtraction:
`(if p then t else (m1 - (if p then a else m2)) % M) = (if p then t else (m1 - m2) % M)`. -/
theorem recon_ite_else_sub_m1 {p : Prop} {inst1 inst2 : Decidable p} {t a m1 m2 M : ℤ} :
    (@ite ℤ p inst1 t ((m1 - (@ite ℤ p inst2 a m2)) % M)) =
    (@ite ℤ p inst1 t ((m1 - m2) % M)) := by
  by_cases hp : p <;> simp [hp]

/-- Rotate a trailing `+ 4` pointer offset to the front of a sum: `((a + b) + 4) = ((4 + a) + b)`. -/
theorem recon_add_add_four (a b : ℤ) : ((a + b) + (4 : ℤ)) = (((4 : ℤ) + a) + b) := by
  omega

/-- Dependent propositional congruence for `And`: passes `A` as a hypothesis when proving `B = B'`. -/
theorem prop_and_eq_of_eq_imp {A A' B B' : Prop} (hA : A = A') (hB : A → B = B') :
    (A ∧ B) = (A' ∧ B') := by
  subst hA
  exact propext (and_congr_right fun h => (hB h).to_iff)

/-- Factor a non-`⊥` finite `ExtReal` supremum shift `M = s.sup (ofReal ∘ f)` out of
`∑ j ∈ s, exp (scale * realOf (extSub (ofReal (f j)) M))`. -/
theorem finset_sum_exp_mul_realOf_extSub_sup_ofReal
    {α : Type*} (s : Finset α) (scale : ℝ) (f : α → ℝ)
    (hNeBot : s.sup (fun j => SymValue.ofReal (f j)) ≠ (⊥ : ExtReal ℝ)) :
    (∑ j ∈ s, Real.exp (scale * SymValue.realOf (extSub (SymValue.ofReal (f j))
      (s.sup (fun k => SymValue.ofReal (f k)))))) =
    (∑ j ∈ s, Real.exp (f j * scale)) /
      Real.exp (SymValue.realOf (s.sup (fun k => SymValue.ofReal (f k))) * scale) := by
  set M := s.sup (fun k => SymValue.ofReal (f k))
  have hNeTop : M ≠ (⊤ : ExtReal ℝ) :=
    finset_sup_ne_top_of_forall s (fun k => SymValue.ofReal (f k))
      (fun _ _ => SymValue.ofReal_ne_top _)
  rcases extReal_cases_ne_top hNeTop with hBot | ⟨m, hm⟩
  · exact absurd hBot hNeBot
  · rw [hm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [extSub_ofReal]
    change Real.exp (scale * (f j - m)) = Real.exp (f j * scale) / Real.exp (m * scale)
    rw [mul_sub, Real.exp_sub, mul_comm scale (f j), mul_comm scale m]

/-- Instance-agnostic `extExp` pull-through for `ite` whose branches are both `SymValue.ofReal`. -/
theorem extExp_ite_ofReal_inst {p : Prop} {inst : Decidable p} (a b : ℝ) :
    extExp (@ite (ExtReal ℝ) p inst (SymValue.ofReal a) (SymValue.ofReal b)) =
    Real.exp (@ite ℝ p inst a b) := by
  cases inst with
  | isFalse h => simp [h, extExp_ofReal]
  | isTrue h => simp [h, extExp_ofReal]

end PtxSem.Symbolic.Reconstruct
