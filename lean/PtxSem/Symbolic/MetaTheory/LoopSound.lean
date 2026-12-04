import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PtxSem.Semantics.Structured.ThreadStep

/-! Soundness of semiring loop-invariant inference (§5.1) against PTX structured loop semantics
(`PtxSem.Semantics.Stmt.doWhile`, `sexec`).

This module establishes, without axioms or `sorry`:
1. **Single-state algebraic soundness**:
   - `semiring_closed_form`: any recurrence `f(k + 1) = a(k) ⊗ f(k) ⊕ b(k)` over an associative,
     left-distributive semiring (not requiring commutativity of `⊕` or `⊗`) has the exact closed
     form `f(k) = (⨂_{j < k} a(j)) ⊗ init ⊕ ⨁_{j < k} (⨂_{j < i < k} a(i)) ⊗ b(j)`.
   - `unrescaled_closed_form`: when `a(k) = 1̄`, only associativity and identity of `⊕` are needed
     (covering the non-commutative `last-write` operator for streaming and ring-buffer memory).
   - `semiring_compose_step`, `semiring_guarded_step`, and `semiring_peel_first`: intra-iteration
     sequential updates, data-dependent guarded updates, and peeled cold-start (`k = 0`) iterations
     fold into a single `(a(k), b(k))` step.
2. **Concrete semiring instances from §5.1**:
   - `(+, ×)` on `ℝ` and `ℤ`, `(max, +)` on `WithBot ℝ`, `(min, +)` on `WithTop ℝ`,
     `(xor, ∧)`, `(∨, ∧)`, `(∧, ∨)` on `Bool`, modular arithmetic `(ℤ/Sℤ, +_S, ×_S)` on `Fin S`,
     and non-commutative `last-write` on `Option V`.
   - Closed-form instantiations for disjoint streaming writes (Example 1), general `S`-stage ring
     counters and coupled barrier phase bits (`modRing_counter_closed`, `ring_phase_closed`,
     `append_kv_phase_closed`, Example 2), and telescoping online softmax `d(k)` (Example 3).
3. **Condition (2) — Stratified acyclic (DAG) multi-state soundness** (`stratified_dag_sound`):
   - When `r` loop-carried states are ordered topologically so `a_i(k)` and `b_i(k)` depend only
     on `k` and strictly earlier states `j < i` (no cyclic dependencies), solving each state in
     dependency order and substituting its closed form downstream is sound up to any bound `N`.
4. **Condition (1) + (2) — End-to-end `Stmt.doWhile` soundness** (`doWhile_semiring_invariant`):
   - Connects directly to `PtxSem.Semantics.sexec`: when a `doWhile body c` loop has a uniform
     trip count `N ≥ 1` (`UniformLoopRun`) and each symbolic iteration updates the observed states
     by an acyclic family of semiring recurrences, the concrete post-loop state at exit satisfies
     every state's closed-form invariant at `k = N`. -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.LoopSound

open PtxSem.Semantics

/-! ## 1. Abstract Semiring and Unrescaled Associative-Operator Closed Forms -/

/-- An associative binary operator with two-sided identity (commutativity NOT required). -/
structure AssocOpLaw (α : Type*) where
  add : α → α → α
  zero : α
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x

/-- Semiring laws needed for `f(k + 1) = a(k) ⊗ f(k) ⊕ b(k)` (commutativity NOT required). -/
structure SemiringLaw (α : Type*) extends AssocOpLaw α where
  mul : α → α → α
  one : α
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_zero : ∀ x, mul x zero = zero
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- Left-to-right ordered sum `⨁_{j < k} term j`, preserving iteration order for non-commutative `⊕`. -/
def sumUp {α : Type*} (add : α → α → α) (zero : α) (term : ℕ → α) : ℕ → α
  | 0 => zero
  | k + 1 => add (sumUp add zero term k) (term k)

/-- Descending ordered product `⨂_{lo ≤ i < hi} a i = a(hi - 1) ⊗ ⋯ ⊗ a(lo)` (`one` when `hi ≤ lo`). -/
def prodDown {α : Type*} (S : SemiringLaw α) (a : ℕ → α) (lo : ℕ) : ℕ → α
  | 0 => S.one
  | k + 1 => if lo ≤ k then S.mul (a k) (prodDown S a lo k) else S.one

theorem prodDown_eq_one_of_le {α : Type*} (S : SemiringLaw α) (a : ℕ → α) {lo hi : ℕ}
    (h : hi ≤ lo) : prodDown S a lo hi = S.one := by
  cases hi with
  | zero => rfl
  | succ k =>
    simp only [prodDown]
    have hnot : ¬ lo ≤ k := by omega
    simp [hnot]

@[simp]
theorem prodDown_self {α : Type*} (S : SemiringLaw α) (a : ℕ → α) (k : ℕ) :
    prodDown S a k k = S.one :=
  prodDown_eq_one_of_le S a (le_refl k)

theorem prodDown_succ {α : Type*} (S : SemiringLaw α) (a : ℕ → α) {lo k : ℕ}
    (h : lo ≤ k) : prodDown S a lo (k + 1) = S.mul (a k) (prodDown S a lo k) := by
  simp [prodDown, h]

theorem sumUp_congr {α : Type*} (add : α → α → α) (zero : α) {t₁ t₂ : ℕ → α} {k : ℕ}
    (h : ∀ j < k, t₁ j = t₂ j) : sumUp add zero t₁ k = sumUp add zero t₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumUp]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem prodDown_congr {α : Type*} (S : SemiringLaw α) {a₁ a₂ : ℕ → α} {lo hi : ℕ}
    (h : ∀ i, lo ≤ i → i < hi → a₁ i = a₂ i) : prodDown S a₁ lo hi = prodDown S a₂ lo hi := by
  induction hi with
  | zero => rfl
  | succ k ih =>
    simp only [prodDown]
    split
    · rename_i hlo
      rw [h k hlo (Nat.lt_succ_self k), ih (fun i hi1 hi2 => h i hi1 (Nat.lt_succ_of_lt hi2))]
    · rfl

/-- Left distributivity pushes a rescaling factor `c` onto every earlier term in `sumUp`. -/
theorem mul_sumUp {α : Type*} (S : SemiringLaw α) (c : α) (term : ℕ → α) (k : ℕ) :
    S.mul c (sumUp S.add S.zero term k) = sumUp S.add S.zero (fun j => S.mul c (term j)) k := by
  induction k with
  | zero => exact S.mul_zero c
  | succ k ih =>
    simp only [sumUp]
    rw [S.mul_add, ih]

/-- General semiring closed form for `f(k + 1) = a(k) ⊗ f(k) ⊕ b(k)`. -/
def semiringForm {α : Type*} (S : SemiringLaw α) (a b : ℕ → α) (init : α) (k : ℕ) : α :=
  S.add (S.mul (prodDown S a 0 k) init)
        (sumUp S.add S.zero (fun j => S.mul (prodDown S a (j + 1) k) (b j)) k)

/-- **Theorem 1 (Semiring Closed-Form Soundness)**: bounded up to any trip count `N`. -/
theorem semiring_closed_form_upto {α : Type*} (S : SemiringLaw α)
    (a b : ℕ → α) (init : α) (f : ℕ → α) (N : ℕ)
    (h0 : f 0 = init)
    (hstep : ∀ k < N, f (k + 1) = S.add (S.mul (a k) (f k)) (b k)) :
    ∀ k ≤ N, f k = semiringForm S a b init k := by
  intro k hk
  induction k with
  | zero =>
    simp [semiringForm, sumUp, prodDown, S.one_mul, S.add_zero, h0]
  | succ k ih =>
    have hkN : k < N := hk
    rw [hstep k hkN, ih (Nat.le_of_lt hkN)]
    unfold semiringForm
    rw [S.mul_add, ← S.mul_assoc, mul_sumUp]
    have hprod0 : S.mul (a k) (prodDown S a 0 k) = prodDown S a 0 (k + 1) := by
      rw [prodDown_succ S a (Nat.zero_le k)]
    rw [hprod0, S.add_assoc]
    congr 1
    simp only [sumUp]
    have hsum :
        sumUp S.add S.zero (fun j => S.mul (a k) (S.mul (prodDown S a (j + 1) k) (b j))) k =
        sumUp S.add S.zero (fun j => S.mul (prodDown S a (j + 1) (k + 1)) (b j)) k := by
      apply sumUp_congr
      intro j hj
      rw [← S.mul_assoc, ← prodDown_succ S a hj]
    rw [hsum, prodDown_self, S.one_mul]

/-- Unbounded version of `semiring_closed_form_upto` for all `k : ℕ`. -/
theorem semiring_closed_form {α : Type*} (S : SemiringLaw α)
    (a b : ℕ → α) (init : α) (f : ℕ → α)
    (h0 : f 0 = init)
    (hstep : ∀ k, f (k + 1) = S.add (S.mul (a k) (f k)) (b k)) :
    ∀ k, f k = semiringForm S a b init k :=
  fun k => semiring_closed_form_upto S a b init f k h0 (fun j _ => hstep j) k (le_refl k)

/-- **Theorem 2 (Unrescaled Recurrence Soundness)**: when `a(k) = 1̄`, only associativity and
identity of `⊕` are needed (covers non-commutative `last-write`). -/
theorem unrescaled_closed_form_upto {α : Type*} (O : AssocOpLaw α)
    (b : ℕ → α) (init : α) (f : ℕ → α) (N : ℕ)
    (h0 : f 0 = init)
    (hstep : ∀ k < N, f (k + 1) = O.add (f k) (b k)) :
    ∀ k ≤ N, f k = O.add init (sumUp O.add O.zero b k) := by
  intro k hk
  induction k with
  | zero =>
    simp [sumUp, O.add_zero, h0]
  | succ k ih =>
    rw [hstep k hk, ih (Nat.le_of_lt hk), O.add_assoc]
    rfl

/-- **Theorem 3a (Intra-Iteration Sequential Composition)**: two updates to the same state `f`
within one loop body compose into a single affine semiring update. -/
theorem semiring_compose_step {α : Type*} (S : SemiringLaw α) (a₁ b₁ a₂ b₂ x : α) :
    S.add (S.mul a₂ (S.add (S.mul a₁ x) b₁)) b₂ =
    S.add (S.mul (S.mul a₂ a₁) x) (S.add (S.mul a₂ b₁) b₂) := by
  rw [S.mul_add, ← S.mul_assoc, S.add_assoc]

/-- **Theorem 3b (Intra-Iteration Data-Dependent Guarded Update)**: a guarded update inside the
loop body folds cleanly into `b(k)` by placing `0̄` on the untaken branch. -/
theorem semiring_guarded_step {α : Type*} (S : SemiringLaw α) (p : Prop) [Decidable p]
    (a b x : α) :
    (if p then S.add (S.mul a x) b else S.mul a x) =
    S.add (S.mul a x) (if p then b else S.zero) := by
  split
  · rfl
  · rw [S.add_zero]

/-- **Theorem 3c (Cold-Start / First-Iteration Peeling)**: when iteration `k = 0` has a special
initialization (e.g., Triton's `slot = -1` or an `if k == 0` guard) and the semiring recurrence
holds for `1 ≤ k < N`, the closed form shifted by `1` is sound for all `1 ≤ k ≤ N`. -/
theorem semiring_peel_first {α : Type*} (S : SemiringLaw α)
    (a b : ℕ → α) (f : ℕ → α) (N : ℕ)
    (hstep : ∀ k, 1 ≤ k → k < N → f (k + 1) = S.add (S.mul (a k) (f k)) (b k)) :
    ∀ k, 1 ≤ k → k ≤ N →
      f k = semiringForm S (fun j => a (j + 1)) (fun j => b (j + 1)) (f 1) (k - 1) := by
  intro k hk1 hkN
  have hclosed := semiring_closed_form_upto S
    (fun j => a (j + 1)) (fun j => b (j + 1)) (f 1) (fun j => f (j + 1)) (N - 1) rfl
    (fun j hj => hstep (j + 1) (by omega) (by omega)) (k - 1) (by omega)
  have hk : k - 1 + 1 = k := by omega
  simpa [hk] using hclosed

/-! ## 2. Concrete Semiring & Associative-Operator Instances from §5.1 -/

/-- `(+, ×)` over `ℝ`: GEMM sums, online softmax `d`, attention output `O`, zero-init accumulators. -/
def realSumProd : SemiringLaw ℝ where
  add := (· + ·)
  zero := 0
  mul := (· * ·)
  one := 1
  add_assoc := add_assoc
  add_zero := add_zero
  zero_add := zero_add
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_zero := mul_zero
  mul_add := mul_add

/-- `(+, ×)` over `ℤ`: linear counters, pointers, prefix sums, telescoping paged-KV steps. -/
def intSumProd : SemiringLaw ℤ where
  add := (· + ·)
  zero := 0
  mul := (· * ·)
  one := 1
  add_assoc := add_assoc
  add_zero := add_zero
  zero_add := zero_add
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_zero := mul_zero
  mul_add := mul_add

/-- `(max, +)` over `ℝ ∪ {-∞}` (`WithBot ℝ`): running row maxima. -/
def maxPlus : SemiringLaw (WithBot ℝ) where
  add := max
  zero := ⊥
  mul := (· + ·)
  one := (0 : ℝ)
  add_assoc := max_assoc
  add_zero := fun x => max_eq_left bot_le
  zero_add := fun x => max_eq_right bot_le
  mul_assoc := add_assoc
  one_mul := fun x => by cases x with | bot => rfl | coe r => change ((0 + r : ℝ) : WithBot ℝ) = _; simp
  mul_one := fun x => by cases x with | bot => rfl | coe r => change ((r + 0 : ℝ) : WithBot ℝ) = _; simp
  mul_zero := fun x => by cases x <;> rfl
  mul_add := fun x y z => by
    cases x with
    | bot => simp
    | coe rx =>
      cases y with
      | bot => simp
      | coe ry =>
        cases z with
        | bot => simp
        | coe rz =>
          change ((rx + max ry rz : ℝ) : WithBot ℝ) = max ((rx + ry : ℝ) : WithBot ℝ) ((rx + rz : ℝ) : WithBot ℝ)
          rw [← WithBot.coe_max, add_max]

/-- `(min, +)` over `ℝ ∪ {+∞}` (`WithTop ℝ`): running row minima. -/
def minPlus : SemiringLaw (WithTop ℝ) where
  add := min
  zero := ⊤
  mul := (· + ·)
  one := (0 : ℝ)
  add_assoc := min_assoc
  add_zero := fun x => min_eq_left le_top
  zero_add := fun x => min_eq_right le_top
  mul_assoc := add_assoc
  one_mul := fun x => by cases x with | top => rfl | coe r => change ((0 + r : ℝ) : WithTop ℝ) = _; simp
  mul_one := fun x => by cases x with | top => rfl | coe r => change ((r + 0 : ℝ) : WithTop ℝ) = _; simp
  mul_zero := fun x => by cases x <;> rfl
  mul_add := fun x y z => by
    cases x with
    | top => simp
    | coe rx =>
      cases y with
      | top => simp
      | coe ry =>
        cases z with
        | top => simp
        | coe rz =>
          change ((rx + min ry rz : ℝ) : WithTop ℝ) = min ((rx + ry : ℝ) : WithTop ℝ) ((rx + rz : ℝ) : WithTop ℝ)
          rw [← WithTop.coe_min, add_min]

/-- `(xor, ∧)` on `Bool`: mbarrier parity / phase toggling. -/
def boolXorAnd : SemiringLaw Bool where
  add := xor
  zero := false
  mul := (· && ·)
  one := true
  add_assoc := by decide
  add_zero := by decide
  zero_add := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_zero := by decide
  mul_add := by decide

/-- Boolean `(∨, ∧)` on `Bool`: mask / presence reductions (`has |= p`). -/
def boolOrAnd : SemiringLaw Bool where
  add := (· || ·)
  zero := false
  mul := (· && ·)
  one := true
  add_assoc := by decide
  add_zero := by decide
  zero_add := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_zero := by decide
  mul_add := by decide

/-- Boolean `(∧, ∨)` on `Bool`: all-finite / validity reductions (`ok &= p`). -/
def boolAndOr : SemiringLaw Bool where
  add := (· && ·)
  zero := true
  mul := (· || ·)
  one := false
  add_assoc := by decide
  add_zero := by decide
  zero_add := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_zero := by decide
  mul_add := by decide

/-- Modular arithmetic `(ℤ/Sℤ, +_S, ×_S)` on `Fin S` (`S ≥ 1`): multi-stage ring-buffer counters. -/
def modRing (S : ℕ) (hS : 0 < S) : SemiringLaw (Fin S) where
  add := fun x y => ⟨(x.val + y.val) % S, Nat.mod_lt _ hS⟩
  zero := ⟨0, hS⟩
  mul := fun x y => ⟨(x.val * y.val) % S, Nat.mod_lt _ hS⟩
  one := ⟨1 % S, Nat.mod_lt _ hS⟩
  add_assoc := fun x y z => by
    apply Fin.ext
    change ((x.val + y.val) % S + z.val) % S = (x.val + (y.val + z.val) % S) % S
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_zero := fun x => by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt x.isLt]
  zero_add := fun x => by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt x.isLt]
  mul_assoc := fun x y z => by
    apply Fin.ext
    change ((x.val * y.val) % S * z.val) % S = (x.val * ((y.val * z.val) % S)) % S
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul := fun x => by
    apply Fin.ext
    change (1 % S * x.val) % S = x.val
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt x.isLt]
  mul_one := fun x => by
    apply Fin.ext
    change (x.val * (1 % S)) % S = x.val
    rw [Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt x.isLt]
  mul_zero := fun x => by
    apply Fin.ext
    simp
  mul_add := fun x y z => by
    apply Fin.ext
    change (x.val * ((y.val + z.val) % S)) % S = ((x.val * y.val) % S + (x.val * z.val) % S) % S
    rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

/-- Non-commutative `last-write` operator on `Option V` (`none` = no write `ε`). -/
def lastWriteOp (V : Type*) : AssocOpLaw (Option V) where
  add := fun x y => match y with | some v => some v | none => x
  zero := none
  add_assoc := fun x y z => by cases z <;> rfl
  add_zero := fun x => rfl
  zero_add := fun x => by cases x <;> rfl

/-! ### Closed-form corollaries for §5.1 Examples 1–3 -/

/-- Closed form of an `S`-stage ring counter `s(k + 1) = (s(k) + step) % S`. -/
theorem modRing_counter_closed (S : ℕ) (hS : 0 < S) (step : ℕ) (s₀ : Fin S) (s : ℕ → Fin S)
    (h0 : s 0 = s₀)
    (hstep : ∀ k, (s (k + 1)).val = ((s k).val + step) % S) :
    ∀ k, (s k).val = (s₀.val + k * step) % S := by
  let R := modRing S hS
  let c : Fin S := ⟨step % S, Nat.mod_lt _ hS⟩
  have hrec : ∀ k, s (k + 1) = R.add (R.mul R.one (s k)) c := by
    intro k
    apply Fin.ext
    rw [hstep k]
    change ((s k).val + step) % S = ((1 % S * (s k).val) % S + step % S) % S
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_add_mod, Nat.add_mod_mod]
  have hclosed := semiring_closed_form R (fun _ => R.one) (fun _ => c) s₀ s h0 hrec
  intro k
  have hprod : ∀ lo hi, prodDown R (fun _ => R.one) lo hi = R.one := by
    intro lo hi
    induction hi with
    | zero => rfl
    | succ m ih =>
      simp only [prodDown]
      split
      · rw [ih, R.one_mul]
      · rfl
  have hsum : ∀ m, (sumUp R.add R.zero (fun _ => R.mul R.one c) m).val = (m * step) % S := by
    intro m
    induction m with
    | zero => simp [sumUp, R, modRing]
    | succ m ih =>
      simp only [sumUp]
      change ((sumUp R.add R.zero (fun _ => R.mul R.one c) m).val + ((1 % S * (step % S)) % S)) % S =
        ((m + 1) * step) % S
      rw [ih, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod,
          Nat.add_mul, Nat.one_mul]
  have hk := congrArg Fin.val (hclosed k)
  rw [hk]
  unfold semiringForm
  have hsum_eq :
      sumUp R.add R.zero (fun j => R.mul (prodDown R (fun _ => R.one) (j + 1) k) c) k =
      sumUp R.add R.zero (fun _ => R.mul R.one c) k := by
    apply sumUp_congr; intro j _; rw [hprod]
  rw [hprod, R.one_mul, hsum_eq]
  change (s₀.val + (sumUp R.add R.zero (fun _ => R.mul R.one c) k).val) % S = (s₀.val + k * step) % S
  rw [hsum k, Nat.add_mod_mod]

/-- Closed form of an `S`-stage pipelined barrier phase bit coupled to a ring counter `s`:
`s(k + 1) = (s(k) + step) % S` and `phase(k + 1) = phase(k) xor (((s(k) + step) / S) % 2 == 1)`.
Covers arbitrary multi-stage TMA pipelines (`S = 2, 3, 4, 8, ...`) and step counts `step`. -/
theorem ring_phase_closed (S : ℕ) (hS : 0 < S) (step : ℕ) (s₀ : Fin S) (p₀ : Bool)
    (s : ℕ → Fin S) (phase : ℕ → Bool)
    (hs0 : s 0 = s₀)
    (hs_step : ∀ k, (s (k + 1)).val = ((s k).val + step) % S)
    (hp0 : phase 0 = p₀)
    (hp_step : ∀ k, phase (k + 1) = xor (phase k) (decide ((((s k).val + step) / S) % 2 = 1))) :
    ∀ k, phase k = xor p₀ (decide (((s₀.val + k * step) / S) % 2 = 1)) := by
  have hs := modRing_counter_closed S hS step s₀ s hs0 hs_step
  have hxor : ∀ a b : ℕ,
      xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) = decide ((a + b) % 2 = 1) := by
    intro a b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, Nat.add_mod]
  have hsum : ∀ k, sumUp boolXorAnd.add boolXorAnd.zero
      (fun j => decide ((((s j).val + step) / S) % 2 = 1)) k =
      decide (((s₀.val + k * step) / S) % 2 = 1) := by
    intro k
    induction k with
    | zero =>
      simp [sumUp, boolXorAnd, Nat.div_eq_of_lt s₀.isLt]
    | succ k ih =>
      simp only [sumUp]
      rw [ih]
      simp only [boolXorAnd]
      rw [hs k, hxor]
      have hdiv : (s₀.val + (k + 1) * step) / S =
          (s₀.val + k * step) / S + ((s₀.val + k * step) % S + step) / S := by
        have heq : s₀.val + (k + 1) * step =
            S * ((s₀.val + k * step) / S) + ((s₀.val + k * step) % S + step) := by
          have hdm := Nat.div_add_mod (s₀.val + k * step) S
          have hm : (k + 1) * step = k * step + step := by rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [heq, Nat.mul_add_div hS]
      rw [hdiv]
  intro k
  have hc := unrescaled_closed_form_upto boolXorAnd.toAssocOpLaw
    (fun j => decide ((((s j).val + step) / S) % 2 = 1)) p₀ phase k hp0 (fun j _ => hp_step j) k (le_refl k)
  rw [hc, hsum k]
  rfl

/-- Closed form of `append_kv`'s barrier parity `phase(k + 1) = phase(k) xor (k % 2 == 1)`. -/
theorem append_kv_phase_closed (p₀ : Bool) (phase : ℕ → Bool)
    (h0 : phase 0 = p₀)
    (hstep : ∀ k, phase (k + 1) = xor (phase k) (decide (k % 2 = 1))) :
    ∀ k, phase k = xor p₀ (decide ((k / 2) % 2 = 1)) := by
  have hsum : ∀ k, sumUp boolXorAnd.add boolXorAnd.zero (fun j => decide (j % 2 = 1)) k =
      decide ((k / 2) % 2 = 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [sumUp]
      rw [ih]
      simp only [boolXorAnd]
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hrem with h0 | h1
      · have hdiv : (k + 1) / 2 = k / 2 := by omega
        simp [h0, hdiv]
      · have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have hpar : (k / 2) % 2 = 0 ∨ (k / 2) % 2 = 1 := by omega
        rcases hpar with hp0 | hp1
        · simp [h1, hdiv, hp0, Nat.add_mod]
        · simp [h1, hdiv, hp1, Nat.add_mod]
  intro k
  have hc := unrescaled_closed_form_upto boolXorAnd.toAssocOpLaw
    (fun j => decide (j % 2 = 1)) p₀ phase k h0 (fun j _ => hstep j) k (le_refl k)
  rw [hc, hsum k]
  rfl

/-- Closed form for `last-write`: a cell holds the value of its latest write before `k`, or `init`
if no iteration before `k` wrote to it. -/
theorem lastWrite_disjoint_hit {V : Type*} (b : ℕ → Option V) (init : Option V) (f : ℕ → Option V)
    (N : ℕ) (h0 : f 0 = init) (hstep : ∀ k < N, f (k + 1) = (lastWriteOp V).add (f k) (b k)) :
    (∀ k ≤ N, (∀ j < k, b j = none) → f k = init) ∧
    (∀ k ≤ N, ∀ j₀ < k, ∀ v, b j₀ = some v → (∀ j, j₀ < j → j < k → b j = none) → f k = some v) := by
  have hnone : ∀ m, (∀ j < m, b j = none) → sumUp (lastWriteOp V).add (lastWriteOp V).zero b m = none := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumUp]
      rw [ih (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hm m (Nat.lt_succ_self m)]
      rfl
  constructor
  · intro k hk hno
    rw [unrescaled_closed_form_upto (lastWriteOp V) b init f N h0 hstep k hk, hnone k hno]
    rfl
  · intro k hk j₀ hj₀ v hv hafter
    have hhit : ∀ m, j₀ < m → (∀ j, j₀ < j → j < m → b j = none) →
        sumUp (lastWriteOp V).add (lastWriteOp V).zero b m = some v := by
      intro m hm hrest
      induction m with
      | zero => omega
      | succ m ih =>
        simp only [sumUp]
        by_cases hEq : m = j₀
        · subst hEq
          rw [hv]
          rfl
        · have hgt : j₀ < m := by omega
          rw [ih hgt (fun j h1 h2 => hrest j h1 (Nat.lt_succ_of_lt h2)),
              hrest m hgt (Nat.lt_succ_self m)]
          rfl
    rw [unrescaled_closed_form_upto (lastWriteOp V) b init f N h0 hstep k hk, hhit k hj₀ hafter]
    rfl

/-- Online softmax rescaling product telescopes: `∏_{j ≤ i < k} exp(m i - m (i + 1)) = exp(m j - m k)`. -/
theorem exp_rescaling_telescope (m : ℕ → ℝ) :
    ∀ lo hi, lo ≤ hi → prodDown realSumProd (fun i => Real.exp (m i - m (i + 1))) lo hi =
      Real.exp (m lo - m hi) := by
  intro lo hi hle
  induction hi with
  | zero =>
    have h0 : lo = 0 := Nat.eq_zero_of_le_zero hle
    subst h0
    simp [prodDown, realSumProd]
  | succ k ih =>
    by_cases hEq : lo = k + 1
    · subst hEq
      simp [prodDown_self, realSumProd]
    · have hlo : lo ≤ k := by omega
      rw [prodDown_succ realSumProd _ hlo, ih hlo]
      change Real.exp (m k - m (k + 1)) * Real.exp (m lo - m k) = Real.exp (m lo - m (k + 1))
      rw [← Real.exp_add]
      congr 1
      ring

/-- **Example 3 (Online Softmax Closed Form)**: rescaled denominator `d(k + 1) = exp(m k - m (k + 1)) * d k + S_blk k (m (k + 1))`
telescopes directly via `semiring_closed_form_upto` to `∑_{j < k} S_blk j (m k)`. -/
theorem online_softmax_closed_form (m : ℕ → ℝ) (S_blk : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (N : ℕ)
    (hshift : ∀ j x y, S_blk j x * Real.exp (x - y) = S_blk j y)
    (h0 : d 0 = 0)
    (hstep : ∀ k < N, d (k + 1) = Real.exp (m k - m (k + 1)) * d k + S_blk k (m (k + 1))) :
    ∀ k ≤ N, d k = sumUp (· + ·) 0 (fun j => S_blk j (m k)) k := by
  intro k hk
  have hc := semiring_closed_form_upto realSumProd
    (fun i => Real.exp (m i - m (i + 1))) (fun j => S_blk j (m (j + 1))) 0 d N h0 hstep k hk
  rw [hc]
  unfold semiringForm
  change (prodDown realSumProd (fun i => Real.exp (m i - m (i + 1))) 0 k * 0) +
      sumUp (· + ·) 0
        (fun j => prodDown realSumProd (fun i => Real.exp (m i - m (i + 1))) (j + 1) k * S_blk j (m (j + 1))) k =
      sumUp (· + ·) 0 (fun j => S_blk j (m k)) k
  rw [mul_zero, zero_add]
  apply sumUp_congr
  intro j hj
  rw [exp_rescaling_telescope m (j + 1) k hj, mul_comm, hshift j (m (j + 1)) (m k)]

/-! ## 3. Condition (2): Stratified Acyclic (DAG) Multi-State Soundness -/

/-- A family of `r` loop-carried states with acyclic (topologically ordered) dependencies:
state `i`'s coefficients `a_fn i` and `b_fn i` may depend on `k` and on strictly earlier
states `j < i` (at any iteration `≤ N`, e.g., both `m(k)` and `m(k + 1)` in online softmax). -/
structure AcyclicSystem (r : ℕ) where
  α : Fin r → Type
  S : ∀ i : Fin r, SemiringLaw (α i)
  init : ∀ i : Fin r, α i
  a_fn : (i : Fin r) → (∀ j : Fin r, j < i → ℕ → α j) → ℕ → α i
  b_fn : (i : Fin r) → (∀ j : Fin r, j < i → ℕ → α j) → ℕ → α i

/-- Stratified closed form solved in topological dependency order `0, 1, ..., r - 1`. -/
def AcyclicSystem.closed {r : ℕ} (sys : AcyclicSystem r) : ∀ i : Fin r, ℕ → sys.α i
  | i =>
    let env : ∀ j : Fin r, j < i → ℕ → sys.α j := fun j _ => sys.closed j
    semiringForm (sys.S i) (sys.a_fn i env) (sys.b_fn i env) (sys.init i)
termination_by i => i.val
decreasing_by assumption

/-- Local-in-horizon hypothesis: for iterations `k < N`, `a_fn i` and `b_fn i` read earlier
states `j < i` only at iterations `m ≤ N`. -/
def AcyclicSystem.HorizonLocal {r : ℕ} (sys : AcyclicSystem r) (N : ℕ) : Prop :=
  ∀ (i : Fin r) (env₁ env₂ : ∀ j : Fin r, j < i → ℕ → sys.α j),
    (∀ j (hj : j < i) m, m ≤ N → env₁ j hj m = env₂ j hj m) →
    ∀ k < N, sys.a_fn i env₁ k = sys.a_fn i env₂ k ∧ sys.b_fn i env₁ k = sys.b_fn i env₂ k

/-- **Theorem 4 (Condition 2 — Stratified DAG Multi-State Soundness)**: solving coupled states in
dependency order is sound for every state `i` and every iteration `k ≤ N`. -/
theorem AcyclicSystem.stratified_dag_sound {r : ℕ} (sys : AcyclicSystem r) (N : ℕ)
    (hlocal : sys.HorizonLocal N)
    (st : ∀ i : Fin r, ℕ → sys.α i)
    (h0 : ∀ i, st i 0 = sys.init i)
    (hstep : ∀ i k, k < N →
      st i (k + 1) =
        (sys.S i).add
          ((sys.S i).mul (sys.a_fn i (fun j _ => st j) k) (st i k))
          (sys.b_fn i (fun j _ => st j) k)) :
    ∀ (i : Fin r) (k : ℕ), k ≤ N → st i k = sys.closed i k := by
  intro i
  induction hidx : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hprev : ∀ (j : Fin r) (hj : j < i) (m : ℕ), m ≤ N → st j m = sys.closed j m := by
      intro j hj m hm
      have hlt : j.val < n := by rw [← hidx]; exact hj
      exact ih j.val hlt j rfl m hm
    have hstep_closed : ∀ k < N,
        st i (k + 1) =
          (sys.S i).add
            ((sys.S i).mul (sys.a_fn i (fun j _ => sys.closed j) k) (st i k))
            (sys.b_fn i (fun j _ => sys.closed j) k) := by
      intro k hk
      have ⟨ha, hb⟩ := hlocal i (fun j _ => st j) (fun j _ => sys.closed j) hprev k hk
      rw [hstep i k hk, ha, hb]
    intro k hk
    have hform := semiring_closed_form_upto (sys.S i)
      (sys.a_fn i (fun j _ => sys.closed j))
      (sys.b_fn i (fun j _ => sys.closed j))
      (sys.init i) (st i) N (h0 i) hstep_closed k hk
    rw [hform]
    rw [AcyclicSystem.closed]

/-! ## 4. Condition (1) + (2): Operational Soundness for PTX `Stmt.doWhile` (`sexec`) -/

section StructuredDoWhile

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Reflexive-transitive closure of per-thread structured operational steps (`sexec`). -/
inductive SExecStar (L : Launch 𝕜) (tid : Nat) :
    SThread 𝕜 → CTAShared 𝕜 → SThread 𝕜 → CTAShared 𝕜 → Prop where
  | refl (t : SThread 𝕜) (sh : CTAShared 𝕜) :
      SExecStar L tid t sh t sh
  | step {t₁ t₂ t₃ : SThread 𝕜} {sh₁ sh₂ sh₃ : CTAShared 𝕜} :
      sexec L tid t₁ sh₁ = some (.next t₂ sh₂) →
      SExecStar L tid t₂ sh₂ t₃ sh₃ →
      SExecStar L tid t₁ sh₁ t₃ sh₃

theorem SExecStar.trans {L : Launch 𝕜} {tid : Nat}
    {t₁ t₂ t₃ : SThread 𝕜} {sh₁ sh₂ sh₃ : CTAShared 𝕜}
    (h₁₂ : SExecStar L tid t₁ sh₁ t₂ sh₂)
    (h₂₃ : SExecStar L tid t₂ sh₂ t₃ sh₃) :
    SExecStar L tid t₁ sh₁ t₃ sh₃ := by
  induction h₁₂ with
  | refl => exact h₂₃
  | step hstep _ ih => exact .step hstep (ih h₂₃)

/-- Single-step continuation framing: appending `rest` to a non-stuck continuation preserves `sexec`. -/
theorem sexec_append_cont {L : Launch 𝕜} {tid : Nat}
    {th₁ th₂ : Thread 𝕜} {k₁ k₂ rest : List Stmt} {sh₁ sh₂ : CTAShared 𝕜}
    (h : sexec L tid { th := th₁, cont := k₁ } sh₁ = some (.next { th := th₂, cont := k₂ } sh₂)) :
    sexec L tid { th := th₁, cont := k₁ ++ rest } sh₁ =
      some (.next { th := th₂, cont := k₂ ++ rest } sh₂) := by
  cases k₁ with
  | nil => simp [sexec] at h
  | cons s k =>
    cases s with
    | skip =>
      simp only [sexec, List.cons_append] at h ⊢
      cases h; rfl
    | seq s₁ s₂ =>
      simp only [sexec, List.cons_append] at h ⊢
      cases h; rfl
    | ite c s₁ s₂ =>
      simp only [sexec, List.cons_append] at h ⊢
      cases h; rfl
    | doWhile b c =>
      simp only [sexec, List.cons_append] at h ⊢
      cases h; rfl
    | instr g =>
      simp only [sexec, List.cons_append] at h ⊢
      split
      · rename_i target heq
        simp [heq] at h
      · split at h
        · cases h
        · cases hge : execG L tid g th₁ sh₁ with
          | next th sh' => rw [hge] at h; cases h; rfl
          | block => rw [hge] at h; cases h
          | wrong w => rw [hge] at h; cases h

/-- Multi-step continuation framing for `SExecStar`. -/
theorem SExecStar.append_cont {L : Launch 𝕜} {tid : Nat}
    {th₁ th₂ : Thread 𝕜} {k₁ k₂ rest : List Stmt} {sh₁ sh₂ : CTAShared 𝕜}
    (h : SExecStar L tid { th := th₁, cont := k₁ } sh₁ { th := th₂, cont := k₂ } sh₂) :
    SExecStar L tid { th := th₁, cont := k₁ ++ rest } sh₁ { th := th₂, cont := k₂ ++ rest } sh₂ := by
  generalize ht₁ : ({ th := th₁, cont := k₁ } : SThread 𝕜) = t₁ at h
  generalize ht₂ : ({ th := th₂, cont := k₂ } : SThread 𝕜) = t₂ at h
  induction h generalizing th₁ k₁ with
  | refl =>
    cases ht₁.trans ht₂.symm
    exact .refl _ _
  | @step t₁' t₂' t₃' sh₁' sh₂' sh₃' hstep _ ih =>
    subst ht₁
    cases t₂' with
    | mk th₂' k₂' =>
      exact .step (sexec_append_cont hstep) (ih rfl ht₂)

/-- Condition (1) instantiated operationally for a `Stmt.doWhile body c` loop:
the loop executes a uniform trip count `N ≥ 1`, moving through concrete states `(th k, sh k)`
where each iteration `k < N` runs `body` to completion and `c` holds iff `k + 1 < N`. -/
structure UniformLoopRun (L : Launch 𝕜) (tid : Nat) (body : Stmt) (c : Guard) (N : ℕ) where
  hN : 0 < N
  th : ℕ → Thread 𝕜
  sh : ℕ → CTAShared 𝕜
  body_step : ∀ k < N,
    SExecStar L tid { th := th k, cont := [body] } (sh k) { th := th (k + 1), cont := [] } (sh (k + 1))
  guard_true : ∀ k, k + 1 < N → c.holds (th (k + 1)).regs = true
  guard_false : c.holds (th N).regs = false

/-- Operational soundness of running the remaining `N - k` iterations of `doWhile body c`. -/
theorem UniformLoopRun.exec_from {L : Launch 𝕜} {tid : Nat} {body : Stmt} {c : Guard} {N : ℕ}
    (run : UniformLoopRun L tid body c N) (rest : List Stmt) :
    ∀ rem k, k + rem = N → 0 < rem →
      SExecStar L tid { th := run.th k, cont := .doWhile body c :: rest } (run.sh k)
                      { th := run.th N, cont := rest } (run.sh N) := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hsum _
    have hkN : k < N := by omega
    have h_unroll :
        sexec L tid { th := run.th k, cont := .doWhile body c :: rest } (run.sh k) =
        some (.next { th := run.th k, cont := body :: .ite c (.doWhile body c) .skip :: rest } (run.sh k)) := rfl
    have h_body :
        SExecStar L tid
          { th := run.th k, cont := body :: .ite c (.doWhile body c) .skip :: rest } (run.sh k)
          { th := run.th (k + 1), cont := .ite c (.doWhile body c) .skip :: rest } (run.sh (k + 1)) := by
      simpa using (run.body_step k hkN).append_cont (rest := .ite c (.doWhile body c) .skip :: rest)
    cases m with
    | zero =>
      have hk1N : k + 1 = N := by omega
      have h_ite :
          sexec L tid { th := run.th (k + 1), cont := .ite c (.doWhile body c) .skip :: rest } (run.sh (k + 1)) =
          some (.next { th := run.th (k + 1), cont := .skip :: rest } (run.sh (k + 1))) := by
        simp [sexec, hk1N, run.guard_false]
      have h_skip :
          sexec L tid { th := run.th (k + 1), cont := .skip :: rest } (run.sh (k + 1)) =
          some (.next { th := run.th (k + 1), cont := rest } (run.sh (k + 1))) := rfl
      have h_fin :
          SExecStar L tid { th := run.th k, cont := .doWhile body c :: rest } (run.sh k)
                          { th := run.th (k + 1), cont := rest } (run.sh (k + 1)) :=
        .step h_unroll (h_body.trans (.step h_ite (.step h_skip (.refl _ _))))
      rw [hk1N] at h_fin
      exact h_fin
    | succ m' =>
      have hk1lt : k + 1 < N := by omega
      have h_ite :
          sexec L tid { th := run.th (k + 1), cont := .ite c (.doWhile body c) .skip :: rest } (run.sh (k + 1)) =
          some (.next { th := run.th (k + 1), cont := .doWhile body c :: rest } (run.sh (k + 1))) := by
        simp [sexec, run.guard_true k hk1lt]
      have h_tail := ih (k + 1) (by omega) (Nat.succ_pos m')
      exact .step h_unroll (h_body.trans (.step h_ite h_tail))

/-- **Theorem 5 (End-to-End `Stmt.doWhile` Semiring Loop-Invariant Soundness)**:
Combining Condition (1) (`UniformLoopRun`) and Condition (2) (`AcyclicSystem` + `HorizonLocal`),
if one symbolic iteration of `body` updates each projected state `obs i` by the acyclic semiring
recurrence, then `Stmt.doWhile body c` terminates in `(run.th N, run.sh N)` where every carried
state equals its closed-form invariant `sys.closed i N`. -/
theorem doWhile_semiring_invariant {L : Launch 𝕜} {tid : Nat} {body : Stmt} {c : Guard} {N : ℕ}
    (run : UniformLoopRun L tid body c N) (rest : List Stmt)
    {r : ℕ} (sys : AcyclicSystem r) (hlocal : sys.HorizonLocal N)
    (obs : ∀ i : Fin r, Thread 𝕜 → CTAShared 𝕜 → sys.α i)
    (hinit : ∀ i, obs i (run.th 0) (run.sh 0) = sys.init i)
    (hiter : ∀ i k, k < N →
      obs i (run.th (k + 1)) (run.sh (k + 1)) =
        (sys.S i).add
          ((sys.S i).mul (sys.a_fn i (fun j _ m => obs j (run.th m) (run.sh m)) k)
                         (obs i (run.th k) (run.sh k)))
          (sys.b_fn i (fun j _ m => obs j (run.th m) (run.sh m)) k)) :
    SExecStar L tid { th := run.th 0, cont := .doWhile body c :: rest } (run.sh 0)
                    { th := run.th N, cont := rest } (run.sh N) ∧
    (∀ i : Fin r, obs i (run.th N) (run.sh N) = sys.closed i N) := by
  refine ⟨run.exec_from rest N 0 (Nat.zero_add N) run.hN, ?_⟩
  intro i
  exact sys.stratified_dag_sound N hlocal (fun j m => obs j (run.th m) (run.sh m)) hinit hiter i N (le_refl N)

end StructuredDoWhile

end PtxSem.Symbolic.LoopSound
