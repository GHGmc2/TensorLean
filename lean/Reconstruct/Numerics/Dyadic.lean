import Spec.Numerics.FloatFormat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

set_option linter.unusedSectionVars false

/-!
# Fast Kernel-Reducible Dyadic Arithmetic (`Reconstruct.Numerics.Dyadic`)

Exact dyadic rationals `Dy := m * 2^e` designed for Lean 4 kernel reduction (`by decide` —
**zero `native_decide`**, **zero `ℚ` GCD normalization**, **zero division**).

Every comparison and arithmetic check reduces to pure integer multiplication, power-of-two scaling,
and integer inequality, making kernel verification of thousands of floating-point error-bound
certificates orders of magnitude faster than `ℚ`. -/

namespace PtxSem.Symbolic.Reconstruct.Numerics

open Spec.Numerics

/-- Exact dyadic rational representing `m * 2^e`. -/
structure Dy where
  m : Int
  e : Int
  deriving DecidableEq, Repr, Inhabited

namespace Dy

/-- Constant zero (`0 * 2^0`). -/
def zero : Dy := ⟨0, 0⟩

/-- Constant one (`1 * 2^0`). -/
def one : Dy := ⟨1, 0⟩

/-- Power of two (`1 * 2^k`). -/
def pow2 (k : Int) : Dy := ⟨1, k⟩

/-- Integer as a dyadic (`n * 2^0`). -/
def ofInt (n : Int) : Dy := ⟨n, 0⟩

/-- Negation (`(-m) * 2^e`). -/
def neg (d : Dy) : Dy := ⟨-d.m, d.e⟩

/-- Absolute value (`|m| * 2^e`). -/
def abs (d : Dy) : Dy := ⟨(d.m.natAbs : Int), d.e⟩

/-- Exact product (`(m₁ * m₂) * 2^(e₁ + e₂)`), O(1), zero GCD. -/
def mul (a b : Dy) : Dy :=
  if a.m == 0 || b.m == 0 then zero else ⟨a.m * b.m, a.e + b.e⟩

/-- Exact sum, aligning to `min a.e b.e`, zero GCD. -/
def add (a b : Dy) : Dy :=
  if a.m == 0 then b
  else if b.m == 0 then a
  else if a.e ≤ b.e then
    ⟨a.m + b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int), a.e⟩
  else
    ⟨a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) + b.m, b.e⟩

/-- Exact difference. -/
def sub (a b : Dy) : Dy := a.add b.neg

/-- Exact `≤` comparison, zero GCD. -/
def le (a b : Dy) : Bool :=
  if a.m == 0 then decide (0 ≤ b.m)
  else if b.m == 0 then decide (a.m ≤ 0)
  else if a.e ≤ b.e then
    decide (a.m ≤ b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int))
  else
    decide (a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) ≤ b.m)

/-- Exact `<` comparison, zero GCD. -/
def lt (a b : Dy) : Bool :=
  if a.m == 0 then decide (0 < b.m)
  else if b.m == 0 then decide (a.m < 0)
  else if a.e ≤ b.e then
    decide (a.m < b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int))
  else
    decide (a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) < b.m)

/-- Exact equality of values (independent of representation). -/
def eqVal (a b : Dy) : Bool := a.le b && b.le a

/-- Non-negativity check (`0 ≤ m`). -/
def nonneg (a : Dy) : Bool := decide (0 ≤ a.m)

/-- Positivity check (`0 < m`). -/
def pos (a : Dy) : Bool := decide (0 < a.m)

/-- Maximum of two dyadics. -/
def max (a b : Dy) : Dy := if a.le b then b else a

/-- Minimum of two dyadics. -/
def min (a b : Dy) : Dy := if a.le b then a else b

/-- Compare dyadic `a ≤ q` against a `ℚ` (pure integer arithmetic, zero GCD). -/
def leRat (a : Dy) (q : ℚ) : Bool :=
  if 0 ≤ a.e then
    decide (a.m * ((2 : Nat) ^ a.e.toNat : Int) * (q.den : Int) ≤ q.num)
  else
    decide (a.m * (q.den : Int) ≤ q.num * ((2 : Nat) ^ (-a.e).toNat : Int))

/-- Compare `q ≤ a` against a `ℚ` (pure integer arithmetic, zero GCD). -/
def ratLe (q : ℚ) (a : Dy) : Bool :=
  if 0 ≤ a.e then
    decide (q.num ≤ a.m * ((2 : Nat) ^ a.e.toNat : Int) * (q.den : Int))
  else
    decide (q.num * ((2 : Nat) ^ (-a.e).toNat : Int) ≤ a.m * (q.den : Int))

/-- Compare `a ≤ b + c * q` (for `allclose`: `rel * mag + abs ≤ atol + rtol * mag` without `ℚ` GCD).
Uses `a.leRat` on `a - b` or integer cross-multiplication with `q1, q2`. -/
def leRatLinear (lhs mag : Dy) (atol rtol : ℚ) : Bool :=
  -- Check `lhs ≤ atol + rtol * mag`
  -- Multiply by `atol.den * rtol.den` (both positive) and `2^(-minE)`:
  let dA : Int := atol.den
  let dR : Int := rtol.den
  let eMin := if lhs.e ≤ mag.e then (if lhs.e ≤ 0 then lhs.e else 0) else (if mag.e ≤ 0 then mag.e else 0)
  let sL : Int := ((2 : Nat) ^ (lhs.e - eMin).toNat : Int)
  let sM : Int := ((2 : Nat) ^ (mag.e - eMin).toNat : Int)
  let s0 : Int := ((2 : Nat) ^ (-eMin).toNat : Int)
  decide (lhs.m * sL * dA * dR ≤ atol.num * dR * s0 + rtol.num * dA * mag.m * sM)

/-! ## IEEE Format Constants as Exact `Dy` -/

/-- One rounding to nearest in format `F`: `2^(-F.p)`. -/
def nearestUnit (F : FloatFormat) : Dy := ⟨1, -(F.p : Int)⟩

/-- Smallest subnormal of `F`: `2^(F.emin - F.p + 1)`. -/
def subnormal (F : FloatFormat) : Dy := ⟨1, F.emin - F.p + 1⟩

/-- Under `.ftz`, smallest normal `2^F.emin`; else `0`. -/
def flushUnit (F : FloatFormat) (ftz : Bool) : Dy := if ftz then ⟨1, F.emin⟩ else zero

/-- Combined underflow/flush margin `subnormal F + flushUnit F ftz`. -/
def flushEta (F : FloatFormat) (ftz : Bool) : Dy := (subnormal F).add (flushUnit F ftz)

/-- Exact largest finite value of `F`: `(2^(mbits+1) - c) * 2^(emax - mbits)`. -/
def maxFinite (F : FloatFormat) : Dy :=
  ⟨((2 : Nat) ^ (F.mbits + 1) : Int) - (if F.nonFinite == .fn then 2 else 1), F.emax - F.mbits⟩

/-! ## Exact Denotation in Any Ordered Field `𝕜` -/

section FieldDenotation

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Exact value of `d` in field `𝕜`: `d.m * 2^d.e`. -/
def toField (d : Dy) : 𝕜 := (d.m : 𝕜) * (2 : 𝕜) ^ d.e

@[simp] theorem toField_zero : (zero.toField : 𝕜) = 0 := by simp [toField, zero]
@[simp] theorem toField_one : (one.toField : 𝕜) = 1 := by simp [toField, one]
@[simp] theorem toField_pow2 (k : Int) : ((pow2 k).toField : 𝕜) = (2 : 𝕜) ^ k := by
  simp [toField, pow2]
@[simp] theorem toField_ofInt (n : Int) : ((ofInt n).toField : 𝕜) = (n : 𝕜) := by
  simp [toField, ofInt]
@[simp] theorem toField_neg (d : Dy) : (d.neg.toField : 𝕜) = -(d.toField : 𝕜) := by
  simp [toField, neg]

theorem toField_abs (d : Dy) : (d.abs.toField : 𝕜) = |(d.toField : 𝕜)| := by
  have hpow : (0 : 𝕜) < (2 : 𝕜) ^ d.e := zpow_pos (by norm_num) _
  simp only [toField, abs, abs_mul, abs_of_pos hpow]
  congr 1
  rw [← Int.cast_abs, Int.abs_eq_natAbs]

private theorem two_zpow_pos (k : Int) : (0 : 𝕜) < (2 : 𝕜) ^ k := zpow_pos (by norm_num) k

private theorem two_nat_pow_cast {k : Int} (hk : 0 ≤ k) :
    (((2 : Nat) ^ k.toNat : Int) : 𝕜) = (2 : 𝕜) ^ k := by
  have h1 : (((2 : Nat) ^ k.toNat : Int) : 𝕜) = ((2 : 𝕜) ^ k.toNat) := by push_cast; rfl
  rw [h1, ← zpow_natCast, Int.toNat_of_nonneg hk]

theorem toField_mul (a b : Dy) : ((a.mul b).toField : 𝕜) = (a.toField : 𝕜) * (b.toField : 𝕜) := by
  unfold mul
  split_ifs with h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ha | hb
    · simp [toField, zero, ha]
    · simp [toField, zero, hb]
  · simp only [toField, zpow_add₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]
    push_cast; ring

theorem toField_add (a b : Dy) : ((a.add b).toField : 𝕜) = (a.toField : 𝕜) + (b.toField : 𝕜) := by
  unfold add
  split_ifs with ha hb hab
  · simp only [beq_iff_eq] at ha; simp [toField, ha]
  · simp only [beq_iff_eq] at hb; simp [toField, hb]
  · have hnn : 0 ≤ b.e - a.e := by omega
    simp only [toField]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hpow : (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (2 : 𝕜) ^ b.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    calc ((a.m : 𝕜) + (b.m : 𝕜) * (2 : 𝕜) ^ (b.e - a.e)) * (2 : 𝕜) ^ a.e
        = (a.m : 𝕜) * (2 : 𝕜) ^ a.e + (b.m : 𝕜) * ((2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e) := by ring
      _ = (a.m : 𝕜) * (2 : 𝕜) ^ a.e + (b.m : 𝕜) * (2 : 𝕜) ^ b.e := by rw [hpow]
  · have hnn : 0 ≤ a.e - b.e := by omega
    simp only [toField]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hpow : (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (2 : 𝕜) ^ a.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    calc ((a.m : 𝕜) * (2 : 𝕜) ^ (a.e - b.e) + (b.m : 𝕜)) * (2 : 𝕜) ^ b.e
        = (a.m : 𝕜) * ((2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e) + (b.m : 𝕜) * (2 : 𝕜) ^ b.e := by ring
      _ = (a.m : 𝕜) * (2 : 𝕜) ^ a.e + (b.m : 𝕜) * (2 : 𝕜) ^ b.e := by rw [hpow]

theorem toField_sub (a b : Dy) : ((a.sub b).toField : 𝕜) = (a.toField : 𝕜) - (b.toField : 𝕜) := by
  simp [sub, toField_add, toField_neg, sub_eq_add_neg]

theorem le_sound {a b : Dy} (h : a.le b = true) : (a.toField : 𝕜) ≤ (b.toField : 𝕜) := by
  unfold le at h
  split_ifs at h with ha hb hab
  · simp only [beq_iff_eq] at ha
    simp only [decide_eq_true_eq] at h
    have hb0 : (0 : 𝕜) ≤ (b.m : 𝕜) := by exact_mod_cast h
    simp only [toField, ha, Int.cast_zero, zero_mul]
    exact mul_nonneg hb0 (two_zpow_pos b.e).le
  · simp only [beq_iff_eq] at hb
    simp only [decide_eq_true_eq] at h
    have ha0 : (a.m : 𝕜) ≤ 0 := by exact_mod_cast h
    simp only [toField, hb, Int.cast_zero, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg ha0 (two_zpow_pos a.e).le
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ b.e - a.e := by omega
    have hK : (a.m : 𝕜) ≤ (b.m : 𝕜) * (((2 : Nat) ^ (b.e - a.e).toNat : Int) : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos a.e).le
    have hpow : (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (2 : 𝕜) ^ b.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (b.m : 𝕜) * (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (b.m : 𝕜) * (2 : 𝕜) ^ b.e by
      rw [mul_assoc, hpow]]
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ a.e - b.e := by omega
    have hK : (a.m : 𝕜) * (((2 : Nat) ^ (a.e - b.e).toNat : Int) : 𝕜) ≤ (b.m : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos b.e).le
    have hpow : (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (2 : 𝕜) ^ a.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (a.m : 𝕜) * (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (a.m : 𝕜) * (2 : 𝕜) ^ a.e by
      rw [mul_assoc, hpow]]

theorem lt_sound {a b : Dy} (h : a.lt b = true) : (a.toField : 𝕜) < (b.toField : 𝕜) := by
  unfold lt at h
  split_ifs at h with ha hb hab
  · simp only [beq_iff_eq] at ha
    simp only [decide_eq_true_eq] at h
    have hb0 : (0 : 𝕜) < (b.m : 𝕜) := by exact_mod_cast h
    simp only [toField, ha, Int.cast_zero, zero_mul]
    exact mul_pos hb0 (two_zpow_pos b.e)
  · simp only [beq_iff_eq] at hb
    simp only [decide_eq_true_eq] at h
    have ha0 : (a.m : 𝕜) < 0 := by exact_mod_cast h
    simp only [toField, hb, Int.cast_zero, zero_mul]
    exact mul_neg_of_neg_of_pos ha0 (two_zpow_pos a.e)
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ b.e - a.e := by omega
    have hK : (a.m : 𝕜) < (b.m : 𝕜) * (((2 : Nat) ^ (b.e - a.e).toNat : Int) : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_lt_mul_of_pos_right hK (two_zpow_pos a.e)
    have hpow : (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (2 : 𝕜) ^ b.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (b.m : 𝕜) * (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (b.m : 𝕜) * (2 : 𝕜) ^ b.e by
      rw [mul_assoc, hpow]]
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ a.e - b.e := by omega
    have hK : (a.m : 𝕜) * (((2 : Nat) ^ (a.e - b.e).toNat : Int) : 𝕜) < (b.m : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_lt_mul_of_pos_right hK (two_zpow_pos b.e)
    have hpow : (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (2 : 𝕜) ^ a.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (a.m : 𝕜) * (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (a.m : 𝕜) * (2 : 𝕜) ^ a.e by
      rw [mul_assoc, hpow]]

theorem nonneg_sound {a : Dy} (h : a.nonneg = true) : (0 : 𝕜) ≤ (a.toField : 𝕜) := by
  simp only [nonneg, decide_eq_true_eq] at h
  have hK : (0 : 𝕜) ≤ (a.m : 𝕜) := by exact_mod_cast h
  exact mul_nonneg hK (two_zpow_pos a.e).le

theorem pos_sound {a : Dy} (h : a.pos = true) : (0 : 𝕜) < (a.toField : 𝕜) := by
  simp only [pos, decide_eq_true_eq] at h
  have hK : (0 : 𝕜) < (a.m : 𝕜) := by exact_mod_cast h
  exact mul_pos hK (two_zpow_pos a.e)

theorem le_false_sound {a b : Dy} (h : a.le b = false) : (b.toField : 𝕜) < (a.toField : 𝕜) := by
  unfold le at h
  split_ifs at h with ha hb hab
  · simp only [beq_iff_eq] at ha
    simp only [decide_eq_false_iff_not, not_le] at h
    have hb0 : (b.m : 𝕜) < 0 := by exact_mod_cast h
    simp only [toField, ha, Int.cast_zero, zero_mul]
    exact mul_neg_of_neg_of_pos hb0 (two_zpow_pos b.e)
  · simp only [beq_iff_eq] at hb
    simp only [decide_eq_false_iff_not, not_le] at h
    have ha0 : (0 : 𝕜) < (a.m : 𝕜) := by exact_mod_cast h
    simp only [toField, hb, Int.cast_zero, zero_mul]
    exact mul_pos ha0 (two_zpow_pos a.e)
  · simp only [decide_eq_false_iff_not, not_le] at h
    have hnn : 0 ≤ b.e - a.e := by omega
    have hK : (b.m : 𝕜) * (((2 : Nat) ^ (b.e - a.e).toNat : Int) : 𝕜) < (a.m : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_lt_mul_of_pos_right hK (two_zpow_pos a.e)
    have hpow : (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (2 : 𝕜) ^ b.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (b.m : 𝕜) * (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (b.m : 𝕜) * (2 : 𝕜) ^ b.e by
      rw [mul_assoc, hpow]]
  · simp only [decide_eq_false_iff_not, not_le] at h
    have hnn : 0 ≤ a.e - b.e := by omega
    have hK : (b.m : 𝕜) < (a.m : 𝕜) * (((2 : Nat) ^ (a.e - b.e).toNat : Int) : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_lt_mul_of_pos_right hK (two_zpow_pos b.e)
    have hpow : (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (2 : 𝕜) ^ a.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (a.m : 𝕜) * (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (a.m : 𝕜) * (2 : 𝕜) ^ a.e by
      rw [mul_assoc, hpow]]

theorem toField_max (a b : Dy) : ((a.max b).toField : 𝕜) = Max.max (a.toField : 𝕜) (b.toField : 𝕜) := by
  unfold max
  cases h : a.le b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (max_eq_left (le_false_sound h).le).symm
  · simp only [↓reduceIte]
    exact (max_eq_right (le_sound h)).symm

theorem toField_min (a b : Dy) : ((a.min b).toField : 𝕜) = Min.min (a.toField : 𝕜) (b.toField : 𝕜) := by
  unfold min
  cases h : a.le b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (min_eq_right (le_false_sound h).le).symm
  · simp only [↓reduceIte]
    exact (min_eq_left (le_sound h)).symm

theorem leRat_sound {a : Dy} {q : ℚ} (h : a.leRat q = true) : (a.toField : 𝕜) ≤ (q : 𝕜) := by
  have hdenPos : (0 : 𝕜) < (q.den : 𝕜) := Nat.cast_pos.mpr q.pos
  have hqCast : (q : 𝕜) = (q.num : 𝕜) / (q.den : 𝕜) := Rat.cast_def q
  rw [hqCast, le_div_iff₀ hdenPos]
  unfold leRat at h
  split_ifs at h with he
  · simp only [decide_eq_true_eq] at h
    have hK : (a.m : 𝕜) * (((2 : Nat) ^ a.e.toNat : Int) : 𝕜) * (q.den : 𝕜) ≤ (q.num : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast he] at hK
    simpa [toField] using hK
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ -a.e := by omega
    have hK : (a.m : 𝕜) * (q.den : 𝕜) ≤ (q.num : 𝕜) * (((2 : Nat) ^ (-a.e).toNat : Int) : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos a.e).le
    have hpow : (2 : 𝕜) ^ (-a.e) * (2 : 𝕜) ^ a.e = 1 := by
      rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
    simp only [toField]
    calc (a.m : 𝕜) * (2 : 𝕜) ^ a.e * (q.den : 𝕜)
        = (a.m : 𝕜) * (q.den : 𝕜) * (2 : 𝕜) ^ a.e := by ring
      _ ≤ (q.num : 𝕜) * (2 : 𝕜) ^ (-a.e) * (2 : 𝕜) ^ a.e := hmul
      _ = (q.num : 𝕜) := by rw [mul_assoc, hpow, mul_one]

theorem ratLe_sound {q : ℚ} {a : Dy} (h : ratLe q a = true) : (q : 𝕜) ≤ (a.toField : 𝕜) := by
  have hdenPos : (0 : 𝕜) < (q.den : 𝕜) := Nat.cast_pos.mpr q.pos
  have hqCast : (q : 𝕜) = (q.num : 𝕜) / (q.den : 𝕜) := Rat.cast_def q
  rw [hqCast, div_le_iff₀ hdenPos]
  unfold ratLe at h
  split_ifs at h with he
  · simp only [decide_eq_true_eq] at h
    have hK : (q.num : 𝕜) ≤ (a.m : 𝕜) * (((2 : Nat) ^ a.e.toNat : Int) : 𝕜) * (q.den : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast he] at hK
    simpa [toField] using hK
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ -a.e := by omega
    have hK : (q.num : 𝕜) * (((2 : Nat) ^ (-a.e).toNat : Int) : 𝕜) ≤ (a.m : 𝕜) * (q.den : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos a.e).le
    have hpow : (2 : 𝕜) ^ (-a.e) * (2 : 𝕜) ^ a.e = 1 := by
      rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
    simp only [toField]
    calc (q.num : 𝕜) = (q.num : 𝕜) * (2 : 𝕜) ^ (-a.e) * (2 : 𝕜) ^ a.e := by rw [mul_assoc, hpow, mul_one]
      _ ≤ (a.m : 𝕜) * (q.den : 𝕜) * (2 : 𝕜) ^ a.e := hmul
      _ = (a.m : 𝕜) * (2 : 𝕜) ^ a.e * (q.den : 𝕜) := by ring

theorem leRatLinear_sound {lhs mag : Dy} {atol rtol : ℚ} (h : leRatLinear lhs mag atol rtol = true) :
    (lhs.toField : 𝕜) ≤ (atol : 𝕜) + (rtol : 𝕜) * (mag.toField : 𝕜) := by
  unfold leRatLinear at h
  dsimp only at h
  simp only [decide_eq_true_eq] at h
  set eMin : Int := if lhs.e ≤ mag.e then (if lhs.e ≤ 0 then lhs.e else 0) else (if mag.e ≤ 0 then mag.e else 0)
  have heL : 0 ≤ lhs.e - eMin := by dsimp only [eMin]; split_ifs <;> omega
  have heM : 0 ≤ mag.e - eMin := by dsimp only [eMin]; split_ifs <;> omega
  have he0 : 0 ≤ -eMin := by dsimp only [eMin]; split_ifs <;> omega
  have hdA : (0 : 𝕜) < (atol.den : 𝕜) := Nat.cast_pos.mpr atol.pos
  have hdR : (0 : 𝕜) < (rtol.den : 𝕜) := Nat.cast_pos.mpr rtol.pos
  have hK : (lhs.m : 𝕜) * (((2 : Nat) ^ (lhs.e - eMin).toNat : Int) : 𝕜) * (atol.den : 𝕜) * (rtol.den : 𝕜) ≤
      (atol.num : 𝕜) * (rtol.den : 𝕜) * (((2 : Nat) ^ (-eMin).toNat : Int) : 𝕜) +
      (rtol.num : 𝕜) * (atol.den : 𝕜) * (mag.m : 𝕜) * (((2 : Nat) ^ (mag.e - eMin).toNat : Int) : 𝕜) := by
    exact_mod_cast h
  rw [two_nat_pow_cast heL, two_nat_pow_cast he0, two_nat_pow_cast heM] at hK
  have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos eMin).le
  have hL : (2 : 𝕜) ^ (lhs.e - eMin) * (2 : 𝕜) ^ eMin = (2 : 𝕜) ^ lhs.e := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; omega
  have hM : (2 : 𝕜) ^ (mag.e - eMin) * (2 : 𝕜) ^ eMin = (2 : 𝕜) ^ mag.e := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; omega
  have h0 : (2 : 𝕜) ^ (-eMin) * (2 : 𝕜) ^ eMin = 1 := by
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have hscaled : (lhs.toField : 𝕜) * ((atol.den : 𝕜) * (rtol.den : 𝕜)) ≤
      ((atol : 𝕜) + (rtol : 𝕜) * (mag.toField : 𝕜)) * ((atol.den : 𝕜) * (rtol.den : 𝕜)) := by
    have hA : (atol : 𝕜) * (atol.den : 𝕜) = (atol.num : 𝕜) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hdA.ne']
    have hR : (rtol : 𝕜) * (rtol.den : 𝕜) = (rtol.num : 𝕜) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hdR.ne']
    have hLHS : (lhs.toField : 𝕜) * ((atol.den : 𝕜) * (rtol.den : 𝕜)) =
        (lhs.m : 𝕜) * (2 : 𝕜) ^ (lhs.e - eMin) * (atol.den : 𝕜) * (rtol.den : 𝕜) * (2 : 𝕜) ^ eMin := by
      simp only [toField]; rw [← hL]; ring
    have hRHS : ((atol : 𝕜) + (rtol : 𝕜) * (mag.toField : 𝕜)) * ((atol.den : 𝕜) * (rtol.den : 𝕜)) =
        ((atol.num : 𝕜) * (rtol.den : 𝕜) * (2 : 𝕜) ^ (-eMin) +
          (rtol.num : 𝕜) * (atol.den : 𝕜) * (mag.m : 𝕜) * (2 : 𝕜) ^ (mag.e - eMin)) * (2 : 𝕜) ^ eMin := by
      calc ((atol : 𝕜) + (rtol : 𝕜) * (mag.toField : 𝕜)) * ((atol.den : 𝕜) * (rtol.den : 𝕜))
          = ((atol : 𝕜) * (atol.den : 𝕜)) * (rtol.den : 𝕜) +
            ((rtol : 𝕜) * (rtol.den : 𝕜)) * (atol.den : 𝕜) * (mag.toField : 𝕜) := by ring
        _ = (atol.num : 𝕜) * (rtol.den : 𝕜) * 1 +
            (rtol.num : 𝕜) * (atol.den : 𝕜) * ((mag.m : 𝕜) * (2 : 𝕜) ^ mag.e) := by
            rw [hA, hR, mul_one]; simp [toField]
        _ = (atol.num : 𝕜) * (rtol.den : 𝕜) * ((2 : 𝕜) ^ (-eMin) * (2 : 𝕜) ^ eMin) +
            (rtol.num : 𝕜) * (atol.den : 𝕜) * ((mag.m : 𝕜) * ((2 : 𝕜) ^ (mag.e - eMin) * (2 : 𝕜) ^ eMin)) := by
            rw [h0, hM]
        _ = _ := by ring
    rw [hLHS, hRHS]; exact hmul
  exact le_of_mul_le_mul_right hscaled (mul_pos hdA hdR)

theorem nearestUnit_toField (F : FloatFormat) :
    ((nearestUnit F).toField : 𝕜) = (2 : 𝕜) ^ (-(F.p : ℤ)) := by
  simp [nearestUnit, toField]

theorem subnormal_toField (F : FloatFormat) :
    ((subnormal F).toField : 𝕜) = (2 : 𝕜) ^ (F.emin - F.p + 1) := by
  simp [subnormal, toField]

theorem flushUnit_toField (F : FloatFormat) (ftz : Bool) :
    ((flushUnit F ftz).toField : 𝕜) = if ftz then (2 : 𝕜) ^ F.emin else 0 := by
  cases ftz <;> simp [flushUnit, toField, zero]

theorem flushEta_toField (F : FloatFormat) (ftz : Bool) :
    ((flushEta F ftz).toField : 𝕜) = (2 : 𝕜) ^ (F.emin - F.p + 1) + (if ftz then (2 : 𝕜) ^ F.emin else 0) := by
  simp [flushEta, toField_add, subnormal_toField, flushUnit_toField]

theorem maxFinite_toField [FloorRing 𝕜] (F : FloatFormat) :
    ((maxFinite F).toField : 𝕜) = F.maxFinite := by
  unfold maxFinite FloatFormat.maxFinite toField
  have hmb : (2 : 𝕜) ^ (F.mbits + 1 : ℕ) * (2 : 𝕜) ^ (-(F.mbits : ℤ)) = 2 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [show (F.mbits : ℤ) + 1 + -(F.mbits : ℤ) = 1 by ring, zpow_one]
  have hexp : (2 : 𝕜) ^ (F.emax - (F.mbits : ℤ)) = (2 : 𝕜) ^ (-(F.mbits : ℤ)) * (2 : 𝕜) ^ F.emax := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  rw [hexp]
  cases hnf : F.nonFinite <;> simp only [hnf, beq_self_eq_true, reduceCtorEq, beq_iff_eq, ↓reduceIte] <;>
    push_cast <;> linear_combination (2 : 𝕜) ^ F.emax * hmb

end FieldDenotation

end Dy

end PtxSem.Symbolic.Reconstruct.Numerics
