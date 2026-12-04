import Spec.Numerics.FloatFormat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The standard model of rounding

How far `roundTo` (`Spec/Numerics/Round.lean`) moves a value: half a spacing of the grid at it,
which is at most `2^-p` of the value in the normal range and half the smallest subnormal below it.
Together, for every `x`,

```
|roundTo p emin x - x| ≤ 2^-p · |x| + 2^(emin - p)
```

the error of one rounded step in the induction of `ErrorBound/README.md`: `u = 2^-p` relative,
`η = 2^(emin - p)` absolute (`halfSubnormal` of `FP.fit`).
-/

namespace ErrorBound

open Spec.Numerics

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- Rounding half to even moves a value by at most `1/2`. -/
theorem abs_roundEven_sub_le (y : 𝕜) : |(roundEven y : 𝕜) - y| ≤ 1 / 2 := by
  have hfloor := Int.floor_le y
  have hfloor' := Int.lt_floor_add_one y
  unfold roundEven
  dsimp only
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem ulp_pos (p : ℕ) (emin : ℤ) (x : 𝕜) : 0 < ulp p emin x :=
  zpow_pos (by norm_num) _

theorem roundTo_zero (p : ℕ) (emin : ℤ) : roundTo p emin (0 : 𝕜) = 0 := by
  simp [roundTo, roundEven, Int.floor_zero]

/-- Rounding moves a value by at most half the grid's spacing at it. -/
theorem abs_roundTo_sub_le_half_ulp (p : ℕ) (emin : ℤ) (x : 𝕜) :
    |roundTo p emin x - x| ≤ ulp p emin x / 2 := by
  have hulp := ulp_pos p emin x
  have hstep : roundTo p emin x - x =
      ulp p emin x * ((roundEven (x / ulp p emin x) : 𝕜) - x / ulp p emin x) := by
    unfold roundTo
    field_simp
  rw [hstep, abs_mul, abs_of_pos hulp]
  calc ulp p emin x * |(roundEven (x / ulp p emin x) : 𝕜) - x / ulp p emin x|
      ≤ ulp p emin x * (1 / 2) := by gcongr; exact abs_roundEven_sub_le _
    _ = ulp p emin x / 2 := by ring

/-- In the normal range (`2^emin ≤ |x|`) rounding moves a value by at most `2^-p` of it. -/
theorem abs_roundTo_sub_le_normal (p : ℕ) (emin : ℤ) (x : 𝕜) (hx : (2 : 𝕜) ^ emin ≤ |x|) :
    |roundTo p emin x - x| ≤ 2 ^ (-(p : ℤ)) * |x| := by
  have habs : 0 < |x| := lt_of_lt_of_le (zpow_pos (by norm_num) _) hx
  have hlog : emin ≤ Int.log 2 |x| :=
    (Int.zpow_le_iff_le_log (b := 2) (by norm_num) habs).mp (by exact_mod_cast hx)
  have hpow : (2 : 𝕜) ^ Int.log 2 |x| ≤ |x| := by
    exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) habs
  have hhalf : ulp p emin x / 2 = 2 ^ Int.log 2 |x| * 2 ^ (-(p : ℤ)) := by
    unfold ulp
    rw [max_eq_left hlog,
      show Int.log 2 |x| - ((p : ℤ) - 1) = Int.log 2 |x| + -(p : ℤ) + 1 by ring,
      zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one]
    ring
  calc |roundTo p emin x - x| ≤ ulp p emin x / 2 := abs_roundTo_sub_le_half_ulp p emin x
    _ = 2 ^ Int.log 2 |x| * 2 ^ (-(p : ℤ)) := hhalf
    _ ≤ |x| * 2 ^ (-(p : ℤ)) := mul_le_mul_of_nonneg_right hpow (zpow_pos (by norm_num) _).le
    _ = 2 ^ (-(p : ℤ)) * |x| := mul_comm _ _

/-- Below the normal range (`|x| < 2^emin`) rounding moves a value by at most half the smallest
subnormal, `2^(emin - p)`. -/
theorem abs_roundTo_sub_le_subnormal (p : ℕ) (emin : ℤ) (x : 𝕜) (hx : |x| < (2 : 𝕜) ^ emin) :
    |roundTo p emin x - x| ≤ 2 ^ (emin - p) := by
  rcases eq_or_ne x 0 with rfl | hzero
  · rw [roundTo_zero, sub_zero, abs_zero]
    exact (zpow_pos (by norm_num) _).le
  have habs : 0 < |x| := abs_pos.mpr hzero
  have hlog : Int.log 2 |x| < emin :=
    (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) habs).mp (by exact_mod_cast hx)
  have hhalf : ulp p emin x / 2 = 2 ^ (emin - p) := by
    unfold ulp
    rw [max_eq_right hlog.le,
      show emin - ((p : ℤ) - 1) = emin - p + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]
    ring
  exact hhalf ▸ abs_roundTo_sub_le_half_ulp p emin x

/-- The standard model: rounding moves a value by at most `2^-p` of it plus half the smallest
subnormal. -/
theorem abs_roundTo_sub_le (p : ℕ) (emin : ℤ) (x : 𝕜) :
    |roundTo p emin x - x| ≤ 2 ^ (-(p : ℤ)) * |x| + 2 ^ (emin - p) := by
  have hrel : 0 ≤ (2 : 𝕜) ^ (-(p : ℤ)) * |x| :=
    mul_nonneg (zpow_pos (by norm_num) _).le (abs_nonneg x)
  have habs : 0 ≤ (2 : 𝕜) ^ (emin - p) := (zpow_pos (by norm_num) _).le
  rcases le_or_gt ((2 : 𝕜) ^ emin) |x| with hx | hx
  · linarith [abs_roundTo_sub_le_normal p emin x hx]
  · linarith [abs_roundTo_sub_le_subnormal p emin x hx]

/-- The standard model in format `F`: `u = 2^-p`, `η = 2^(emin - p)`. -/
theorem FloatFormat.abs_round_sub_le (F : FloatFormat) (x : 𝕜) :
    |F.round x - x| ≤ 2 ^ (-(F.p : ℤ)) * |x| + 2 ^ (F.emin - F.p) :=
  abs_roundTo_sub_le F.p F.emin x

/-! ## The directed rounding modes

`.rm`, `.rp` and `.rz` of a PTX float instruction, on the grid `roundTo` rounds to: the grid's
values at `x` are the multiples of `ulp p emin x`. Each moves a value by less than one spacing,
`2^(1-p)` of it in the normal range: twice the bound of rounding to nearest. -/

/-- Round toward `-∞`: the largest value of the grid at most `x`. -/
def roundDown (p : ℕ) (emin : ℤ) (x : 𝕜) : 𝕜 := ulp p emin x * ⌊x / ulp p emin x⌋

/-- Round toward `+∞`: the smallest value of the grid at least `x`. -/
def roundUp (p : ℕ) (emin : ℤ) (x : 𝕜) : 𝕜 := ulp p emin x * ⌈x / ulp p emin x⌉

/-- Round toward zero: down for a value at least 0, up below it. -/
def roundTowardZero (p : ℕ) (emin : ℤ) (x : 𝕜) : 𝕜 :=
  if 0 ≤ x then roundDown p emin x else roundUp p emin x

theorem abs_roundDown_sub_le_ulp (p : ℕ) (emin : ℤ) (x : 𝕜) :
    |roundDown p emin x - x| ≤ ulp p emin x := by
  have hulp := ulp_pos p emin x
  have hfloor := Int.floor_le (x / ulp p emin x)
  have hfloor' := Int.lt_floor_add_one (x / ulp p emin x)
  have hstep : roundDown p emin x - x =
      ulp p emin x * ((⌊x / ulp p emin x⌋ : 𝕜) - x / ulp p emin x) := by
    unfold roundDown
    field_simp
  rw [hstep, abs_mul, abs_of_pos hulp]
  have : |(⌊x / ulp p emin x⌋ : 𝕜) - x / ulp p emin x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc ulp p emin x * |(⌊x / ulp p emin x⌋ : 𝕜) - x / ulp p emin x|
      ≤ ulp p emin x * 1 := mul_le_mul_of_nonneg_left this hulp.le
    _ = ulp p emin x := mul_one _

theorem abs_roundUp_sub_le_ulp (p : ℕ) (emin : ℤ) (x : 𝕜) :
    |roundUp p emin x - x| ≤ ulp p emin x := by
  have hulp := ulp_pos p emin x
  have hceil := Int.le_ceil (x / ulp p emin x)
  have hceil' := Int.ceil_lt_add_one (x / ulp p emin x)
  have hstep : roundUp p emin x - x =
      ulp p emin x * ((⌈x / ulp p emin x⌉ : 𝕜) - x / ulp p emin x) := by
    unfold roundUp
    field_simp
  rw [hstep, abs_mul, abs_of_pos hulp]
  have : |(⌈x / ulp p emin x⌉ : 𝕜) - x / ulp p emin x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc ulp p emin x * |(⌈x / ulp p emin x⌉ : 𝕜) - x / ulp p emin x|
      ≤ ulp p emin x * 1 := mul_le_mul_of_nonneg_left this hulp.le
    _ = ulp p emin x := mul_one _

theorem abs_roundTowardZero_sub_le_ulp (p : ℕ) (emin : ℤ) (x : 𝕜) :
    |roundTowardZero p emin x - x| ≤ ulp p emin x := by
  unfold roundTowardZero
  split_ifs
  · exact abs_roundDown_sub_le_ulp p emin x
  · exact abs_roundUp_sub_le_ulp p emin x

theorem roundDown_zero (p : ℕ) (emin : ℤ) : roundDown p emin (0 : 𝕜) = 0 := by
  simp [roundDown]

theorem roundUp_zero (p : ℕ) (emin : ℤ) : roundUp p emin (0 : 𝕜) = 0 := by
  simp [roundUp]

theorem roundTowardZero_zero (p : ℕ) (emin : ℤ) : roundTowardZero p emin (0 : 𝕜) = 0 := by
  simp [roundTowardZero, roundDown]

/-- A rounding within one spacing of the grid, which keeps 0: at most `2^(1-p)` of the value plus
the smallest subnormal. -/
theorem abs_sub_le_of_le_ulp (p : ℕ) (emin : ℤ) (x rounded : 𝕜)
    (hrounded : |rounded - x| ≤ ulp p emin x) (hzero : x = 0 → rounded = 0) :
    |rounded - x| ≤ 2 ^ (1 - (p : ℤ)) * |x| + 2 ^ (emin - p + 1) := by
  have two_pos' : (0 : 𝕜) < 2 := by norm_num
  have hrel : 0 ≤ (2 : 𝕜) ^ (1 - (p : ℤ)) * |x| := mul_nonneg (zpow_pos two_pos' _).le (abs_nonneg x)
  have habs : 0 ≤ (2 : 𝕜) ^ (emin - p + 1) := (zpow_pos two_pos' _).le
  rcases eq_or_ne x 0 with rfl | hzero'
  · rw [hzero rfl, sub_zero, abs_zero]
    linarith
  have hx : 0 < |x| := abs_pos.mpr hzero'
  rcases le_or_gt ((2 : 𝕜) ^ emin) |x| with hnormal | hsub
  · have hlog : emin ≤ Int.log 2 |x| :=
      (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx).mp (by exact_mod_cast hnormal)
    have hpow : (2 : 𝕜) ^ Int.log 2 |x| ≤ |x| := by
      exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) hx
    have hulp : ulp p emin x = 2 ^ Int.log 2 |x| * 2 ^ (1 - (p : ℤ)) := by
      unfold ulp
      rw [max_eq_left hlog, show Int.log 2 |x| - ((p : ℤ) - 1) = Int.log 2 |x| + (1 - (p : ℤ)) by ring,
        zpow_add₀ two_ne_zero]
    have : ulp p emin x ≤ 2 ^ (1 - (p : ℤ)) * |x| := by
      rw [hulp, mul_comm]
      exact mul_le_mul_of_nonneg_left hpow (zpow_pos two_pos' _).le
    linarith
  · have hlog : Int.log 2 |x| < emin :=
      (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hx).mp (by exact_mod_cast hsub)
    have hulp : ulp p emin x = 2 ^ (emin - p + 1) := by
      unfold ulp
      rw [max_eq_right hlog.le, show emin - ((p : ℤ) - 1) = emin - p + 1 by ring]
    linarith

theorem abs_roundDown_sub_le (p : ℕ) (emin : ℤ) (x : 𝕜) :
    |roundDown p emin x - x| ≤ 2 ^ (1 - (p : ℤ)) * |x| + 2 ^ (emin - p + 1) :=
  abs_sub_le_of_le_ulp p emin x _ (abs_roundDown_sub_le_ulp p emin x)
    (fun h => by subst h; exact roundDown_zero p emin)

theorem abs_roundUp_sub_le (p : ℕ) (emin : ℤ) (x : 𝕜) :
    |roundUp p emin x - x| ≤ 2 ^ (1 - (p : ℤ)) * |x| + 2 ^ (emin - p + 1) :=
  abs_sub_le_of_le_ulp p emin x _ (abs_roundUp_sub_le_ulp p emin x)
    (fun h => by subst h; exact roundUp_zero p emin)

theorem abs_roundTowardZero_sub_le (p : ℕ) (emin : ℤ) (x : 𝕜) :
    |roundTowardZero p emin x - x| ≤ 2 ^ (1 - (p : ℤ)) * |x| + 2 ^ (emin - p + 1) :=
  abs_sub_le_of_le_ulp p emin x _ (abs_roundTowardZero_sub_le_ulp p emin x)
    (fun h => by subst h; exact roundTowardZero_zero p emin)

/-- Where `|x|` is below `N + 1/2` spacings of the grid at it, the rounded value is within `N`
spacings. -/
theorem abs_roundTo_le_of_lt (p : ℕ) (emin : ℤ) (x : 𝕜) (N : ℤ)
    (hx : |x| < (N + 1 / 2) * ulp p emin x) : |roundTo p emin x| ≤ N * ulp p emin x := by
  have hulp := ulp_pos p emin x
  have hy : |x / ulp p emin x| < N + 1 / 2 := by
    rw [abs_div, abs_of_pos hulp, div_lt_iff₀ hulp]
    exact hx
  have hround := abs_roundEven_sub_le (x / ulp p emin x)
  rw [abs_lt] at hy
  rw [abs_le] at hround
  have hupper : roundEven (x / ulp p emin x) < N + 1 := by
    have : (roundEven (x / ulp p emin x) : 𝕜) < N + 1 := by linarith
    exact_mod_cast this
  have hlower : -N - 1 < roundEven (x / ulp p emin x) := by
    have : -(N : 𝕜) - 1 < roundEven (x / ulp p emin x) := by linarith
    exact_mod_cast this
  have hint : |(roundEven (x / ulp p emin x) : 𝕜)| ≤ N := by
    rw [abs_le]
    constructor
    · have : -N ≤ roundEven (x / ulp p emin x) := by omega
      exact_mod_cast this
    · have : roundEven (x / ulp p emin x) ≤ N := by omega
      exact_mod_cast this
  unfold roundTo
  rw [abs_mul, abs_of_pos hulp, mul_comm]
  exact mul_le_mul_of_nonneg_right hint hulp.le

/-- Below the overflow threshold `maxFinite + 2^(emax - p)` (half a spacing past the largest finite
value), the rounded value is finite: at most `maxFinite`. -/
theorem FloatFormat.abs_round_le_maxFinite (F : FloatFormat) (hrange : F.emin ≤ F.emax)
    (hfn : F.nonFinite = .fn → 1 ≤ F.mbits) (x : 𝕜)
    (hx : |x| < F.maxFinite + 2 ^ (F.emax - F.p)) : |F.round x| ≤ F.maxFinite := by
  have two_pos' : (0 : 𝕜) < 2 := by norm_num
  have hp : (F.p : ℤ) = F.mbits + 1 := by simp [FloatFormat.p]
  -- `maxFinite = 2^(emax+1) - c · t`, `t = 2^(emax - mbits)` the spacing of the top binade
  set c : ℤ := if F.nonFinite = .fn then 2 else 1 with hc
  set t : 𝕜 := 2 ^ (F.emax - F.mbits) with ht
  have htpos : 0 < t := zpow_pos two_pos' _
  have hc1 : 1 ≤ c := by rw [hc]; split_ifs <;> norm_num
  have hct : (c : 𝕜) * t ≤ 2 ^ F.emax := by
    rw [hc]
    split_ifs with h
    · have hm := hfn h
      push_cast
      calc (2 : 𝕜) * 2 ^ (F.emax - F.mbits) = 2 ^ (F.emax - F.mbits + 1) := by
            rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]
        _ ≤ 2 ^ F.emax := zpow_le_zpow_right₀ (by norm_num) (by omega)
    · push_cast
      rw [one_mul]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hmax : F.maxFinite = 2 * 2 ^ F.emax - (c : 𝕜) * t := by
    have hsplit : (2 : 𝕜) ^ (-(F.mbits : ℤ)) * 2 ^ F.emax = t := by
      rw [ht, ← zpow_add₀ two_ne_zero]
      ring_nf
    unfold FloatFormat.maxFinite
    rw [hc]
    split_ifs
    · push_cast
      linear_combination (-2 : 𝕜) * hsplit
    · push_cast
      linear_combination (-1 : 𝕜) * hsplit
  have hhalf : (2 : 𝕜) ^ (F.emax - F.p) = t / 2 := by
    rw [ht, hp, show F.emax - ((F.mbits : ℤ) + 1) = F.emax - F.mbits + (-1) by ring,
      zpow_add₀ two_ne_zero, zpow_neg_one]
    ring
  have hMtop : (2 : 𝕜) ^ F.emax ≤ F.maxFinite := by rw [hmax]; linarith
  rw [hhalf] at hx
  unfold FloatFormat.round
  rcases le_or_gt ((2 : 𝕜) ^ F.emax) |x| with htop | hbelow
  · -- the top binade: the spacing is `t`, and `maxFinite` is `2^p - c` of them
    have habs : 0 < |x| := lt_of_lt_of_le (zpow_pos two_pos' _) htop
    have hlog : Int.log 2 |x| = F.emax := by
      have hge : F.emax ≤ Int.log 2 |x| :=
        (Int.zpow_le_iff_le_log (b := 2) (by norm_num) habs).mp (by exact_mod_cast htop)
      have hlt : |x| < (2 : 𝕜) ^ (F.emax + 1) := by
        rw [zpow_add₀ two_ne_zero, zpow_one]
        have : (c : 𝕜) * t ≥ t := by
          have : (1 : 𝕜) ≤ c := by exact_mod_cast hc1
          nlinarith
        linarith
      have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) habs).mp (by exact_mod_cast hlt)
      omega
    have hulp : ulp F.p F.emin x = t := by
      unfold ulp
      rw [hlog, max_eq_left hrange, ht, hp]
      ring_nf
    have hpow : (2 : 𝕜) ^ (F.mbits + 1) * 2 ^ (F.emax - F.mbits) = 2 * 2 ^ F.emax := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero,
        show ((F.mbits + 1 : ℕ) : ℤ) + (F.emax - F.mbits) = F.emax + 1 by push_cast; ring,
        zpow_add_one₀ two_ne_zero, mul_comm]
    have hN : ((2 ^ (F.mbits + 1) - c : ℤ) : 𝕜) * t = F.maxFinite := by
      rw [hmax, ht]
      push_cast
      rw [sub_mul, hpow]
    have hbound := abs_roundTo_le_of_lt F.p F.emin x (2 ^ (F.mbits + 1) - c) (by
      rw [hulp, add_mul, hN]
      linarith)
    rw [hulp, hN] at hbound
    exact hbound
  · -- below the top binade: the result stays within `2^emax`, a multiple of the spacing
    rcases eq_or_ne x 0 with rfl | hzero
    · rw [roundTo_zero, abs_zero]
      linarith [(zpow_pos two_pos' F.emax : (0 : 𝕜) < 2 ^ F.emax)]
    have habs : 0 < |x| := abs_pos.mpr hzero
    have hlog : Int.log 2 |x| < F.emax :=
      (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) habs).mp (by exact_mod_cast hbelow)
    set m := max (Int.log 2 |x|) F.emin with hm
    have hmle : m ≤ F.emax := max_le hlog.le hrange
    have hk : 0 ≤ F.emax - m + F.mbits := by omega
    have hN : (((2 : ℤ) ^ (F.emax - m + F.mbits).toNat : ℤ) : 𝕜) * ulp F.p F.emin x =
        2 ^ F.emax := by
      unfold ulp
      rw [← hm, hp]
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg hk, ← zpow_add₀ two_ne_zero]
      ring_nf
    have hbound := abs_roundTo_le_of_lt F.p F.emin x ((2 : ℤ) ^ (F.emax - m + F.mbits).toNat) (by
      rw [add_mul, hN]
      linarith [ulp_pos F.p F.emin x])
    rw [hN] at hbound
    exact hbound.trans hMtop

/-- The margin check of a node: where the exact value is at most `bound`, the value about to be
rounded is within `rel · |exact| + absErr` of it, and `bound + rel · bound + absErr` is below the
overflow threshold, rounding to nearest stays finite. -/
theorem FloatFormat.abs_round_le_maxFinite_of_near (F : FloatFormat) (hrange : F.emin ≤ F.emax)
    (hfn : F.nonFinite = .fn → 1 ≤ F.mbits) {exact unrounded bound rel absErr : 𝕜}
    (hrel : 0 ≤ rel) (hexact : |exact| ≤ bound)
    (hcarried : |unrounded - exact| ≤ rel * |exact| + absErr)
    (hmargin : bound + rel * bound + absErr < F.maxFinite + 2 ^ (F.emax - F.p)) :
    |F.round unrounded| ≤ F.maxFinite := by
  apply FloatFormat.abs_round_le_maxFinite F hrange hfn
  have hsize := abs_sub_abs_le_abs_sub unrounded exact
  have hrelBound : rel * |exact| ≤ rel * bound := mul_le_mul_of_nonneg_left hexact hrel
  linarith

end ErrorBound
