import PtxSem.Semantics.FloatBits
import Mathlib.Data.Int.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! What integer tricks on the f32 code `n` of a value `y` mean on `y`: the exponent field kept
(`n & 0x7F800000`) is the code of `2^⌊log₂|y|⌋`; rounded up first (`n + 0x7FFFFF`), of `2^⌈log₂|y|⌉`;
shifted down (`(n >> 23) & 255`), the integer `⌊log₂|y|⌋ + 127`; a field `e` shifted up (`e << 23`)
the code of `2^(e - 127)`; libdevice `logf`'s reduction (`n - ((n - 0x3F2AAAAB) & 0xFF800000)`) the
code of `y · 2^-K` in `[c, 2c)`, `c` the value of `0x3F2AAAAB`, `K` its exponent. On codes as
natural numbers, as the semantics computes them; values by `decodeF32`, `FloatBits.decode` for f32. -/

namespace PtxSem.Semantics.FloatCodeIdioms
open Spec.Numerics

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The exponent field of a 32-bit code. -/
def expField (n : ℕ) : ℕ := n / 2 ^ 23 % 2 ^ 8
/-- The mantissa field of a 32-bit code. -/
def mantField (n : ℕ) : ℕ := n % 2 ^ 23

/-- The value of an f32 code, by its fields; `none` for infinities and NaN. -/
def decodeF32 (n : ℕ) : Option 𝕜 :=
  let sign : 𝕜 := if n / 2 ^ 31 = 1 then -1 else 1
  if expField n = 255 then none
  else if expField n = 0 then some (sign * mantField n * 2 ^ (-149 : ℤ))
  else some (sign * (2 ^ 23 + mantField n) * 2 ^ ((expField n : ℤ) - 150))

theorem decode_fp32 (c : BitVec (FloatBits.width FloatFormat.fp32)) :
    FloatBits.decode (α := 𝕜) FloatFormat.fp32 c = decodeF32 c.toNat := by
  have hm : FloatFormat.fp32.mbits = 23 := rfl
  have he : FloatFormat.fp32.ebits = 8 := rfl
  have hb : FloatFormat.fp32.bias = 127 := rfl
  have hn : FloatFormat.fp32.nonFinite = .ieee := rfl
  have hmin : FloatFormat.fp32.emin = -126 := rfl
  unfold FloatBits.decode decodeF32 expField mantField
  simp only [hm, he, hb, hn, hmin]
  generalize c.toNat = n
  split_ifs <;> simp_all <;> ring_nf <;> simp

theorem mantField_lt (n : ℕ) : mantField n < 2 ^ 23 := Nat.mod_lt _ (by positivity)

omit [FloorRing 𝕜] in
theorem pow2_pos (k : ℤ) : (0 : 𝕜) < 2 ^ k := zpow_pos (by norm_num) k

omit [FloorRing 𝕜] in
theorem normal_pos (n : ℕ) (k : ℤ) : (0 : 𝕜) < (2 ^ 23 + (mantField n : 𝕜)) * 2 ^ k :=
  mul_pos (by positivity) (pow2_pos k)

/-! Normal values: their binade from the exponent field -/

theorem abs_normal {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) (h1 : 1 ≤ expField n) :
    |y| = (2 ^ 23 + mantField n) * 2 ^ ((expField n : ℤ) - 150) := by
  unfold decodeF32 at h
  split_ifs at h with h255 h0 hs <;> simp only [Option.some.injEq] at h <;> try omega
  all_goals
    subst h
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : 𝕜) < 2 ^ 23 + mantField n),
      abs_of_pos (pow2_pos (𝕜 := 𝕜) ((expField n : ℤ) - 150))]
    simp

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem expField_le {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) : expField n ≤ 254 := by
  unfold decodeF32 at h
  have : expField n < 256 := Nat.mod_lt _ (by positivity)
  split_ifs at h <;> omega

/-- A value at least `2^-126` has a normal code. -/
theorem normal_of_le {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) :
    1 ≤ expField n := by
  by_contra h0
  have h0 : expField n = 0 := by omega
  unfold decodeF32 at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true h0), Option.some.injEq] at h
  subst h
  have hm : (mantField n : 𝕜) < 2 ^ 23 := by exact_mod_cast mantField_lt n
  have : |(if n / 2 ^ 31 = 1 then -1 else 1 : 𝕜) * mantField n * 2 ^ (-149 : ℤ)| < 2 ^ (-126 : ℤ) := by
    rw [abs_mul, abs_mul, abs_of_pos (pow2_pos (𝕜 := 𝕜) (-149))]
    have hs : |(if n / 2 ^ 31 = 1 then -1 else 1 : 𝕜)| = 1 := by split_ifs <;> simp
    rw [hs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      show (2 : 𝕜) ^ (-126 : ℤ) = 2 ^ 23 * 2 ^ (-149 : ℤ) by
        rw [show (2 : 𝕜) ^ 23 = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num]
    gcongr
  linarith

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem two_cast_zpow (k : ℤ) : ((2 : ℕ) : 𝕜) ^ k = 2 ^ k := by norm_num

omit [FloorRing 𝕜] in
theorem zpow_split (e : ℤ) (k : ℕ) : (2 : 𝕜) ^ (e - 150 + (k : ℤ)) = 2 ^ k * 2 ^ (e - 150) := by
  rw [show (2 : 𝕜) ^ k = 2 ^ (k : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; ring_nf

/-- `⌊log₂|y|⌋` of a normal value is its exponent field less the bias. -/
theorem log_normal {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) (h1 : 1 ≤ expField n) :
    Int.log 2 |y| = (expField n : ℤ) - 127 := by
  rw [abs_normal h h1]
  have hpos := normal_pos (𝕜 := 𝕜) n ((expField n : ℤ) - 150)
  have hm : (mantField n : 𝕜) < 2 ^ 23 := by exact_mod_cast mantField_lt n
  apply le_antisymm
  · rw [← Int.lt_add_one_iff, ← Int.lt_zpow_iff_log_lt (by norm_num) hpos]
    rw [two_cast_zpow, show (expField n : ℤ) - 127 + 1 = (expField n : ℤ) - 150 + (24 : ℕ) by push_cast; ring, zpow_split]
    exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)
  · rw [← Int.zpow_le_iff_le_log (by norm_num) hpos]
    rw [two_cast_zpow, show (expField n : ℤ) - 127 = (expField n : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (mantField n) : (0 : 𝕜) ≤ mantField n)]) (pow2_pos _).le

/-- `⌈log₂|y|⌉` of a normal value: its exponent less the bias, one more unless it is a power of two. -/
theorem clog_normal {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) (h1 : 1 ≤ expField n) :
    Int.clog 2 |y| = (expField n : ℤ) - 127 + (if mantField n = 0 then 0 else 1) := by
  rw [abs_normal h h1]
  have hpos := normal_pos (𝕜 := 𝕜) n ((expField n : ℤ) - 150)
  have hm : (mantField n : 𝕜) < 2 ^ 23 := by exact_mod_cast mantField_lt n
  split_ifs with h0
  · rw [h0, Nat.cast_zero, add_zero, ← zpow_split, ← two_cast_zpow, Int.clog_zpow (by norm_num)]
    ring
  · have hm1 : (1 : 𝕜) ≤ mantField n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    apply le_antisymm
    · rw [← Int.le_zpow_iff_clog_le (by norm_num) hpos]
      rw [two_cast_zpow, show (expField n : ℤ) - 127 + 1 = (expField n : ℤ) - 150 + (24 : ℕ) by push_cast; ring, zpow_split]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow2_pos _).le
    · rw [show (expField n : ℤ) - 127 + 1 = ((expField n : ℤ) - 127) + 1 by ring, Int.add_one_le_iff,
        ← Int.zpow_lt_iff_lt_clog (by norm_num) hpos]
      rw [two_cast_zpow, show (expField n : ℤ) - 127 = (expField n : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]
      exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)

omit [FloorRing 𝕜] in
/-- The code of a power of two: its exponent field alone. -/
theorem decode_pow2 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 254) :
    decodeF32 (e * 2 ^ 23) = some ((2 : 𝕜) ^ ((e : ℤ) - 127)) := by
  have he : expField (e * 2 ^ 23) = e := by unfold expField; omega
  have hm : mantField (e * 2 ^ 23) = 0 := by unfold mantField; omega
  unfold decodeF32
  rw [he, hm, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  simp only [one_mul, Nat.cast_zero, add_zero, Option.some.injEq]
  rw [show (e : ℤ) - 127 = (e : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]

/-! The exponent field kept: `n & 0x7F800000` -/

theorem and_expMask (n : ℕ) : n &&& 0x7F800000 = expField n * 2 ^ 23 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (0x7F800000 : ℕ) = (2 ^ 8 - 1) * 2 ^ 23 by norm_num]
  simp only [expField, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 23 ≤ i
  · have : i - 23 + 23 = i := by omega
    simp [h, this, Bool.and_comm]
  · simp [h]

/-- `n & 0x7F800000` is the code of `2^⌊log₂|y|⌋` for a normal `y`. -/
theorem expFloor {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) :
    decodeF32 (n &&& 0x7F800000) = some ((2 : 𝕜) ^ Int.log 2 |y|) := by
  have h1 := normal_of_le h hy
  rw [and_expMask, decode_pow2 h1 (expField_le h), log_normal h h1]

/-- Below the normals, `n & 0x7F800000` is 0. -/
theorem expFloor_subnormal {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) (hy : |y| < (2 : 𝕜) ^ (-126 : ℤ)) :
    n &&& 0x7F800000 = 0 := by
  rw [and_expMask]
  by_contra hne
  have h1 : 1 ≤ expField n := by
    rcases Nat.eq_zero_or_pos (expField n) with h0 | h0
    · rw [h0, zero_mul] at hne; exact absurd rfl hne
    · exact h0
  have := log_normal h h1
  have hpos : (0 : 𝕜) < |y| := by
    rw [abs_normal h h1]; exact normal_pos n _
  have := (Int.zpow_le_iff_le_log (b := 2) (x := -126) (by norm_num) hpos).2 (by rw [log_normal h h1]; omega)
  push_cast at this
  linarith

/-! Rounded up first: `(n + 0x7FFFFF) & 0x7F800000`, the scale of an MXFP block -/

/-- `(n + 0x7FFFFF) & 0x7F800000`, the sum wrapping at 32 bits, is the code of `2^⌈log₂|y|⌉` for a
normal `y` at most `2^127`. -/
theorem expCeil {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y)
    (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) (hy' : |y| ≤ (2 : 𝕜) ^ (127 : ℤ)) :
    decodeF32 ((n + 0x7FFFFF) % 2 ^ 32 &&& 0x7F800000) = some ((2 : 𝕜) ^ Int.clog 2 |y|) := by
  have h1 := normal_of_le h hy
  have h2 := expField_le h
  -- at most 2^127: below the top binade, or 2^127 itself
  have htop : expField n = 254 → mantField n = 0 := by
    intro h254
    by_contra hm0
    have hm1 : (1 : 𝕜) ≤ mantField n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
    rw [abs_normal h h1, h254] at hy'
    have : (2 : 𝕜) ^ (127 : ℤ) < (2 ^ 23 + (mantField n : 𝕜)) * 2 ^ (((254 : ℕ) : ℤ) - 150) := by
      rw [show (127 : ℤ) = ((254 : ℕ) : ℤ) - 150 + (23 : ℕ) by norm_num, zpow_split]
      exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)
    linarith
  set k : ℕ := if mantField n = 0 then 0 else 1 with hk
  have hfield : expField ((n + 0x7FFFFF) % 2 ^ 32) = expField n + k := by
    unfold expField mantField at *
    split_ifs at hk <;> omega
  have hk1 : expField n + k ≤ 254 := by
    unfold mantField at *
    split_ifs at hk <;> omega
  rw [and_expMask, hfield, decode_pow2 (by omega) hk1, clog_normal h h1]
  push_cast
  split_ifs at hk with hm0 <;> simp only [hk, hm0, ite_true, ite_false, Option.some.injEq] <;> push_cast <;> ring_nf

/-! Shifted down: the biased exponent as an integer -/

/-- `(n >> 23) & 255` is the exponent field. -/
theorem shr_and_expField (n : ℕ) : n / 2 ^ 23 &&& 255 = expField n := by
  rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The exponent field of a normal value is `⌊log₂|y|⌋ + 127`. -/
theorem biasedExp {n : ℕ} {y : 𝕜} (h : decodeF32 n = some y) (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) :
    (expField n : ℤ) = Int.log 2 |y| + 127 := by
  rw [log_normal h (normal_of_le h hy)]; ring

/-! libdevice `logf`'s reduction: `k = (n - 0x3F2AAAAB) & 0xFF800000`, `m = n - k` -/

/-- The code of the reduction's lower end, `c ≈ 2/3`. -/
abbrev logRedBase : ℕ := 0x3F2AAAAB

/-- The reduction's exponent of a code: `⌊(n - 0x3F2AAAAB) / 2^23⌋`. -/
def logRedExp (n : ℕ) : ℤ := ((n : ℤ) - logRedBase) / 2 ^ 23

/-- `(n - 0x3F2AAAAB) & 0xFF800000`, the difference wrapping at 32 bits, is `K · 2^23` wrapped. -/
theorem logRed_and (n : ℕ) (hn : n < 2 ^ 31) :
    ((n + 2 ^ 32 - logRedBase) % 2 ^ 32 &&& 0xFF800000 : ℕ) = ((logRedExp n * 2 ^ 23) % 2 ^ 32).toNat := by
  rw [show (0xFF800000 : ℕ) = (2 ^ 9 - 1) * 2 ^ 23 by norm_num]
  have hand : ∀ t : ℕ, t &&& (2 ^ 9 - 1) * 2 ^ 23 = t / 2 ^ 23 % 2 ^ 9 * 2 ^ 23 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h : 23 ≤ i
    · have : i - 23 + 23 = i := by omega
      simp [h, this, Bool.and_comm]
    · simp [h]
  rw [hand]
  unfold logRedExp
  simp only [logRedBase]
  omega

/-- The reduced code `n - K · 2^23` lies in `[0x3F2AAAAB, 0x3F2AAAAB + 2^23)`: values in `[c, 2c)`. -/
theorem logRed_range (n : ℕ) :
    logRedBase ≤ (n : ℤ) - logRedExp n * 2 ^ 23 ∧ (n : ℤ) - logRedExp n * 2 ^ 23 < logRedBase + 2 ^ 23 := by
  unfold logRedExp; simp only [logRedBase]; omega

/-- For a positive normal `y`, the reduced code is that of `y · 2^-K`. -/
theorem logRed_value {n : ℕ} {y : 𝕜} (hn : n < 2 ^ 31) (h : decodeF32 n = some y)
    (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) :
    decodeF32 ((n : ℤ) - logRedExp n * 2 ^ 23).toNat = some (y * 2 ^ (-logRedExp n)) := by
  have h1 := normal_of_le h hy
  have h2 := expField_le h
  obtain ⟨lo, hi⟩ := logRed_range n
  simp only [logRedBase] at lo hi
  set K := logRedExp n
  set m := ((n : ℤ) - K * 2 ^ 23).toNat with hm
  have hmz : (m : ℤ) = (n : ℤ) - K * 2 ^ 23 := by rw [hm]; omega
  -- the reduction moves the exponent only
  have hmant : mantField m = mantField n := by unfold mantField; omega
  have hexp : (expField m : ℤ) = expField n - K := by unfold expField at *; omega
  have hm1 : 1 ≤ expField m := by unfold expField; omega
  have hm2 : expField m ≤ 254 := by unfold expField; omega
  have hsign : m / 2 ^ 31 = 0 := by omega
  have hsn : n / 2 ^ 31 = 0 := by omega
  unfold decodeF32 at h ⊢
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h ⊢
  rw [Option.some.injEq] at h ⊢
  subst h
  rw [hsign, hsn, hmant, hexp]
  simp only [zero_ne_one, ite_false, one_mul]
  rw [mul_assoc, ← zpow_add₀ (by norm_num)]
  ring_nf

end PtxSem.Semantics.FloatCodeIdioms
