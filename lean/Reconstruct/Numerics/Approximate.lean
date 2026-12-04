import Reconstruct.Numerics.FloatSemantics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# What the PTX ISA states of its approximate instructions

The accuracy PTX ISA 9.4 states of each approximate instruction (§9.7.3, §9.7.4; those `FUn.fixed`
and `FBin.fixed` leave open), as a property of the hardware's value `y` on an operand `x` whose
exact result is `exact`. Where the ISA states nothing (`rcp.approx.ftz.f64`, `div.approx` by a
subnormal), nothing is assumed.

| instruction | the ISA |
|---|---|
| `ex2.approx.f32` | "The maximum ulp error is 2 ulp from correctly rounded result across the full range of inputs." At `+Inf`, `+Inf`. |
| `rcp.approx.f32` | "The maximum ulp error is 1 across the full range of inputs." At `+Inf`, `+0.0`. |
| `div.full.f32` | "The maximum ulp error is 2 across the full range of inputs." |
| `div.approx.f32` | "div.approx.f32 implements a fast approximation to divide, computed as d = a * (1/b). For \|b\| in [2^-126, 2^126], the maximum ulp error is 2. For 2^126 < \|b\| < 2^128, if a is infinity, div.approx.f32 returns NaN, otherwise it returns a sign-preserving zero." |
| `sqrt.approx.f32` | "The maximum relative error over the entire positive finite floating-point range is 2^-23." At `+Inf`, `+Inf`. |
| `rsqrt.approx.f32` | "The maximum relative error for rsqrt.f32 over the entire positive finite floating-point range is 2^-22.9." At `+Inf`, `+0.0`. |
| `lg2.approx.f32` | "The maximum absolute error is 2^-22 when the input operand is in the range (0.5, 2). For positive finite inputs outside of this interval, maximum relative error is 2^-22." At `+Inf`, `+Inf`. |
| `tanh.approx.f32` | "The maximum relative error over the entire floating point range is 2^-11." At `+Inf`, `1.0`. |
| `tanh.approx.f16`, `.bf16` | "The maximum absolute error for .f16 type is 2^-10.987. The maximum absolute error for .bf16 type is 2^-8." |
| `ex2.approx.f16`, `.bf16` | "The maximum relative error for .f16 type is 2^-9.9. The maximum relative error for .bf16 type is 2^-7." |

An ulp error is NVIDIA's (CUDA C++ Programming Guide §5.5.7): "the difference in ULPs between the
value returned by the function and a correctly rounded result of the corresponding precision
obtained according to the round-to-nearest ties-to-even rounding mode". `k` values of the grid apart
are at most `k` spacings at the larger of the two apart (`withinUlps`). The irrational bounds are
taken above by rationals (`rpow_le_rsqrt`, `rpow_le_tanh16`, `rpow_le_ex2_16`). A finite value by
`+inf` (`approxDivInfStated`): `div.full.f32` within 2 ULPs of `a / ∞ = 0`; `div.approx.f32`,
`a · (1/b)` with `rcp.approx` at `+Inf` `+0.0`, 0.
-/

namespace ErrorBound

open PtxSem.Semantics Spec.Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- `y` at most `k` ULPs of format `F` from `exact` rounded to nearest: `k` values of the grid apart,
so at most `k` spacings at the larger of the two. -/
def withinUlps (F : FloatFormat) (k : 𝕜) (exact y : 𝕜) : Prop :=
  |y - roundTo F.p F.emin exact| ≤ k * ulp F.p F.emin (max |y| |roundTo F.p F.emin exact|)

/-- What the PTX ISA states of `op`'s hardware value `y` of type `t` on the operand `x` (flushed
under `.ftz`), whose exact result is `exact`; `True` where it states nothing. -/
def approxStated : FUn → FTy → (x exact y : 𝕜) → Prop
  | .ex2, .f32, _, exact, y => withinUlps .fp32 2 exact y
  | .rcp, .f32, _, exact, y => withinUlps .fp32 1 exact y
  | .sqrt, .f32, x, exact, y => 0 < x → |y - exact| ≤ 2 ^ (-23 : ℤ) * |exact|
  | .rsqrt, .f32, x, exact, y => 0 < x → |y - exact| ≤ 1072 / 1000 * 2 ^ (-23 : ℤ) * |exact|
  | .lg2, .f32, x, exact, y =>
    (1 / 2 < x ∧ x < 2 → |y - exact| ≤ 2 ^ (-22 : ℤ)) ∧
      (0 < x → ¬(1 / 2 < x ∧ x < 2) → |y - exact| ≤ 2 ^ (-22 : ℤ) * |exact|)
  | .tanh, .f32, _, exact, y => |y - exact| ≤ 2 ^ (-11 : ℤ) * |exact|
  | .tanh, .f16, _, exact, y | .tanh, .f16x2, _, exact, y => |y - exact| ≤ 1014 / 1000 * 2 ^ (-11 : ℤ)
  | .tanh, .bf16, _, exact, y | .tanh, .bf16x2, _, exact, y => |y - exact| ≤ 2 ^ (-8 : ℤ)
  | .ex2, .f16, _, exact, y | .ex2, .f16x2, _, exact, y => |y - exact| ≤ 1072 / 1000 * 2 ^ (-10 : ℤ) * |exact|
  | .ex2, .bf16, _, exact, y | .ex2, .bf16x2, _, exact, y => |y - exact| ≤ 2 ^ (-7 : ℤ) * |exact|
  | _, _, _, _, _ => True

/-- What the PTX ISA states of an approximate division's hardware value `y` of `a / b` (`.full`, or
`.approx`); `True` where it states nothing. -/
def approxDivStated (m : FMods) : FTy → (a b y : 𝕜) → Prop
  | .f32, a, b, y =>
    if m.full then withinUlps .fp32 2 (a / b) y
    else (2 ^ (-126 : ℤ) ≤ |b| ∧ |b| ≤ 2 ^ (126 : ℤ) → withinUlps .fp32 2 (a / b) y) ∧ (2 ^ (126 : ℤ) < |b| → y = 0)
  | _, _, _, _ => True

/-- What the PTX ISA states of an approximate division's hardware value `y` of a finite `a` by `+inf`:
`div.full.f32` within 2 ULPs of `a / ∞ = 0`; `div.approx.f32`, computed as `a · (1/b)` with
`rcp.approx` at `+Inf` `+0.0`, 0; `True` for another type. -/
def approxDivInfStated (m : FMods) : FTy → (a y : 𝕜) → Prop
  | .f32, _, y => if m.full then withinUlps .fp32 2 0 y else y = 0
  | _, _, _ => True

/-- The approximate results of `unspecified` are within what the PTX ISA states, on every finite
operand whose exact result is finite, and on a finite value by `+inf`. -/
def Unspecified.WithinIsa [Spec.Transcendental 𝕜] (unspecified : Unspecified 𝕜) : Prop :=
  (∀ op m t (x exact : 𝕜), FP.un op (x : ExtReal 𝕜) = some (exact : ExtReal 𝕜) →
    approxStated op t x exact (unspecified.approx1 op m t x)) ∧
  (∀ m t (a b : 𝕜), b ≠ 0 → approxDivStated m t a b (unspecified.approxDiv m t a b)) ∧
  (∀ m t (a : 𝕜), approxDivInfStated m t a (unspecified.approxDivInf m t a))

/-! The ISA's irrational bounds below the rationals `approxStated` takes. -/

/-- `2^(1/n) ≤ bound` from `2 ≤ bound^n`. -/
theorem two_rpow_inv_le {bound : ℝ} (n : ℕ) (hn : n ≠ 0) (hbound : 0 ≤ bound) (hpow : 2 ≤ bound ^ n) :
    (2 : ℝ) ^ ((1 : ℝ) / n) ≤ bound := by
  have hpos : (0 : ℝ) ≤ 2 ^ ((1 : ℝ) / n) := by positivity
  have hroot : ((2 : ℝ) ^ ((1 : ℝ) / n)) ^ n = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by exact_mod_cast hn),
      Real.rpow_one]
  by_contra hle
  have := pow_lt_pow_left₀ (not_le.mp hle) hbound hn
  rw [hroot] at this
  linarith

/-- `rsqrt.approx.f32`: `2^-22.9 ≤ 1.072 · 2^-23` (`1.072^10 ≥ 2`). -/
theorem rpow_le_rsqrt : (2 : ℝ) ^ (-22.9 : ℝ) ≤ 1072 / 1000 * 2 ^ (-23 : ℤ) := by
  have hroot := two_rpow_inv_le 10 (by norm_num) (by norm_num : (0 : ℝ) ≤ 1072 / 1000) (by norm_num)
  have hsplit : (2 : ℝ) ^ (-22.9 : ℝ) = 2 ^ ((-23 : ℤ) : ℝ) * 2 ^ ((1 : ℝ) / (10 : ℕ)) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [hsplit, Real.rpow_intCast, mul_comm]
  exact mul_le_mul_of_nonneg_right hroot (by positivity)

/-- `tanh.approx.f16`: `2^-10.987 ≤ 1.014 · 2^-11` (`2^0.013 ≤ 2^(1/50)`, `1.014^50 ≥ 2`). -/
theorem rpow_le_tanh16 : (2 : ℝ) ^ (-10.987 : ℝ) ≤ 1014 / 1000 * 2 ^ (-11 : ℤ) := by
  have hroot := two_rpow_inv_le 50 (by norm_num) (by norm_num : (0 : ℝ) ≤ 1014 / 1000) (by norm_num)
  have hmono : (2 : ℝ) ^ (-10.987 : ℝ) ≤ 2 ^ ((-11 : ℤ) : ℝ) * 2 ^ ((1 : ℝ) / (50 : ℕ)) := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_intCast] at hmono
  rw [mul_comm]
  exact hmono.trans (mul_le_mul_of_nonneg_left hroot (by positivity))

/-- `ex2.approx.f16`: `2^-9.9 ≤ 1.072 · 2^-10` (`1.072^10 ≥ 2`). -/
theorem rpow_le_ex2_16 : (2 : ℝ) ^ (-9.9 : ℝ) ≤ 1072 / 1000 * 2 ^ (-10 : ℤ) := by
  have hroot := two_rpow_inv_le 10 (by norm_num) (by norm_num : (0 : ℝ) ≤ 1072 / 1000) (by norm_num)
  have hsplit : (2 : ℝ) ^ (-9.9 : ℝ) = 2 ^ ((-10 : ℤ) : ℝ) * 2 ^ ((1 : ℝ) / (10 : ℕ)) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [hsplit, Real.rpow_intCast, mul_comm]
  exact mul_le_mul_of_nonneg_right hroot (by positivity)

/-! ## A result within some ULPs, as a relative and an absolute error -/

/-- The spacing at a nonzero value: at most `2^(1-p)` of it in the normal range, the smallest
subnormal below. -/
theorem ulp_le (p : ℕ) (emin : ℤ) {x : 𝕜} (hx : x ≠ 0) :
    ulp p emin x ≤ 2 ^ (1 - (p : ℤ)) * |x| + 2 ^ (emin - p + 1) := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have hsub : (0 : 𝕜) ≤ 2 ^ (emin - p + 1) := (zpow_pos (by norm_num) _).le
  have hrel : (0 : 𝕜) ≤ 2 ^ (1 - (p : ℤ)) * |x| := mul_nonneg (zpow_pos (by norm_num) _).le habs.le
  unfold ulp
  rcases le_total emin (Int.log 2 |x|) with hlog | hlog
  · rw [max_eq_left hlog]
    have hpow : (2 : 𝕜) ^ Int.log 2 |x| ≤ |x| := by
      exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) habs
    have : (2 : 𝕜) ^ (Int.log 2 |x| - ((p : ℤ) - 1)) = 2 ^ Int.log 2 |x| * 2 ^ (1 - (p : ℤ)) := by
      rw [← zpow_add₀ two_ne_zero]; ring_nf
    rw [this]
    nlinarith [zpow_pos (two_pos (α := 𝕜)) (1 - (p : ℤ))]
  · rw [max_eq_right hlog, show emin - ((p : ℤ) - 1) = emin - p + 1 by ring]
    linarith

/-- The relative error of a result within `k` ULPs of format `F` of the correctly rounded `exact`. -/
def ulpRel (F : FloatFormat) (k : ℚ) : ℚ :=
  k * 2 ^ (1 - (F.p : ℤ)) * (1 + 2 ^ (-(F.p : ℤ))) / (1 - k * 2 ^ (1 - (F.p : ℤ))) + 2 ^ (-(F.p : ℤ))

/-- Its absolute error. -/
def ulpAbs (F : FloatFormat) (k : ℚ) : ℚ :=
  (k * 2 ^ (1 - (F.p : ℤ)) * 2 ^ (F.emin - F.p) + k * 2 ^ (F.emin - F.p + 1)) / (1 - k * 2 ^ (1 - (F.p : ℤ))) +
    2 ^ (F.emin - F.p)

/-- A result within `k` ULPs of `exact` rounded to nearest is within `ulpRel · |exact| + ulpAbs` of
`exact`: off the correctly rounded value by `k` spacings at the larger of the two, which is off
`exact` by half a spacing. -/
theorem abs_sub_le_of_withinUlps (F : FloatFormat) {k : ℚ} (hk : 0 ≤ k) (hsmall : k * 2 ^ (1 - (F.p : ℤ)) < 1)
    {exact y : 𝕜} (h : withinUlps F (k : 𝕜) exact y) :
    |y - exact| ≤ (ulpRel F k : 𝕜) * |exact| + (ulpAbs F k : 𝕜) := by
  unfold withinUlps at h
  set cr := roundTo F.p F.emin exact
  set q : 𝕜 := 2 ^ (1 - (F.p : ℤ))
  set u : 𝕜 := 2 ^ (-(F.p : ℤ))
  set eta : 𝕜 := 2 ^ (F.emin - F.p)
  set s : 𝕜 := 2 ^ (F.emin - F.p + 1)
  have hq : 0 < q := zpow_pos (by norm_num) _
  have hu : 0 < u := zpow_pos (by norm_num) _
  have heta : 0 < eta := zpow_pos (by norm_num) _
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hkK : (0 : 𝕜) ≤ k := by exact_mod_cast hk
  have hkq : (k : 𝕜) * q < 1 := by
    have : ((k * 2 ^ (1 - (F.p : ℤ)) : ℚ) : 𝕜) < 1 := by exact_mod_cast hsmall
    push_cast at this; exact this
  have hden : 0 < 1 - (k : 𝕜) * q := by linarith
  have hround : |cr - exact| ≤ u * |exact| + eta := abs_roundTo_sub_le F.p F.emin exact
  have hcr : |cr| ≤ (1 + u) * |exact| + eta := by
    have := abs_sub_abs_le_abs_sub cr exact; linarith
  -- the constants, cast
  have hrelK : ((ulpRel F k : ℚ) : 𝕜) = k * q * (1 + u) / (1 - k * q) + u := by
    simp only [ulpRel, q, u]; push_cast; ring
  have habsK : ((ulpAbs F k : ℚ) : 𝕜) = (k * q * eta + k * s) / (1 - k * q) + eta := by
    simp only [ulpAbs, q, eta, s]; push_cast; ring
  rw [hrelK, habsK]
  -- the distance to the correctly rounded value
  have hw : |y - cr| ≤ (k * q * |cr| + k * s) / (1 - k * q) := by
    rcases eq_or_ne (max |y| |cr|) 0 with hzero | hzero
    · have hy : |y| = 0 := le_antisymm (hzero ▸ le_max_left _ _) (abs_nonneg _)
      have hc : |cr| = 0 := le_antisymm (hzero ▸ le_max_right _ _) (abs_nonneg _)
      rw [abs_eq_zero] at hy hc
      rw [hy, hc, sub_zero, abs_zero]
      positivity
    · have hulp := ulp_le F.p F.emin hzero
      rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at hulp
      have hmax : max |y| |cr| ≤ |cr| + |y - cr| := by
        apply max_le
        · have := abs_sub_abs_le_abs_sub y cr; linarith
        · linarith [abs_nonneg (y - cr)]
      rw [le_div_iff₀ hden]
      have h1 : |y - cr| ≤ k * (q * (|cr| + |y - cr|) + s) := by
        calc |y - cr| ≤ k * ulp F.p F.emin (max |y| |cr|) := h
          _ ≤ k * (q * max |y| |cr| + s) := mul_le_mul_of_nonneg_left hulp hkK
          _ ≤ k * (q * (|cr| + |y - cr|) + s) := by gcongr
      nlinarith
  have htri : |y - exact| ≤ |y - cr| + |cr - exact| := abs_sub_le _ _ _
  have hfrac : (k * q * |cr| + k * s) / (1 - k * q) ≤ (k * q * ((1 + u) * |exact| + eta) + k * s) / (1 - k * q) := by
    apply div_le_div_of_nonneg_right _ hden.le
    have := mul_le_mul_of_nonneg_left hcr (mul_nonneg hkK hq.le)
    linarith
  have hsplit : (k * q * ((1 + u) * |exact| + eta) + k * s) / (1 - k * q) =
      k * q * (1 + u) / (1 - k * q) * |exact| + (k * q * eta + k * s) / (1 - k * q) := by
    field_simp
    ring
  linarith

end ErrorBound
