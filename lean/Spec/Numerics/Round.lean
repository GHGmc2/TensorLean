module

public import Mathlib.Data.Int.Log

@[expose] public section

/-!
# Rounding

Round to nearest, ties to even, at a binary precision. Specs keep intermediates exact and round
only at explicit casts. Definitions are generic over an ordered field `𝕜` with a floor, so they
compute on `ℚ`.
-/

namespace Spec.Numerics

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- Round half to even (`torch.round`). -/
def roundEven (x : 𝕜) : ℤ :=
  let f := ⌊x⌋
  let r := x - f
  if r < 1 / 2 then f else if 1 / 2 < r then f + 1 else if f % 2 = 0 then f else f + 1

/-- Spacing of representable numbers at `x`, for `p` significand bits (hidden bit included) and
smallest normal exponent `emin`: `2 ^ (max ⌊log₂ |x|⌋ emin - (p - 1))`. -/
def ulp (p : ℕ) (emin : ℤ) (x : 𝕜) : 𝕜 := 2 ^ (max (Int.log 2 |x|) emin - ((p : ℤ) - 1))

/-- Round `x` to nearest even at precision `p`, smallest normal exponent `emin`, with no upper
limit on the exponent. -/
def roundTo (p : ℕ) (emin : ℤ) (x : 𝕜) : 𝕜 := ulp p emin x * roundEven (x / ulp p emin x)

/-- Clamp to `[-bound, bound]`, as a saturating cast does. -/
def saturate (bound x : 𝕜) : 𝕜 := max (-bound) (min bound x)

end Spec.Numerics
