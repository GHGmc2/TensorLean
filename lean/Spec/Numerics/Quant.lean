import Spec.Numerics.FloatFormat

/-!
# Block-scaled quantization

A block of values shares one scale `s`; each value becomes `q = round_F(x / s)` and is read back
as `q * s`. The block maximum is `amax` of the magnitudes (see `Spec.TensorOps.Reduction`). Kernels differ in the scale
rule; the common power-of-two rules are below.
-/

namespace Spec.Numerics

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- Exponent of the smallest power-of-two scale `s` with `amax / s ≤ qmax`:
`⌈log₂ (amax / qmax)⌉` (MX `ROUND_UP`). -/
def pow2ScaleUp (qmax amax : 𝕜) : ℤ := Int.clog 2 (amax / qmax)

/-- `⌊log₂ (amax / qmaxPow2)⌋`, with `qmaxPow2` the largest power of two in the format (MX
`ROUND_DOWN`). -/
def pow2ScaleDown (qmaxPow2 amax : 𝕜) : ℤ := Int.log 2 (amax / qmaxPow2)

/-- `x` quantized to `F` with scale `scale`: `round_sat_F(x / scale)`. -/
def quantize (F : FloatFormat) (scale x : 𝕜) : 𝕜 := F.roundSat (x / scale)

end Spec.Numerics
