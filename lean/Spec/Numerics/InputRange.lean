import Mathlib.Algebra.Field.Defs

/-!
# Input ranges

A spec's `Pre` bounds each float input, as `∀ i j, |input.X[i, j]| ≤ c` or
`∀ i j, lo ≤ input.X[i, j] ∧ input.X[i, j] ≤ hi`: from the input's definition (a probability in
`[0, 1]`, a format's largest value), else its documentation, else its test's distribution. The
numerical analysis reads these ranges (`ranges_of%`).
-/

namespace Spec.Numerics

/-- How many standard deviations a test's `torch.randn` input is taken to stay within: a
convention, for an input with no bound of its own. -/
def sigmaRange {𝕜 : Type} [Field 𝕜] : 𝕜 := 6

end Spec.Numerics
