import Reconstruct.Numerics.TensorCore

/-!
# A GEMM's output element

A tensor core's accumulation of `count` steps from 0 (`abs_fusedDotAddFold_sub_le`), each `FDA(25)`
of `steps` products of `elem` elements, then rounded to the output's format (`abs_roundTo_sub_le`):
within `tol` of the inputs' magnitudes `Σ |a·b|` plus `floor` (`gemmBound`), the form of a `scaled`
tolerance. With `γ = (1 + stepRel)^count − 1` the accumulation's growth and `u`, `η` the output's
rounding,

```
|round(acc) − Σ a·b| ≤ (u + (1 + u) γ) · Σ |a·b| + (1 + u) · count · (1 + stepRel)^count · stepAbs + η
```
-/

namespace ErrorBound

open PtxSem.Semantics Spec.Numerics

/-- A GEMM's accumulation of an output element, as the GEMM bridge reads it off a kernel
(`Check.mmaBridge`): `steps` products of `elem` elements a tensor-core step, `count` steps from 0
(the fold's period times the wgmmas each iteration's chain adds), rounded to `out`. -/
structure GemmShape where
  elem : FTy
  steps : ℕ
  count : ℕ
  out : FloatFormat
  deriving DecidableEq

/-- A GEMM output element's tolerance and floor (`gemm_error`), its inputs' elements at most `A` and
`B`: each step's error `abs_fusedDotAdd_sub_le`'s, grown over the steps (`sumFold_error`), then the
output's rounding to nearest. -/
def gemmBound (s : GemmShape) (A B : ℚ) : ℚ × ℚ :=
  let rel : ℚ := 2 ^ (1 - (FloatFormat.fp32.p : ℤ))
  let cut : ℚ := (s.steps + 1) * 2 ^ (-(25 : ℤ)) * (1 + rel)
  let normal : ℚ := 2 ^ s.elem.fmt.emin
  let pad : ℚ := 2 ^ FloatFormat.fp32.emin + normal * (A + B) + normal * normal
  let stepRel : ℚ := cut + rel
  let stepAbs : ℚ := cut * pad + 2 ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p + 1)
  let grow : ℚ := (1 + stepRel) ^ s.count
  let outRel : ℚ := 2 ^ (-(s.out.p : ℤ))
  let outAbs : ℚ := 2 ^ (s.out.emin - s.out.p)
  (outRel + (1 + outRel) * (grow - 1), (1 + outRel) * (s.count * grow * stepAbs) + outAbs)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

omit [FloorRing 𝕜] in
/-- A double sum is at most its terms' magnitudes summed. -/
theorem abs_sum_sum_le (n : ℕ) (products : ℕ → List (𝕜 × 𝕜)) :
    |∑ k ∈ Finset.range n, ((products k).map fun p => p.1 * p.2).sum| ≤
      ∑ k ∈ Finset.range n, ((products k).map fun p => |p.1 * p.2|).sum :=
  le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => abs_sum_map_le _ _)

/-- A GEMM output element, `count` tensor-core steps from 0 added to `old` (0 where the store does not
add, the element before the launch where it does) and rounded to `out`, within `gemmBound`'s
tolerance of `|old|` and its inputs' magnitudes plus its floor. -/
theorem gemm_error (s : GemmShape) (A B : ℚ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (old : 𝕜) (acc : ℕ → 𝕜)
    (products : ℕ → List (𝕜 × 𝕜)) (hlength : ∀ k < s.count, (products k).length = s.steps)
    (hA : ∀ k < s.count, ∀ p ∈ products k, |p.1| ≤ A) (hB : ∀ k < s.count, ∀ p ∈ products k, |p.2| ≤ B)
    (hzero : acc 0 = 0) (hacc : ∀ k < s.count, acc (k + 1) = fusedDotAdd 25 s.elem (acc k) (products k)) :
    |roundTo s.out.p s.out.emin (old + acc s.count) -
        (old + ∑ k ∈ Finset.range s.count, ((products k).map fun p => p.1 * p.2).sum)| ≤
      ((gemmBound s A B).1 : 𝕜) *
          (|old| + ∑ k ∈ Finset.range s.count, ((products k).map fun p => |p.1 * p.2|).sum)
        + ((gemmBound s A B).2 : 𝕜) := by
  set exact := ∑ k ∈ Finset.range s.count, ((products k).map fun p => p.1 * p.2).sum with hexact
  set size := ∑ k ∈ Finset.range s.count, ((products k).map fun p => |p.1 * p.2|).sum with hsize
  -- the pieces of `gemmBound`, in `𝕜`
  set rel : 𝕜 := 2 ^ (1 - (FloatFormat.fp32.p : ℤ)) with hrel
  set cut : 𝕜 := (s.steps + 1) * 2 ^ (-(25 : ℤ)) * (1 + rel) with hcut
  set normal : 𝕜 := 2 ^ s.elem.fmt.emin with hnormal
  set pad : 𝕜 := 2 ^ FloatFormat.fp32.emin + normal * ((A : 𝕜) + B) + normal * normal with hpad
  set stepRel : 𝕜 := cut + rel with hstepRel
  set stepAbs : 𝕜 := cut * pad + 2 ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p + 1) with hstepAbs
  set grow : 𝕜 := (1 + stepRel) ^ s.count with hgrow
  set outRel : 𝕜 := 2 ^ (-(s.out.p : ℤ)) with houtRel
  set outAbs : 𝕜 := 2 ^ (s.out.emin - s.out.p) with houtAbs
  have hbound : ((gemmBound s A B).1 : 𝕜) = outRel + (1 + outRel) * (grow - 1) ∧
      ((gemmBound s A B).2 : 𝕜) = (1 + outRel) * (s.count * grow * stepAbs) + outAbs := by
    simp only [gemmBound]
    push_cast
    constructor <;> rfl
  rw [hbound.1, hbound.2]
  have hnormal0 : 0 ≤ normal := (zpow_pos (by norm_num) _).le
  have hA0' : (0 : 𝕜) ≤ A := by exact_mod_cast hA0
  have hB0' : (0 : 𝕜) ≤ B := by exact_mod_cast hB0
  -- the accumulation's error (`abs_fusedDotAddFold_sub_le` from 0)
  have hfold := abs_fusedDotAddFold_sub_le 25 s.elem s.count s.steps acc products (A : 𝕜) (B : 𝕜) pad
    hlength (fun k hk p hp => by exact_mod_cast hA k hk p hp) (fun k hk p hp => by exact_mod_cast hB k hk p hp)
    (by rw [hpad]; nlinarith [mul_nonneg hnormal0 (add_nonneg hA0' hB0')])
    (by rw [hpad]; nlinarith [(zpow_pos (by norm_num : (0 : 𝕜) < 2) FloatFormat.fp32.emin)]) hacc
  simp only [hzero, zero_add, abs_zero] at hfold
  rw [← hexact, ← hsize] at hfold
  change |acc s.count - exact| ≤ (grow - 1) * size + s.count * grow * stepAbs at hfold
  -- the output's rounding, of the accumulation added to `old`
  have hround := abs_roundTo_sub_le s.out.p s.out.emin (old + acc s.count)
  rw [← houtRel, ← houtAbs] at hround
  have hexactLe : |exact| ≤ size := abs_sum_sum_le s.count products
  have hgrow1 : 0 ≤ grow - 1 := by
    have : 0 ≤ stepRel := by positivity
    rw [hgrow, sub_nonneg]; exact one_le_pow₀ (by linarith)
  have hold0 := abs_nonneg old
  have hacc' : |acc s.count| ≤ size + ((grow - 1) * size + s.count * grow * stepAbs) := by
    have := abs_add_le (acc s.count - exact) exact
    rw [sub_add_cancel] at this
    linarith
  have hsum : |old + acc s.count| ≤ |old| + (size + ((grow - 1) * size + s.count * grow * stepAbs)) :=
    le_trans (abs_add_le _ _) (by linarith)
  have houtRel0 : 0 ≤ outRel := (zpow_pos (by norm_num) _).le
  have htri := abs_add_le (roundTo s.out.p s.out.emin (old + acc s.count) - (old + acc s.count))
    (acc s.count - exact)
  rw [show roundTo s.out.p s.out.emin (old + acc s.count) - (old + acc s.count) + (acc s.count - exact) =
    roundTo s.out.p s.out.emin (old + acc s.count) - (old + exact) by ring] at htri
  have hrelSum := mul_le_mul_of_nonneg_left hsum houtRel0
  have hgrowOld : (grow - 1) * size ≤ (grow - 1) * (|old| + size) :=
    mul_le_mul_of_nonneg_left (by linarith) hgrow1
  -- `outRel (|old| + size + E) + outAbs + E`, `E` the accumulation's bound
  set err := (grow - 1) * size + s.count * grow * stepAbs with herr
  have hstep : |roundTo s.out.p s.out.emin (old + acc s.count) - (old + exact)| ≤
      outRel * (|old| + size) + (1 + outRel) * err + outAbs := by
    have : outRel * (|old| + (size + err)) = outRel * (|old| + size) + outRel * err := by ring
    linarith
  have herrOld : (1 + outRel) * err ≤
      (1 + outRel) * ((grow - 1) * (|old| + size) + s.count * grow * stepAbs) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc |roundTo s.out.p s.out.emin (old + acc s.count) - (old + exact)|
      ≤ outRel * (|old| + size) + (1 + outRel) * err + outAbs := hstep
    _ ≤ outRel * (|old| + size) + (1 + outRel) * ((grow - 1) * (|old| + size) + s.count * grow * stepAbs)
          + outAbs := by linarith
    _ = (outRel + (1 + outRel) * (grow - 1)) * (|old| + size)
          + ((1 + outRel) * (s.count * grow * stepAbs) + outAbs) := by ring

end ErrorBound
