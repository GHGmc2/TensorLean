import Mathlib.Data.Fin.VecNotation
import Spec.TensorOps.Indexing
import Spec.TensorOps.Reduction

/-!
# Normalization and rotary embedding (`torch.nn.functional`)

Along the last dimension, of length `d`. Rotary position embedding
(RoPE) rotates pair `i < n` of a row by `cos[i]`, `sin[i]`: entries `i`, `i + n` (half split) or
`2i`, `2i + 1` (interleaved); entries past `2n` are unchanged.
-/

namespace Spec.Tensor

universe u

variable {𝕜 : Type u} [Field 𝕜] [Transcendental 𝕜] {d : ℕ}

section
variable {s batch : List ℕ} [Rows s batch d]

/-- `x.var(-1, unbiased=False)`. -/
@[inline] def var (x : Tensor 𝕜 s) : Tensor 𝕜 batch :=
  memo (Rows.reduceRows (fun row : Tensor 𝕜 [d] => (mean ((row - (mean row : 𝕜)) ^ 2) : 𝕜)) x)

/-- `F.rms_norm(x, (d,), w, eps)`: `x * rsqrt(mean(x²) + eps) * w`. -/
@[inline] def rms_norm (x : Tensor 𝕜 s) (w : Tensor 𝕜 [d]) (eps : 𝕜) : Tensor 𝕜 s :=
  let rstd : Tensor 𝕜 batch :=
    memo (Rows.reduceRows (fun row : Tensor 𝕜 [d] => rsqrt ((mean (row ^ 2) : 𝕜) + eps)) x)
  memo (Rows.mapRowsWith (fun row (r : 𝕜) => row * r * w) x rstd)

/-- `F.layer_norm(x, (d,), w, b, eps)`: `(x - mean(x)) * rsqrt(var(x) + eps) * w + b`. -/
@[inline] def layer_norm (x : Tensor 𝕜 s) (w b : Tensor 𝕜 [d]) (eps : 𝕜) : Tensor 𝕜 s :=
  let stats : Tensor (𝕜 × 𝕜) batch := memo (Rows.reduceRows (fun row : Tensor 𝕜 [d] =>
    ((mean row : 𝕜), rsqrt ((var row : 𝕜) + eps))) x)
  memo (Rows.mapRowsWith (fun row (st : 𝕜 × 𝕜) => (row - st.1) * st.2 * w + b) x stats)

end

/-! ## Rotary embedding -/

/-- Rotation of the pair `x` by an angle with cosine `cos` and sine `sin` (one RoPE pair). -/
def rotate (cos sin : 𝕜) (x : Tensor 𝕜 [2]) : Tensor 𝕜 [2] :=
  ![x[0] * cos - x[1] * sin, x[0] * sin + x[1] * cos]

/-- `v` rotated on its first `2n` entries, pair `i` by `cos[i]`, `sin[i]`. -/
def rotary {n : ℕ} (interleaved : Bool) (cos sin : Tensor 𝕜 [n]) (v : Tensor 𝕜 [d]) :
    Tensor 𝕜 [d] := fun j =>
  let c (i : ℕ) := getOr cos i 0
  let s (i : ℕ) := getOr sin i 0
  let jn : ℕ := j
  if 2 * n ≤ jn then v[j]
  else if interleaved then
    if jn % 2 = 0 then v[j] * c (jn / 2) - getOr v (jn + 1) 0 * s (jn / 2)
    else getOr v (jn - 1) 0 * s (jn / 2) + v[j] * c (jn / 2)
  else if jn < n then v[j] * c jn - getOr v (jn + n) 0 * s jn
  else getOr v (jn - n) 0 * s (jn - n) + v[j] * c (jn - n)

/-- `rotary_cos`, `rotary_sin`: the rotation of pair `i` at position `p`. -/
structure RotaryTable (𝕜 : Type*) (P n : ℕ) where
  cos : Tensor 𝕜 [P, n]
  sin : Tensor 𝕜 [P, n]
  interleaved : Bool

/-- `v` rotated at position `p`. -/
def RotaryTable.rotate {P n : ℕ} (t : RotaryTable 𝕜 P n) (p : ℕ) (v : Tensor 𝕜 [d]) :
    Tensor 𝕜 [d] :=
  rotary t.interleaved (fun i : Fin n => getAtOr t.cos [p, i] 0)
    (fun i : Fin n => getAtOr t.sin [p, i] 0) v

end Spec.Tensor
