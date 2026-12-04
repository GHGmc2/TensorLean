import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Basic
import Spec.TensorOps.Pointwise

/-!
# Along the last dimension

`sum x`, `mean x`, `softmax x` and `logsumexp x` reduce or normalize along the last dimension
(`dim=-1`) of a tensor of any rank, and `bcast x` is `x[..., None]` broadcast back along it.

Scores that may hold `-inf` have entries in `WithBot 𝕜`. Their `softmax` is `0` at the `-∞`
entries, and a row of only `-∞` gives `0` (torch: NaN); their `logsumexp` is `-∞` for such a row.
-/

namespace Spec.Tensor

open Finset

universe u

/-- A shape `batch ++ [n]`: a tensor of shape `s` is rows of length `n` indexed by `batch`. -/
class Rows (s : List ℕ) (batch : outParam (List ℕ)) (n : outParam ℕ) where
  mapRows {α β : Type u} : (Tensor α [n] → Tensor β [n]) → Tensor α s → Tensor β s
  /-- `mapRows`, the function also given a value of the row's batch index (such as a statistic of
  the row, computed once per row). -/
  mapRowsWith {α β γ : Type u} : (Tensor α [n] → β → Tensor γ [n]) → Tensor α s → Tensor β batch →
    Tensor γ s
  reduceRows {α β : Type u} : (Tensor α [n] → β) → Tensor α s → Tensor β batch
  bcastRows {α : Type u} : Tensor α batch → Tensor α s

instance {n : ℕ} : Rows [n] [] n := ⟨fun f x => f x, fun f x b => f x b, fun f x => f x, fun x _ => x⟩

instance (priority := low) {b n : ℕ} {s batch : List ℕ} [Rows s batch n] :
    Rows (b :: s) (b :: batch) n :=
  ⟨fun f x i => Rows.mapRows f (x i), fun f x y i => Rows.mapRowsWith f (x i) (y i),
    fun f x i => Rows.reduceRows f (x i), fun x i => Rows.bcastRows (x i)⟩

/-- Entries a softmax takes: scores in `𝕜`, or in `WithBot 𝕜` where `-∞` is left out. -/
class Logit (α : Type u) (𝕜 : outParam (Type u)) where
  toBot : α → WithBot 𝕜

instance (priority := low) {𝕜 : Type u} : Logit 𝕜 𝕜 := ⟨fun x => x⟩
instance {𝕜 : Type u} : Logit (WithBot 𝕜) 𝕜 := ⟨id⟩

/-- The log-sum-exp of a row: in `𝕜` for scores in `𝕜`, in `WithBot 𝕜` (`-∞` for a row of only
`-∞`) for scores in `WithBot 𝕜`. -/
class LogSumExp (α : Type u) (β : outParam (Type u)) where
  lse {n : ℕ} : Tensor α [n] → β

section
variable {𝕜 : Type u} [Field 𝕜] [Transcendental 𝕜]

instance (priority := low) : LogSumExp 𝕜 𝕜 := ⟨fun row => log (∑ j, exp row[j])⟩

instance [DecidableEq 𝕜] : LogSumExp (WithBot 𝕜) (WithBot 𝕜) :=
  ⟨fun row =>
    let keep : Finset _ := {j | row[j] ≠ -∞}
    if keep.Nonempty then (log (∑ j ∈ keep, exp (WithBot.unbotD 0 row[j])) : 𝕜) else -∞⟩

end

variable {α : Type u} {s batch : List ℕ} {n : ℕ} [Rows s batch n]

/-- `x.sum(-1)`. -/
@[inline] def sum [AddCommMonoid α] (x : Tensor α s) : Tensor α batch :=
  memo (Rows.reduceRows (fun row => ∑ j, row[j]) x)

/-- `x.mean(-1)`. -/
@[inline] def mean [DivisionSemiring α] (x : Tensor α s) : Tensor α batch :=
  memo (Rows.reduceRows (fun row => (∑ j, (row[j] : α)) / (n : α)) x)

omit [Rows s batch n] in
/-- `torch.count_nonzero(mask, dim=-1)`, as a number of any semiring. -/
@[inline] def count_nonzero [Rows.{0} s batch n] {β : Type} [AddCommMonoid β] [One β]
    (mask : Tensor Bool s) : Tensor β batch :=
  memo (Rows.reduceRows (fun row : Tensor Bool [n] => ∑ j, if (row[j] : Bool) then (1 : β) else 0)
    mask)

/-- The value `amax` of an empty row: `0` for magnitudes, `-∞` for scores in `WithBot 𝕜`. -/
class AmaxEmpty (α : Type u) where
  empty : α

instance (priority := low) [Zero α] : AmaxEmpty α := ⟨0⟩
instance {𝕜 : Type u} : AmaxEmpty (WithBot 𝕜) := ⟨⊥⟩

/-- `x.amax(-1)`: of nonnegative entries (magnitudes), `0` for an empty row; of scores in
`WithBot 𝕜`, the largest, `-∞` for a row of only `-∞`. -/
@[inline] def amax [LinearOrder α] [AmaxEmpty α] (x : Tensor α s) : Tensor α batch :=
  memo (Rows.reduceRows (fun row => Finset.univ.fold max AmaxEmpty.empty fun j => row[j]) x)

/-- `x[..., None]`, broadcast along the last dimension. -/
def bcast (x : Tensor α batch) : Tensor α s := Rows.bcastRows x

section
variable {𝕜 : Type u} [Field 𝕜] [Transcendental 𝕜] [DecidableEq 𝕜]

/-- `torch.softmax(x, dim=-1)`. -/
@[inline] def softmax [Logit α 𝕜] (x : Tensor α s) : Tensor 𝕜 s :=
  -- `exp(x)`, `0` at `-∞`: a row of only `-∞` is `0 / 0 = 0`
  let e : Tensor 𝕜 s := memo (Rows.mapRows (fun row j =>
    if Logit.toBot row[j] = -∞ then 0 else exp (WithBot.unbotD 0 (Logit.toBot row[j]))) x)
  memo (Rows.mapRowsWith (fun row (total : 𝕜) j => row[j] / total) e (sum e))

/-- `torch.logsumexp(x, dim=-1)`. -/
@[inline] def logsumexp {β : Type u} [LogSumExp α β] (x : Tensor α s) : Tensor β batch :=
  memo (Rows.reduceRows LogSumExp.lse x)

end

end Spec.Tensor
