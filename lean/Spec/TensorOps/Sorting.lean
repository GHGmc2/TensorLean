import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Fin
import Spec.TensorOps.Tensor

/-!
# Sorting, selection, prefix sums and affine recurrences

Of a vector: `argmax`, `sort`, `argsort`, `cumsum`, `affineScan`, `nonzero` and `masked_select`. All
are functions: sorted values are unique, `argmax` takes the first index of a maximum, and `argsort`
is stable.
-/

namespace Spec.Tensor

open Finset

universe u

variable {α : Type u} {n : ℕ}

section Order

variable [LinearOrder α]

/-- `torch.argmax(x)`: the first index of a maximum. -/
def argmax [NeZero n] (x : Tensor α [n]) : Fin n :=
  ({i | ∀ j, x[j] ≤ x[i]} : Finset (Fin n)).min' (by
    obtain ⟨i, -, hi⟩ := univ.exists_max_image x univ_nonempty
    refine ⟨i, ?_⟩
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact fun j => hi j (mem_univ j))

/-- `torch.sort(x, descending=True).values`. -/
def sort (x : Tensor α [n]) : Tensor α [n] :=
  fun i => ((List.ofFn x).mergeSort fun a b => decide (b ≤ a))[i]'(by simp)

/-- `torch.argsort(x, descending=True, stable=True)`: position `i` holds the index of the `i`-th
largest entry, the smaller index first among equal entries. -/
def argsort (x : Tensor α [n]) : Tensor (Fin n) [n] :=
  fun i => ((List.finRange n).mergeSort fun a b => decide (x[b] ≤ x[a]))[i]'(by simp)

end Order

/-- `torch.cumsum(x, 0)`. -/
def cumsum [AddCommMonoid α] (x : Tensor α [n]) : Tensor α [n] := fun i => ∑ j ∈ Iic i, x[j]

/-- The value of the affine recurrence `v ↦ a[i] · v + b[i]` over `i < n` in order, from `0`:
`v₀ = 0`, `v_{i+1} = a[i] · v_i + b[i]` (a moving average: `a[i] = β`, `b[i] = (1 - β) · x[i]`; a
decayed sum; Horner's evaluation). -/
def affineScan [Add α] [Mul α] [Zero α] (a b : Tensor α [n]) : α := Fin.foldl n (fun v i => a[i] * v + b[i]) 0

/-- `torch.nonzero(mask)`: the indices where `mask` holds, in increasing order. -/
def nonzero (mask : Tensor Bool [n]) : List (Fin n) := (List.finRange n).filter mask

/-- `torch.masked_select(x, mask)`, padded with `fill` to length `n`: the entries of `x` where
`mask` holds, in order, then `fill`. -/
def masked_select (x : Tensor α [n]) (mask : Tensor Bool [n]) (fill : α) : Tensor α [n] :=
  fun j => ((nonzero mask).map x).getD j fill

end Spec.Tensor
