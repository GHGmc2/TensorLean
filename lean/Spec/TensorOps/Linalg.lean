import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Spec.TensorOps.Tensor

/-!
# `@`, `ᵀ` and `inverse`

`x @ y` is `torch.matmul`: a dot product of two vectors, a matrix-vector, vector-matrix or
matrix-matrix product, with shared leading dimensions as batch dimensions. `xᵀ` is `x.mT`, the
transpose of the last two dimensions. Both dispatch on the shapes of their operands, as torch does
on their sizes: `x @ y` for shapes `[m, k]` and `[k', n]` with `k ≠ k'` is a type error.

`inverse x` is `torch.inverse`, the inverse of a square matrix (Mathlib's `Matrix.inv`, which is
the zero matrix for a singular one).

The left operand of `@` is a name or parenthesized, `(softmax S) @ v`: in Lean `f x @ y` reads
`@ y` as an argument of `f`.
-/

namespace Spec.Tensor

universe u

variable {α : Type u}

/-- `torch.matmul` of operands of shapes `s` and `t`, of shape `u`. -/
class MatMul (s t : List ℕ) (u : outParam (List ℕ)) where
  matmul {α : Type u} [Mul α] [AddCommMonoid α] : Tensor α s → Tensor α t → Tensor α u

instance {k : ℕ} : MatMul [k] [k] [] := ⟨fun x y => ∑ l, x l * y l⟩
instance {m k : ℕ} : MatMul [m, k] [k] [m] := ⟨fun A x i => ∑ l, A i l * x l⟩
instance {k n : ℕ} : MatMul [k] [k, n] [n] := ⟨fun x B j => ∑ l, x l * B l j⟩
instance {m k n : ℕ} : MatMul [m, k] [k, n] [m, n] := ⟨fun A B i j => ∑ l, A i l * B l j⟩

/-- A shared leading dimension is a batch dimension. -/
instance (priority := low) {b : ℕ} {s t u : List ℕ} [MatMul s t u] :
    MatMul (b :: s) (b :: t) (b :: u) :=
  ⟨fun A B i => MatMul.matmul (A i) (B i)⟩

/-- `torch.matmul(x, y)`. -/
@[inline] def matmul {s t u : List ℕ} [MatMul s t u] [Mul α] [AddCommMonoid α] (x : Tensor α s)
    (y : Tensor α t) : Tensor α u :=
  memo (MatMul.matmul x y)

@[inherit_doc] infixl:70 (priority := high) " @ " => matmul

/-- The transpose of the last two dimensions of a tensor of shape `s`, of shape `t`. -/
class MT (s : List ℕ) (t : outParam (List ℕ)) where
  mT {α : Type u} : Tensor α s → Tensor α t

instance {m n : ℕ} : MT [m, n] [n, m] := ⟨fun x j i => x i j⟩

instance (priority := low) {b : ℕ} {s t : List ℕ} [MT s t] : MT (b :: s) (b :: t) :=
  ⟨fun x i => MT.mT (x i)⟩

/-- `x.mT`. -/
def mT {s t : List ℕ} [MT s t] (x : Tensor α s) : Tensor α t := MT.mT x

@[inherit_doc] postfix:max "ᵀ" => mT

/-- `torch.inverse(x)` of a square matrix. -/
noncomputable def inverse {n : ℕ} {𝕜 : Type u} [Field 𝕜] (x : Tensor 𝕜 [n, n]) : Tensor 𝕜 [n, n] :=
  fun i j => (Matrix.of fun a b : Fin n => x[a, b])⁻¹ i j

end Spec.Tensor
