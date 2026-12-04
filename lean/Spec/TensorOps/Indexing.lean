module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Fin.Basic
public import Spec.TensorOps.Tensor

@[expose] public section

/-!
# Masks, shapes and indices

`masked_fill`, `repeat_interleave`, `expand`, `cat`, `split`, `view` (`unflatten`, `flatten`),
`index_select`, `index_add`, `index_put`, along the first dimension unless stated otherwise; the
entry type `α` may itself be a tensor type, so they act on the leading dimensions of any tensor.

A computed position is a natural number or an integer; `getOr x i fill` reads `x[i]`, with `fill`
past the end (as `tl.load(…, mask, other=fill)`), and `asIndex? n i` turns position `i` into an
index of a dimension of size `n`, `none` when it is out of range. Specs pair both with a
precondition that keeps the position in range where the kernel would read or write out of range.

`Varlen B T` is a packed batch of `B` variable-length segments of `T` positions (`cu_seqlens`).
-/

namespace Spec.Tensor

universe u

variable {α β : Type u}

/-! ## Flat indices -/

/-- `k // b`: the row of the flat index `k` of a row-major `[a, b]`. -/
def divIdx {a b : ℕ} (k : Fin (a * b)) : Fin a :=
  ⟨k / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm a b))⟩

/-- `i * b + j`: the flat index of `(i, j)` in a row-major `[a, b]`. -/
def flatIdx {a b : ℕ} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i * b + j, by
    have h : (i : ℕ) * b + j < (i + 1) * b := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ i.isLt)⟩

/-- `triton.cdiv(a, b)`: the number of tiles of size `b` covering `a`. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-! ## Masks -/

/-- The values a `masked_fill` may write: of the tensor's type, `-∞` into a tensor of scalars, or
`none` (not written) into a tensor of optional entries. -/
class Fill (α β : Type u) where
  fill : α → β

instance : Fill α α := ⟨id⟩
instance : Fill α (WithBot α) := ⟨fun x => x⟩
instance : Fill α (Option α) := ⟨some⟩

/-- `torch.masked_fill(x, mask, v)`: `v` where `mask` holds, `x` elsewhere. -/
def masked_fill [Fill α β] : {s : List ℕ} → Tensor α s → Tensor Bool s → β → Tensor β s
  | [], x, mask, v => if mask then v else Fill.fill x
  | _ :: _, x, mask, v => fun i => masked_fill (x i) (mask i) v

/-! ## Shapes -/

section
variable {s : List ℕ}

/-- `torch.repeat_interleave(x, G, dim=0)`: row `h` of the result is row `h // G` of `x`. -/
def repeat_interleave {Hk : ℕ} (x : Tensor α (Hk :: s)) (G : ℕ) : Tensor α ((Hk * G) :: s) :=
  fun h => x (divIdx h)

/-- `x.expand(b, ...)`: `x` repeated along a new leading dimension (the broadcast of `x` against
a tensor with `b` rows). -/
def expand {b : ℕ} (x : Tensor α s) : Tensor α (b :: s) := fun _ => x

/-- `torch.cat((x, y))`. -/
def cat {m n : ℕ} (x : Tensor α (m :: s)) (y : Tensor α (n :: s)) : Tensor α ((m + n) :: s) :=
  Fin.append x y

/-- `torch.split(x, [m, n])`. -/
def split {m n : ℕ} (x : Tensor α ((m + n) :: s)) : Tensor α (m :: s) × Tensor α (n :: s) :=
  (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd m i))

end

/-- `x.unflatten(0, (a, b))`, row-major. -/
def unflatten {a b : ℕ} {s : List ℕ} (x : Tensor α ((a * b) :: s)) : Tensor α (a :: b :: s) :=
  fun i j => x (flatIdx i j)

/-- `x.view(a * b)` (`x.flatten(0, 1)`), row-major. -/
def flatten {a b : ℕ} (x : Tensor α [a, b]) : Tensor α [a * b] :=
  fun k => x[(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2]

/-- `x.transpose(0, 1)`. -/
def transpose {a b : ℕ} (x : Tensor α [a, b]) : Tensor α [b, a] := fun j i => x[i, j]

/-! ## Gather and scatter -/

/-- `torch.index_select(x, 0, idx)` (`x[idx]`). -/
def index_select {N M : ℕ} (x : Tensor α [N]) (idx : Tensor (Fin N) [M]) : Tensor α [M] :=
  fun i => x[idx[i]]

/-- An index into a dimension of size `N`: `Fin N`, or `Option (Fin N)` where `none` (an index of
`-1`) skips. -/
class Slot (ι : Type) (N : outParam ℕ) where
  slot : ι → Option (Fin N)

instance {N : ℕ} : Slot (Fin N) N := ⟨some⟩
instance {N : ℕ} : Slot (Option (Fin N)) N := ⟨id⟩

/-- `x.index_add(0, idx, v)` (`atomic_add`): position `k` gets `x[k]` plus every `v[i]` with
`idx[i] = k`. -/
def index_add [AddCommMonoid α] {ι : Type} {N M : ℕ} [Slot ι N] (x : Tensor α [N])
    (idx : Tensor ι [M]) (v : Tensor α [M]) : Tensor α [N] :=
  fun k => x[k] + ∑ i, if Slot.slot idx[i] = some k then v[i] else 0

/-- `F.one_hot(idx, N)`: row `i` is `1` at `idx[i]` and `0` elsewhere (all `0` for `none`). -/
def one_hot [Zero α] [One α] {ι : Type} {N M : ℕ} [Slot ι N] (idx : Tensor ι [M]) : Tensor α [M, N] :=
  fun i k => if Slot.slot idx[i] = some k then 1 else 0

/-- No two elements go to the same position. -/
def SlotsDistinct {ι : Type} {N M : ℕ} [Slot ι N] (idx : Tensor ι [M]) : Prop :=
  ∀ i j k, Slot.slot idx[i] = some k → Slot.slot idx[j] = some k → i = j

/-- `x.index_put(idx, v)`: position `k` gets `v[i]` for the `i` with `idx[i] = k`, and keeps `x[k]`
if there is none. With several such `i` the kernel's result is unspecified, so specs require
`SlotsDistinct idx`; taking the first one keeps the definition computable. -/
def index_put {ι : Type} {N M : ℕ} [Slot ι N] (x : Tensor α [N]) (idx : Tensor ι [M])
    (v : Tensor α [M]) : Tensor α [N] :=
  fun k => match (List.finRange M).find? fun i => Slot.slot idx[i] = some k with
    | some i => v[i]
    | none => x[k]

/-! ## Computed positions -/

/-- `x[i]` for a computed natural position `i`, `fill` past the end. -/
def getOr {n : ℕ} (x : Tensor α [n]) (i : ℕ) (fill : α) : α :=
  if h : i < n then x[(⟨i, h⟩ : Fin n)] else fill

/-- `x[i₁, …, iₖ]` for computed natural positions, `fill` past the end (or when positions are
missing). -/
def getAtOr : {s : List ℕ} → Tensor α s → List ℕ → α → α
  | [], x, _, _ => x
  | n :: _, x, i :: is, fill => if h : i < n then getAtOr (x ⟨i, h⟩) is fill else fill
  | _ :: _, _, [], fill => fill

/-- A computed integer position as an index of a dimension of size `n`, `none` when it is out of
range. -/
def asIndex? (n : ℕ) (i : ℤ) : Option (Fin n) :=
  if h : 0 ≤ i ∧ i.toNat < n then some ⟨i.toNat, h.2⟩ else none

/-! ## Variable-length segments (`cu_seqlens`) -/

section
variable {s : List ℕ}

/-- `B` consecutive segments of `T` indices: segment `b` is `[cu[b], cu[b + 1])`. -/
structure Varlen (B T : ℕ) where
  cu : Tensor ℕ [B + 1]
  mono : Monotone cu
  le : cu (Fin.last B) ≤ T

namespace Varlen

variable {B T : ℕ} (v : Varlen B T)

/-- Length of segment `b`. -/
def len (b : Fin B) : ℕ := v.cu[b.succ] - v.cu[b.castSucc]

/-- Index `i` of segment `b`. -/
def row (b : Fin B) (i : Fin (v.len b)) : Fin T :=
  ⟨v.cu[b.castSucc] + i, by
    have h1 : v.cu b.succ ≤ v.cu (Fin.last B) := v.mono (Fin.le_last _)
    have h2 := v.le
    have h3 : (i : ℕ) < v.cu b.succ - v.cu b.castSucc := i.isLt
    simp only [Tensor] at h1 h2 h3 ⊢
    exact (by simp only [GetElem.getElem]; omega)⟩

/-- `x[cu[b] : cu[b+1]]`. -/
def get (x : Tensor α (T :: s)) (b : Fin B) : Tensor α (v.len b :: s) :=
  fun i => x (v.row b i)

/-- The segment and position of index `t`: the inverse of `row`, `none` for an index outside every
segment. -/
def locate (t : Fin T) : Option ((b : Fin B) × Fin (v.len b)) :=
  (List.finRange B).findSome? fun b =>
    if h : v.cu b.castSucc ≤ t ∧ (t : ℕ) < v.cu b.succ then
      some ⟨b, ⟨t - v.cu b.castSucc, by
        unfold len; simp only [Tensor, GetElem.getElem] at h ⊢; omega⟩⟩
    else none

end Varlen

end

end Spec.Tensor
