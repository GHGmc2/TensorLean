module

public import Mathlib.Order.WithBot
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# Tensors

A tensor is a function from indices to entries: `Tensor α [n₁, …, nₖ]` is the curried function type
`Fin n₁ → ⋯ → Fin nₖ → α`, the convention of Mathlib's `Matrix`.

Notation, as in PyTorch:
* `x[i, j]` is entry `(i, j)` of `x`, and `x[i]` its row `i` (the application `x i j`);
* `fun i j => …` is the tensor whose entry `(i, j)` is `…`;
* `-∞` is `-inf`, in a tensor of type `Tensor (WithBot 𝕜) s` (entries in `𝕜` and `-∞`);
  `nan_to_num x (neginf := v)` is `x` with `-∞` replaced by `v`.

`𝕜` is the scalar type: `ℝ` for the definition, `ℚ` to evaluate a spec. `α` is any entry type.

`memo x` is `x`; evaluating it computes every entry once. The library's operations return their
results through it, so that evaluating a spec computes each intermediate tensor once, as eager
PyTorch does.
-/

namespace Spec

universe u

variable {α : Type u}

/-- `Tensor α [n₁, …, nₖ]` is `Fin n₁ → ⋯ → Fin nₖ → α`. -/
abbrev Tensor (α : Type u) : List ℕ → Type u
  | [] => α
  | n :: s => Fin n → Tensor α s

/-! ## Indexing -/

/-- `x[i]`: row `i` of a tensor. -/
@[default_instance]
instance tensorGetElem {n : ℕ} {s : List ℕ} :
    GetElem (Tensor α (n :: s)) (Fin n) (Tensor α s) (fun _ _ => True) where
  getElem x i _ := x i

/-- `x[i]` for a tensor given by a function of its index. -/
@[default_instance]
instance funGetElem {β : Type u} {n : ℕ} : GetElem (Fin n → β) (Fin n) β (fun _ _ => True) where
  getElem x i _ := x i

/-- `x[2]`: a literal index, checked against the dimension. -/
instance tensorGetElemNat {n : ℕ} {s : List ℕ} :
    GetElem (Tensor α (n :: s)) ℕ (Tensor α s) (fun _ i => i < n) where
  getElem x i h := x ⟨i, h⟩

/-- `x[i, j, …]`: entry `(i, j, …)` of a tensor, the application `x i j …`. -/
syntax:max term noWs "[" term ", " term,+ "]" : term

macro_rules
  | `($x[$i, $js,*]) => `($x $i $js*)

/-! ## `-inf` -/

/-- `-inf`: the bottom `⊥` of `WithBot α`, the entries of `α` and `-inf`. -/
notation "-∞" => (⊥ : WithBot _)

namespace Tensor

/-- `torch.nan_to_num(x, neginf=neginf)`: `x` with `-∞` replaced by `neginf`. -/
def nan_to_num : {s : List ℕ} → Tensor (WithBot α) s → (neginf : α) → Tensor α s
  | [], x, neginf => WithBot.unbotD neginf x
  | _ :: _, x, neginf => fun i => nan_to_num (x i) neginf

/-! ## Evaluation -/

/-- A tensor and its shape. `memo` returns its result through this structure: the compiler keeps
it as a heap object, so a caller that binds the result and applies it shares the stored entries
(a tensor bound to a call and applied is otherwise evaluated anew at each application). -/
structure Memo (α : Type u) (s : List ℕ) where
  get : Tensor α s
  shape : List ℕ

/-- The entries of a tensor of shape `s` as nested arrays of thunks: each entry is computed when it
is first read, and once. Lazy, because the compiler evaluates the body of a definition whose type is
a tensor anew at each entry: a `memo` there reads only the entries it needs. Untyped, so that the
match is on the shape alone and the array is built before the lookup closure. -/
unsafe def memoTable : List ℕ → NonScalar → NonScalar
  | [], x => x
  | n :: s, x =>
    let f : ℕ → NonScalar := unsafeCast x
    let rows : Array (Thunk NonScalar) :=
      Array.ofFn (n := n) fun i => Thunk.mk fun _ => memoTable s (f i.val)
    unsafeCast fun i : ℕ => rows[i]!.get

@[noinline] unsafe def memoBoxImpl {s : List ℕ} (x : Tensor α s) : Memo α s :=
  ⟨unsafeCast (memoTable s (unsafeCast x)), s⟩

/-- `x` and its shape. Evaluation computes the entries once (`memoBoxImpl`). -/
@[implemented_by memoBoxImpl]
def memoBox {s : List ℕ} (x : Tensor α s) : Memo α s := ⟨x, s⟩

/-- `x`. Evaluation computes its entries once (`memoBox`). The operations that return through it
are `@[inline]`, so that their callers also get the stored entries. -/
@[inline] def memo {s : List ℕ} (x : Tensor α s) : Tensor α s := (memoBox x).get

end Tensor

/-! ## Optional inputs -/

/-- A condition on the value of an optional input, when it is given. -/
instance decidableForallEqSome (o : Option α) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ a, o = some a → p a) :=
  match o with
  | none => isTrue fun _ h => nomatch h
  | some a => decidable_of_iff (p a) ⟨fun h _b hb => Option.some_inj.mp hb ▸ h, fun h => h a rfl⟩

end Spec
