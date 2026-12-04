module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Frontend.Kernel
public import Spec.Lowering.Layout
public import Spec.Lowering.Binding

@[expose] public section

/-!
# Lowering

`lower ptxLayout values params launch mem`: every element of every tensor is where the source
keeps it, before the launch for the inputs and after it for the results (whose entries see the
launch's arguments too, `Outcome`):

```
lower ⟨layout.inputs,  binding⟩ (state, input) params launch mem_pre
lower ⟨layout.outputs, binding⟩ ⟨state, input, f_machine state input, f_math state input⟩ params launch mem_post
```

For each index `i` of a view's tensor, the source's `*(var[i] + f_layout[i]) == tensor[i]`, or
`var[i] == tensor[i]` without `f_layout`:

```
memory[⟪var[i] + f_layout[i]⟫] = ⌞tensor[i]⌟
⟪var[i]⟫ = ⌞tensor[i]⌟
```

An optional tensor not given (`none`) has no elements: nothing of memory at its places.

An output with a `tolerance := (atol, rtol)` is stored to it: a real within `atol + rtol · |exact|`
of the spec's (`≈[tolerance]`), as the kernel's tests check it.

`⟪e⟫` is a source expression's value in the launch (C's arithmetic, a pointer plus `k` moving `k`
elements), `mem[p]` the element at pointer `p`, `⌞x⌟` the source's value of a tensor element `x`
(a real, an integer, `true` as 1).
With `X_ptr = 1000` (`*f32`) and `f_layout[1, 2] = 10`, `X[1, 2]` is the f32 at
`1000 + 10 * 4 = 1040`.
-/

namespace Spec.Lowering
open PtxSem.Semantics Frontend

/-- Where each logic tensor is in PTX: the views (logic → source), the binding (source → PTX). -/
structure PtxLayout (T : Type) where
  views : List (TensorLayout T)
  binding : Binding

variable {𝕜 : Type}

/-! ## Source values -/

/-- A value as the source sees it: an integer, a real (`±∞` too), or a pointer to `target`s. -/
inductive SrcValue (𝕜 : Type) where
  | int (value : ℤ)
  | real (value : ExtReal 𝕜)
  | pointer (address : ℤ) (target : SrcType)
  /-- a name compiled in: a setting (`reduction = "mean"`) -/
  | str (name : String)
  deriving DecidableEq

/-- The width of a value of source type `type` in PTX; none for a float format narrower than a
byte (`e2m1`, two to a byte). -/
def SrcType.ptxWidth : SrcType → Option Width
  | .float format => format.regWidth?
  | .int width _ => some width
  | .bool => some .w8
  | .pointer _ => some .w64

/-- `p + k` and `p - k` move a pointer `k` elements, as in C. -/
def SrcValue.add : SrcValue 𝕜 → SrcValue 𝕜 → Option (SrcValue 𝕜)
  | .int a, .int b => some (.int (a + b))
  | .pointer a target, .int k => do some (.pointer (a + k * (← target.ptxWidth).bytes) target)
  | .int k, .pointer a target => do some (.pointer (a + k * (← target.ptxWidth).bytes) target)
  | _, _ => none

def SrcValue.sub : SrcValue 𝕜 → SrcValue 𝕜 → Option (SrcValue 𝕜)
  | .int a, .int b => some (.int (a - b))
  | .pointer a target, .int k => do some (.pointer (a - k * (← target.ptxWidth).bytes) target)
  | _, _ => none

/-- An integer or a pointer as a number: a condition is true when it is nonzero. -/
def SrcValue.toInt : SrcValue 𝕜 → Option ℤ
  | .int value | .pointer value _ => some value
  | .real _ | .str _ => none

/-- An integer or a finite real as a real: none for `±∞`, a pointer or a name. -/
def SrcValue.toReal? [IntCast 𝕜] : SrcValue 𝕜 → Option 𝕜
  | .real value => value.toReal?
  | .int value => some (value : 𝕜)
  | .pointer _ _ | .str _ => none

/-- `a * b`: of integers, as C; of a real and a number, a real (a code times its scale). -/
def SrcValue.mul [IntCast 𝕜] [Mul 𝕜] : SrcValue 𝕜 → SrcValue 𝕜 → Option (SrcValue 𝕜)
  | .int a, .int b => some (.int (a * b))
  | a, b => do return .real (((← a.toReal?) * (← b.toReal?) : 𝕜) : ExtReal 𝕜)

/-- `op` on two numbers, as C applies `*` or `<`. -/
def intOp (op : ℤ → ℤ → ℤ) (a b : Option (SrcValue 𝕜)) : Option (SrcValue 𝕜) := do
  return .int (op (← (← a).toInt) (← (← b).toInt))

/-- A comparison of two numbers: of integers, `intCmp` as `intOp`; else of finite reals, `realCmp`
(a scale read from memory against `0`). -/
def cmpOp [IntCast 𝕜] (intCmp : ℤ → ℤ → ℤ) (realCmp : 𝕜 → 𝕜 → ℤ) (a b : Option (SrcValue 𝕜)) :
    Option (SrcValue 𝕜) :=
  match intOp intCmp a b with
  | some v => some v
  | none => do return .int (realCmp (← (← a).toReal?) (← (← b).toReal?))

/-- The value of source type `type` a cell's value `v` holds: a float of its format, an integer
(signed by its type) or a pointer. -/
def SrcType.decode : SrcType → Val 𝕜 → Option (SrcValue 𝕜)
  | .float format, .num cellFormat value => if cellFormat = format then some (.real value) else none
  | .int width true, .int bits => some (.int (if bits < 2 ^ (width.bits - 1) then bits else bits - 2 ^ width.bits))
  | .int _ false, .int bits => some (.int bits)
  | .bool, .int bits => some (.int bits)
  | .pointer target, .int bits => some (.pointer bits target)
  | _, _ => none

/-- The source type an element type `as` reads a place as; none for a width PTX has no cell of. -/
def _root_.Spec.Layout.ElemType.srcType : Layout.ElemType → Option SrcType
  | .float format => some (.float format)
  | .int 8 signed => some (.int .w8 signed)
  | .int 16 signed => some (.int .w16 signed)
  | .int 32 signed => some (.int .w32 signed)
  | .int 64 signed => some (.int .w64 signed)
  | .int _ _ => none

section
variable {μ : Type} [MemRead μ 𝕜]

/-- The value of source type `type` at `address` of `memory` (memory at launch, or the cells a
kernel's writes compose to). -/
def read (memory : μ) (address : ℤ) (type : SrcType) : Option (SrcValue 𝕜) :=
  if address < 0 then none else
  (type.ptxWidth.bind (MemRead.load memory address.toNat)).bind type.decode

/-- `memory[p]`: the element pointer `p` points to. -/
def deref (memory : μ) : Option (SrcValue 𝕜) → Option (SrcValue 𝕜)
  | some (.pointer address target) => read memory address target
  | _ => none

instance : GetElem μ (Option (SrcValue 𝕜)) (Option (SrcValue 𝕜)) (fun _ _ => True) where
  getElem memory pointer _ := deref memory pointer

end

/-- `a ≈ b`: two source values are the same number: equal, or an integer and a real of its value.
A source may pass an integer where the spec has a real, which the kernel converts as C does
(Liger's `n_non_ignore : i32`, a count it divides by), or a real where the spec has an integer (a
label as `*fp32`). -/
def SrcValue.Same [IntCast 𝕜] : Option (SrcValue 𝕜) → Option (SrcValue 𝕜) → Prop
  | some (.int k), some (.real r) | some (.real r), some (.int k) => r = ((k : 𝕜) : ExtReal 𝕜)
  | a, b => a = b

@[inherit_doc] local infix:50 " ≈ " => SrcValue.Same

/-- A tensor's elements in memory, `stored`, are its spec's, `exact`, to `tolerance`: each the same
(`≈`) without one, and for an intermediate result. With another, an element the spec has as no
finite real is the same, and the others are reals the tolerance's test accepts, `a` stored and `b`
the spec's (`scaled`'s of scale `s`; `byFormat`'s the choice of the format each is stored in,
`format`). -/
def Tolerance.Holds [Field 𝕜] [LinearOrder 𝕜] {ι : Type} [Fintype ι] :
    Option Tolerance → (stored exact scale : ι → Option (SrcValue 𝕜)) → (format : ι → Option Numerics.FloatFormat) →
      Prop
  | none, stored, exact, _, _ => ∀ i, stored i ≈ exact i
  | some tolerance, stored, exact, scale, format =>
    let real i := ((exact i).bind SrcValue.toReal?).isSome
    let a i := if real i then ((stored i).bind SrcValue.toReal?).getD 0 else 0
    let b i := if real i then ((exact i).bind SrcValue.toReal?).getD 0 else 0
    let s i := ((scale i).bind SrcValue.toReal?).getD 0
    let reals : Prop := ∀ i, if real i then ((stored i).bind SrcValue.toReal?).isSome else stored i ≈ exact i
    match tolerance with
    | .allclose atol rtol => reals ∧ ∀ i, |a i - b i| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b i|
    | .relMax maxtol rmstol =>
      let ms : 𝕜 := (∑ i, b i ^ 2) / Fintype.card ι   -- rms(b)²
      reals ∧ (∀ i, (a i - b i) ^ 2 ≤ (maxtol : 𝕜) ^ 2 * max ms (b i ^ 2)) ∧
      ∑ i, (a i - b i) ^ 2 / max ms (b i ^ 2) ≤ Fintype.card ι * (rmstol : 𝕜) ^ 2
    | .calcDiff δ => reals ∧ ∑ i, (a i - b i) ^ 2 ≤ (δ : 𝕜) * ∑ i, (a i ^ 2 + b i ^ 2)
    | .scaled tol floor => reals ∧ ∀ i, |a i - b i| ≤ (tol : 𝕜) * |s i| + (floor : 𝕜)
    | .intermediate => ∀ i, stored i ≈ exact i
    -- (each element to the element-wise choice of its format: `allclose`'s and `scaled`'s bound, `intermediate`'s
    -- the same; a format of no choice the same; another choice none)
    | .byFormat choices => reals ∧ ∀ i, match (format i).bind (fun format => List.lookup format choices) with
      | some (.allclose atol rtol) => |a i - b i| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b i|
      | some (.scaled tol floor) => |a i - b i| ≤ (tol : 𝕜) * |s i| + (floor : 𝕜)
      | some .intermediate | none => a i = b i
      | some _ => False

/-! ## Logic entries -/

/-- The source's value of a logic entry (`none` where an optional tensor is not given). -/
def _root_.Spec.SpecEntryType.lower : (type : SpecEntryType) → type.type 𝕜 → Option (SrcValue 𝕜)
  | .real, entry => some (.real ((id (α := 𝕜) entry : 𝕜) : ExtReal 𝕜))
  | .extendedReal, entry => some (.real (WithBot.map (fun y : 𝕜 => (y : WithTop 𝕜)) (id (α := WithBot 𝕜) entry)))
  | .upperExtendedReal, entry => some (.real (WithBot.some (id (α := WithTop 𝕜) entry)))
  | .integer, entry => some (.int (id (α := ℤ) entry))
  | .natural, entry => some (.int (Int.ofNat entry))
  | .index size, entry => some (.int (Int.ofNat (@Fin.val size entry)))
  | .boolean, entry => some (.int (cond entry 1 0))
  | .bits width, entry => some (.int (Int.ofNat (@BitVec.toNat width entry)))
  | .string, entry => some (.str (id (α := String) entry))
  | .optional inner, entry => Option.bind (α := inner.type 𝕜) entry inner.lower

open Classical in
/-- The source's value of a logic entry `x`, by the type its view records. -/
noncomputable def srcValue {α : Type} [HasSpecEntryType α] (x : α) : Option (SrcValue 𝕜) :=
  let type := HasSpecEntryType.specEntryType (α := α)
  if sameType : α = type.type 𝕜 then type.lower (cast sameType x) else none

/-- `⌞x⌟`: the source's value of a tensor element `x`. -/
notation "⌞" x "⌟" => srcValue x

/-- Whether tensor element `x` is no element: an entry of an optional tensor not given (`none`). -/
noncomputable def absent {α : Type} [HasSpecEntryType α] (x : α) : Bool :=
  (HasSpecEntryType.specEntryType (α := α) matches .optional _) && (⌞x⌟ : Option (SrcValue 𝕜)).isNone

instance {T : Type} (view : TensorLayout T) : HasSpecEntryType view.α := view.hasSpecEntryType

/-- An index of a tensor of shape `shape`: `(i, j)` for `[n, d]`, `(g, m, k)` with `m < M g` for
group `g` of `[M g, K g]`. -/
def _root_.Spec.Shape.Index : Shape → Type
  | .scalar => Unit
  | .dim size rest => (i : Fin size) × (rest i).Index

instance _root_.Spec.Shape.instFintypeIndex : (shape : Shape) → Fintype shape.Index
  | .scalar => inferInstanceAs (Fintype Unit)
  | .dim size rest =>
    have := fun i => Spec.Shape.instFintypeIndex (rest i)
    inferInstanceAs (Fintype ((i : Fin size) × (rest i).Index))

/-- `x[i]` for an index `i` of all the tensor's dimensions. -/
def _root_.Spec.Shape.at {α : Type} : (shape : Shape) → shape.Tensor α → shape.Index → α
  | .scalar, x, _ => x
  | .dim _ rest, x, ⟨i, inner⟩ => (rest i).at (x i) inner

instance {α : Type} {shape : Shape} :
    GetElem (shape.Tensor α) shape.Index α (fun _ _ => True) where
  getElem x i _ := shape.at x i

/-! ## Lowering -/

section
variable [Field 𝕜] (binding : Binding) (params : List Param) (launch : Launch 𝕜)
include binding params launch

/-- A source variable's value in the launch: from its `.param`, or compiled in. -/
def srcVar (srcName : String) : Option (SrcValue 𝕜) :=
  match binding srcName with
  | some (.compileTime value) => some (.int value)
  | some (.compileTimeReal value) => some (.real ((value : 𝕜) : ExtReal 𝕜))
  | some (.compileTimeString name) => some (.str name)
  | some (.param ptxName offset type) => do
    let param ← params.find? (·.name == ptxName)
    read launch.param (param.offset + offset) type
  | some (.tensorMap ptxName offset field type) => do
    let param ← params.find? (·.name == ptxName)
    let map ← launch.tmaps (param.offset + offset)
    match field, type with
    | .base, .pointer target => some (.pointer map.base target)
    | .stride k elementBytes, _ => do
      let bytes ← map.strides[k]?
      if elementBytes = 0 then none else some (.int ((bytes / elementBytes : ℕ) : ℤ))
    | .dim k, _ => do pure (.int ((← map.dims[k]?) : ℤ))
    | _, _ => none
  | some (.sreg reg) => (launch.sreg 0 reg).map (.int ·)  -- the same for every thread
  | none => none

variable {μ : Type} [MemRead μ 𝕜] (mem : μ)
include mem

/-- `⟪e⟫`: a source expression's value in the launch, by C's rules (`/` and `%` truncate). -/
def eval [LinearOrder 𝕜] : Layout.Expr → Option (SrcValue 𝕜)
  | .var srcName => srcVar binding params launch srcName
  | .lit k => some (.int k)
  | .get a i =>
    let srcName := (Layout.Expr.get a i).toString
    if (binding srcName).isSome then srcVar binding params launch srcName  -- layout_X.stride[0], a .param
    else deref mem (do (← eval a).add (← eval i))                          -- a[i] = *(a + i)
  | .add a b => do (← eval a).add (← eval b)
  | .sub a b => do (← eval a).sub (← eval b)
  | .mul a b => do (← eval a).mul (← eval b)
  | .div a b => if (eval b).bind (·.toInt) = some 0 then none else intOp Int.tdiv (eval a) (eval b)
  | .mod a b => if (eval b).bind (·.toInt) = some 0 then none else intOp Int.tmod (eval a) (eval b)
  | .ite c a b =>  -- a condition not given (`none`, a `constexpr None`) is false, a name true
    match eval c with
    | none => eval b
    | some (.str name) => if name.isEmpty then eval b else eval a  -- `Y_TMA_MODE = "dense"`
    | some c => do if (← c.toInt) ≠ 0 then eval a else eval b
  | .lt a b => cmpOp (fun x y => if x < y then 1 else 0) (fun x y => if x < y then 1 else 0) (eval a) (eval b)
  | .le a b => cmpOp (fun x y => if x ≤ y then 1 else 0) (fun x y => if x ≤ y then 1 else 0) (eval a) (eval b)
  | .eq a b => intOp (fun x y => if x = y then 1 else 0) (eval a) (eval b)
  | .ne a b => intOp (fun x y => if x ≠ y then 1 else 0) (eval a) (eval b)
  | .and a b => do  -- a && b: b only where a holds
    if (← (← eval a).toInt) = 0 then return .int 0
    return .int (if (← (← eval b).toInt) ≠ 0 then 1 else 0)
  | .or a b => do   -- a || b: b only where a fails
    if (← (← eval a).toInt) ≠ 0 then return .int 1
    return .int (if (← (← eval b).toInt) ≠ 0 then 1 else 0)
  | .not a => do return .int (if (← (← eval a).toInt) = 0 then 1 else 0)
  | .pow a b => do  -- an integer to an integer power: `256 ^ j` an integer, `2 ^ (scale - 127)` a real
    let base ← (← eval a).toInt
    let exponent ← (← eval b).toInt
    if 0 ≤ exponent then return .int (base ^ exponent.toNat)
    return .real ((((base : ℚ) ^ exponent : ℚ) : 𝕜) : ExtReal 𝕜)
  | .as target p => do  -- `reinterpret_cast`: the address `p` holds, its elements `target`s
    let .pointer address _ ← eval p | none
    return .pointer address (← target.srcType)

end

set_option hygiene false in
/-- `⟪e⟫`: a source expression's value in this launch, for the `binding`, `params`, `launch` and
`mem` in scope. -/
local notation "⟪" e "⟫" => eval binding params launch mem e

/-- The float format element `i` of `view` is stored in: the element type of the pointer it is read through,
`var[i] + f_layout[i]`; none for a scalar argument, or a pointer to no float. -/
def storedFormat [Field 𝕜] [LinearOrder 𝕜] {μ : Type} [MemRead μ 𝕜] (binding : Binding) (params : List Param)
    (launch : Launch 𝕜) (mem : μ) {T : Type} (view : TensorLayout T) (i : view.shape.Index) :
    Option Numerics.FloatFormat :=
  match view.f_layout with
  | some f_layout => match ⟪view.var[i] + f_layout[i]⟫ with
    | some (.pointer _ (.float format)) => some format
    | _ => none
  | none => none

/-- The cells `⟪e⟫` loads from `mem`: each `a[i]`'s `*(a + i)`, its address and width, in the branches
`eval` takes (a paged cache's `block_table[…]`, a cache index's `cache_batch_idx[b]`). -/
def cellsRead [Field 𝕜] [LinearOrder 𝕜] {μ : Type} [MemRead μ 𝕜] (binding : Binding) (params : List Param)
    (launch : Launch 𝕜) (mem : μ) : Layout.Expr → List (ℤ × Width)
  | .var _ | .lit _ => []
  | .get a i =>
    if (binding (Layout.Expr.get a i).toString).isSome then [] else
    let at_ : Option (SrcValue 𝕜) := do (← eval binding params launch mem a).add (← eval binding params launch mem i)
    cellsRead binding params launch mem a ++ cellsRead binding params launch mem i ++
      match at_ with
      | some (.pointer p target) => (target.ptxWidth.map (p, ·)).toList
      | _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .le a b | .eq a b | .ne a b | .pow a b =>
    cellsRead binding params launch mem a ++ cellsRead binding params launch mem b
  | .as _ p => cellsRead binding params launch mem p
  | .ite c a b =>
    cellsRead binding params launch mem c ++
      match eval binding params launch mem c with
      | none => cellsRead binding params launch mem b
      | some (.str name) => if name.isEmpty then cellsRead binding params launch mem b else cellsRead binding params launch mem a
      | some c => match c.toInt with
        | some z => if z ≠ 0 then cellsRead binding params launch mem a else cellsRead binding params launch mem b
        | none => []
  | .and a b =>
    cellsRead binding params launch mem a ++
      match (eval binding params launch mem a).bind (·.toInt) with
      | some z => if z = 0 then [] else cellsRead binding params launch mem b
      | none => []
  | .or a b =>
    cellsRead binding params launch mem a ++
      match (eval binding params launch mem a).bind (·.toInt) with
      | some z => if z ≠ 0 then [] else cellsRead binding params launch mem b
      | none => []
  | .not a => cellsRead binding params launch mem a


/-- Lowers a predicate on the spec's math tensors to a predicate on PTX memory. Here the predicate
is `tensors = values`, and its lowering says memory holds every element of `values` where the views
and the binding put it, to each view's tolerance (none for the inputs: exact); an optional tensor not
given has no elements, nothing of memory read for it. -/
def lower {T μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜]
  (ptxLayout : PtxLayout T)     -- layout mapping from math to ptx model
  (values : T)                  -- the spec's values: `(state, input)`, or a launch's `Outcome`
  (params : List Param)         -- the kernel's .param declarations
  (launch : Launch 𝕜)           -- the launch's arguments
  (mem : μ)                     -- ptx memory
  : Prop :=
    let binding := ptxLayout.binding            -- source variable ↦ PTX variable, read by ⟪e⟫
    ∀ view ∈ ptxLayout.views,                   -- each view: a spec tensor, its var and f_layout
      -- element i in memory, `*(var[i] + f_layout[i])`; or an argument, `var[i]`; none where the
      -- spec has no element (`absent`)
      let stored (i : view.shape.Index) : Option (SrcValue 𝕜) :=
        if absent (𝕜 := 𝕜) (view.tensor values)[i] then none else
        match view.f_layout with
        | some f_layout => mem[⟪view.var[i] + f_layout[i]⟫]
        | none => ⟪view.var[i]⟫
      -- the spec's tensor at `values`, e.g. `input.X`, stored to the view's tolerance (of its scale, of
      -- the format each element is stored in)
      Tolerance.Holds view.tolerance stored (fun i => ⌞(view.tensor values)[i]⌟)
        (fun i => (view.scale.map fun scale => ⌞(scale values)[i]⌟).join)
        (storedFormat binding params launch mem view)

end Spec.Lowering
