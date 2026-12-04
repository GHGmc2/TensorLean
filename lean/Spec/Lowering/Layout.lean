module

public import Mathlib.Algebra.Field.Defs
public import Spec.TensorOps.Tensor
public import Spec.Numerics.FloatFormat

@[expose] public section

/-!
# Layouts

A layout says where a kernel keeps the tensors of its spec. It lists the tensors the kernel reads
(the inputs, and the state before the launch) and the ones it writes (the outputs, and the state
after). Each is at a source variable, element `[i, j, …]` at an index written over the source's
variables, by their names in the source:

```
Layout := with (X_ptr, X_stride, Y_ptr, Y_stride)
  { inputs := [
      { tensor := input.X[i, j]
        var    := X_ptr
        layout := i * X_stride + j } ]

    outputs := [
      { tensor := output.Y[i, j]
        var    := Y_ptr
        layout := i * Y_stride + j } ] }
```

A scalar argument has no `layout`: the variable is the value (`{ tensor := input.eps  var := eps }`);
a scalar in memory has one (`{ tensor := input.alpha  var := alpha_ptr  layout := 0 }`). Every
entry of a tensor may be one scalar argument (`{ tensor := input.alpha[_]  var := alpha }`).
The variables are the kernel's arguments (or their fields, `params.q_row_stride`), the arrays they
point to (`block_table[k]`) and constants; a name that is a keyword of Lean is written `«in»`.
Where the kernel stores a tensor by an argument, `var` and `layout` branch on it as the source does:
`if params.unpadded_lse then h * params.total_q + params.cu_seqlens_q[b] + i else …`, a variable
alone being true when it is nonzero (a pointer that is given).
A tensor updated in place is in both lists. A tensor the kernel moves by TMA names the box its
tensor map copies and the map's extents, in elements, dimension 0 (the contiguous one) first, and the
map's swizzle in bytes (`box := (kSwizzleAMode / 2, BLOCK_M)  extent := (shape_k, shape_m)
swizzle := kSwizzleAMode`), as the host builds the map; the
bytes of an element are its format's, `tensor_map_cd.elementBytes` where the format is the
kernel's template's (`kSwizzleCDMode / tensor_map_cd.elementBytes`). Values fixed when the kernel is compiled (a format, a
flag of a template) are not in a layout. An output stored with a loss of precision (a cast to bf16,
fp8 codes and their scales) says how much, `tolerance := (atol, rtol)`, as the kernel's tests check
it; the spec's values stay exact.
-/

namespace Spec

namespace Layout

/-- The element type a place is read as (`as(ptr, e4m3)`): a float of a format, or an integer `bits`
wide, signed or not. -/
inductive ElemType where
  | float (format : Numerics.FloatFormat)
  | int (bits : ℕ) (signed : Bool)

namespace ElemType
/-- fp8 E4M3 (`__nv_fp8_e4m3`) -/
def e4m3 : ElemType := .float .e4m3fn
def bf16 : ElemType := .float .bf16
def f32 : ElemType := .float .fp32
def u8 : ElemType := .int 8 false
def u32 : ElemType := .int 32 false
def u64 : ElemType := .int 64 false
def i32 : ElemType := .int 32 true

/-- The type of name `name` above, as `as(p, name)` gives it. -/
def ofName? : String → Option ElemType
  | "e4m3" => some e4m3 | "bf16" => some bf16 | "f32" => some f32
  | "u8" => some u8 | "u32" => some u32 | "u64" => some u64 | "i32" => some i32
  | _ => none
end ElemType

/-- An expression over the source's variables, as a layout writes it: `X_stride`,
`block_table[b * block_table_batch_stride + i / page_block_size]`; of integers, and of the reals
stored in memory, a code times its scale (`q[i] * 2 ^ (scales[i / 32] - 127)`). -/
inductive Expr where
  | var (name : String)
  | get (a i : Expr)
  | lit (k : ℤ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  | mod (a b : Expr)
  /-- `c ? a : b`, `c` true when nonzero -/
  | ite (c a b : Expr)
  /-- `1` or `0` -/
  | lt (a b : Expr)
  | le (a b : Expr)
  | eq (a b : Expr)
  | ne (a b : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | not (a : Expr)
  /-- `a ^ b` of integers: an E8M0 scale's value `2 ^ (scale - 127)`, a byte of a word
  `word / 256 ^ j % 256` -/
  | pow (a b : Expr)
  /-- `as(p, e4m3)`: pointer `p` read as `e4m3`s, its address the same (the kernel's
  `reinterpret_cast<const __nv_fp8_e4m3 *>(p)` of a byte buffer) -/
  | as (target : ElemType) (p : Expr)

namespace Expr

instance : Add Expr := ⟨add⟩
instance : Sub Expr := ⟨sub⟩
instance : Mul Expr := ⟨mul⟩
instance : Div Expr := ⟨div⟩
instance : Mod Expr := ⟨mod⟩
instance : HPow Expr Expr Expr := ⟨pow⟩
instance : NatCast Expr := ⟨fun k => lit k⟩
instance {n : ℕ} : OfNat Expr n := ⟨lit n⟩
instance : GetElem Expr Expr Expr (fun _ _ => True) := ⟨fun a i _ => get a i⟩
instance : GetElem Expr ℕ Expr (fun _ _ => True) := ⟨fun a i _ => get a i⟩

/-- The expression as the source writes it. -/
protected def toString : Expr → String
  | var x => x
  | get a i => s!"{a.toString}[{i.toString}]"
  | lit k => toString k
  | add a b => s!"({a.toString} + {b.toString})"
  | sub a b => s!"({a.toString} - {b.toString})"
  | mul a b => s!"{a.toString} * {b.toString}"
  | div a b => s!"{a.toString} / {b.toString}"
  | mod a b => s!"{a.toString} % {b.toString}"
  | ite c a b => s!"({c.toString} ? {a.toString} : {b.toString})"
  | lt a b => s!"{a.toString} < {b.toString}"
  | le a b => s!"{a.toString} <= {b.toString}"
  | eq a b => s!"{a.toString} == {b.toString}"
  | ne a b => s!"{a.toString} != {b.toString}"
  | and a b => s!"({a.toString} && {b.toString})"
  | or a b => s!"({a.toString} || {b.toString})"
  | not a => s!"!{a.toString}"
  | pow a b => s!"{a.toString} ** {b.toString}"
  | as _ p => s!"as({p.toString})"

instance : ToString Expr := ⟨Expr.toString⟩

/-- The fields of a CUTLASS `FastDivmod` source variable `x` (`x.divisor`, `x.multiplier`,
`x.shift_right`) as `find_divisor` sets them from the divisor (`cutlass/fast_math.h:258`): none for
a divisor of 1 (or 0, a divmod built for 1 and given the divisor 0 after, as FA3's
`attention_chunk_divmod`); else the shift `ceil(log2 divisor) - 1` and the multiplier
`ceil(2 ^ (32 + shift) / divisor)`: `{ holds := Layout.Expr.fastDivmod mainloop.qhead_per_khead_divmod }`. -/
def fastDivmod : Expr → Expr
  | var x =>
    let divisor := var (x ++ ".divisor")
    let multiplier := var (x ++ ".multiplier")
    let shift := var (x ++ ".shift_right")
    ite (le divisor 1) (and (eq multiplier 0) (eq shift 0))
      (and (and (lt (pow 2 shift) divisor) (le divisor (pow 2 (add shift 1))))
        (eq multiplier (div (sub (add (pow 2 (add 32 shift)) divisor) 1) divisor)))
  | _ => lit 0

end Expr

end Layout

/-- A tensor's shape, a dimension's size depending on the indices before it: `[n, d]`, or group `g`
of `[M g, K g]` for `(g : Fin G) → Tensor 𝕜 [M g, K g]`. -/
inductive Shape where
  | scalar
  | dim (size : ℕ) (rest : Fin size → Shape)

/-- The tensors of shape `shape`: `Fin n → Fin d → α` for `[n, d]`. -/
abbrev Shape.Tensor (α : Type) : Shape → Type
  | .scalar => α
  | .dim size rest => (i : Fin size) → (rest i).Tensor α

/-- The shape of a tensor of type `τ` with elements of type `α`, read off `τ` (`Tensor 𝕜 [n, d]`,
`(g : Fin G) → Tensor 𝕜 [M g, K g]`), and `exprs`, the type of a layout's expressions of that shape
(`(g : Fin G) → Fin (M g) → Fin (K g) → Layout.Expr`). -/
class HasShape (τ : Type) (α : outParam Type) (exprs : outParam Type) where
  shape : Shape
  eq : τ = shape.Tensor α
  exprsEq : exprs = shape.Tensor Layout.Expr

/-- An element, no dimension. -/
instance (priority := low) {α : Type} : HasShape α α Layout.Expr := ⟨.scalar, rfl, rfl⟩

/-- A dimension of `size`, each index with its own shape after it. -/
instance {size : ℕ} {τ : Fin size → Type} {α : Type} {exprs : Fin size → Type}
    [shapeOf : ∀ i, HasShape (τ i) α (exprs i)] :
    HasShape ((i : Fin size) → τ i) α ((i : Fin size) → exprs i) where
  shape := .dim size fun i => (shapeOf i).shape
  eq := congrArg (fun tensorOf => (i : Fin size) → tensorOf i) (funext fun i => (shapeOf i).eq)
  exprsEq :=
    congrArg (fun exprsOf => (i : Fin size) → exprsOf i) (funext fun i => (shapeOf i).exprsEq)

instance {α : Type} {shape : Shape} : HasShape (shape.Tensor α) α (shape.Tensor Layout.Expr) :=
  ⟨shape, rfl, rfl⟩

/-- The elements of an optional tensor of type `τ`, each `none` without the tensor, of type
`entries`: `Tensor (Option 𝕜) [n]` for `Tensor 𝕜 [n]`. -/
class HasEntries (τ : Type) (entries : outParam Type) where
  entriesOf : Option τ → entries

/-- An element: itself, or `none`. -/
instance (priority := low) {α : Type} : HasEntries α (Option α) := ⟨id⟩

instance {size : ℕ} {τ : Fin size → Type} {entries : Fin size → Type}
    [entriesOf : ∀ i, HasEntries (τ i) (entries i)] :
    HasEntries ((i : Fin size) → τ i) ((i : Fin size) → entries i) :=
  ⟨fun tensor i => (entriesOf i).entriesOf (tensor.map (· i))⟩

/-- An optional tensor as the tensor of its elements, each `none` without the tensor: how a layout
names an optional tensor (`input.bias.entries[m]`). -/
def _root_.Option.entries {τ entries : Type} [HasEntries τ entries] (tensor : Option τ) : entries :=
  HasEntries.entriesOf tensor

/-- The type of a tensor's entries in the spec, as the lowering places them. -/
inductive SpecEntryType where
  /-- reals (`𝕜`) -/
  | real
  /-- reals and `-∞` (`WithBot 𝕜`) -/
  | extendedReal
  /-- reals and `+∞` (`WithTop 𝕜`) -/
  | upperExtendedReal
  | integer
  | natural
  /-- indices (`Fin size`) -/
  | index (size : ℕ)
  | boolean
  /-- words of `width` bits (`BitVec width`), a seed or a counter -/
  | bits (width : ℕ)
  /-- a name the source gives a setting (`reduction = "mean"`), the spec's as `srcName` -/
  | string
  /-- the entries of an optional tensor (`Option`), `none` where it is not given -/
  | optional (inner : SpecEntryType)

/-- The type of the entries of `specEntryType`, reals in `𝕜`. -/
def SpecEntryType.type (𝕜 : Type) : SpecEntryType → Type
  | .real => 𝕜
  | .extendedReal => WithBot 𝕜
  | .upperExtendedReal => WithTop 𝕜
  | .integer => ℤ
  | .natural => ℕ
  | .index size => Fin size
  | .boolean => Bool
  | .bits width => BitVec width
  | .string => String
  | .optional inner => Option (inner.type 𝕜)

/-- The `SpecEntryType` of entries of type `α`, found for each tensor of a layout. -/
class HasSpecEntryType (α : Type) where
  specEntryType : SpecEntryType

/-- Any other type is the reals: a spec's `𝕜`, whatever it assumes of it, or a generic `α`. -/
instance (priority := low) {𝕜 : Type} : HasSpecEntryType 𝕜 := ⟨.real⟩
instance {𝕜 : Type} : HasSpecEntryType (WithBot 𝕜) := ⟨.extendedReal⟩
instance {𝕜 : Type} : HasSpecEntryType (WithTop 𝕜) := ⟨.upperExtendedReal⟩
instance : HasSpecEntryType ℤ := ⟨.integer⟩
instance : HasSpecEntryType ℕ := ⟨.natural⟩
instance {size : ℕ} : HasSpecEntryType (Fin size) := ⟨.index size⟩
instance : HasSpecEntryType Bool := ⟨.boolean⟩
instance {width : ℕ} : HasSpecEntryType (BitVec width) := ⟨.bits width⟩
instance : HasSpecEntryType String := ⟨.string⟩
instance {α : Type} [HasSpecEntryType α] : HasSpecEntryType (Option α) :=
  ⟨.optional (HasSpecEntryType.specEntryType (α := α))⟩

/-- How close an output's elements in memory must be to the spec's, as the kernel's tests check it:
each stored element `a`, the spec's `b`. -/
inductive Tolerance where
  /-- each element: `|a - b| ≤ atol + rtol · |b|` (`torch.allclose`) -/
  | allclose (atol rtol : ℚ)
  /-- each element: `|a - b| ≤ maxtol · max(rms(b), |b|)`, and the rms of those relative errors at
  most `rmstol` (triton_kernels' `assert_close`) -/
  | relMax (maxtol rmstol : ℚ)
  /-- the tensor: `Σ (a - b)² ≤ δ · Σ (a² + b²)`, `calc_diff(a, b) ≤ δ` (DeepGEMM's `calc_diff`) -/
  | calcDiff (δ : ℚ)
  /-- each element: `|a - b| ≤ tol · |s| + floor`, `s` the entry's `scale` there, a magnitude the inputs
  give (a GEMM's `|A| |B|`: Higham §3.5, reference BLAS's `dblat3`) -/
  | scaled (tol floor : ℚ)
  /-- an intermediate result no test checks, a later kernel's input: each element the spec's, as
  without a tolerance (its error no criterion of its own: Part B's bound, that kernel's input error) -/
  | intermediate
  /-- each element to the tolerance `choices` give the float format it is stored in (its pointer's element
  type), one compared element by element (`allclose`, `scaled`, `intermediate`); a format of no choice, the
  spec's: a spec whose instances store an output in several formats, each compared as its tests compare that
  format (FA-3's `FlashAttnFwdCombine`, its `Element` float, bf16 or fp16) -/
  | byFormat (choices : List (Numerics.FloatFormat × Tolerance))

/-- An element-wise tolerance an equal element meets: `allclose` and `scaled` of parameters not negative,
`intermediate`; none other (a choice of `byFormat`). -/
def Tolerance.elementMetByEqual : Tolerance → Bool
  | .allclose atol rtol => decide (0 ≤ atol) && decide (0 ≤ rtol)
  | .scaled tol floor => decide (0 ≤ tol) && decide (0 ≤ floor)
  | .intermediate => true
  | _ => false

/-- A tolerance equal elements meet (`Tolerance.holds_of_same`): its parameters not negative; of `byFormat`,
each choice an element-wise one equal elements meet. -/
def Tolerance.MetByEqual : Tolerance → Bool
  | .relMax maxtol rmstol => decide (0 ≤ maxtol) && decide (0 ≤ rmstol)
  | .calcDiff δ => decide (0 ≤ δ)
  | .byFormat choices => choices.all fun choice => choice.2.elementMetByEqual
  | t => t.elementMetByEqual

/-- Where a tensor of the spec is: element `[i, j, …]` of `tensor` is element `f_layout i j …` of
`var i j …` (a source variable, or an element of an array of pointers such as `ptr_A[g]`); without
`f_layout`, `var` is the value itself (a scalar argument). A spec writes `f_layout` as `layout :=`.
An output may be stored only to a `tolerance`, as the kernel's tests check it. -/
structure TensorLayout (T : Type) where
  {α : Type}
  {shape : Shape}
  /-- the type of the entries in the spec, found from `α` when the entry is written -/
  [hasSpecEntryType : HasSpecEntryType α]
  tensor : T → shape.Tensor α
  var : shape.Tensor Layout.Expr
  f_layout : Option (shape.Tensor Layout.Expr)
  tolerance : Option Tolerance := none
  /-- the box of the tensor map at `var` (a TMA copy's), in elements, dimension 0 first -/
  box : Option (List Layout.Expr) := none
  /-- that map's swizzle, in bytes (0 for none) -/
  swizzle : Option Layout.Expr := none
  /-- that map's extents, in elements, dimension 0 first: a copy skips the box's elements past them -/
  extent : Option (List Layout.Expr) := none
  /-- the magnitude a `scaled` tolerance takes at each element -/
  scale : Option (T → shape.Tensor α) := none
  /-- a workspace's cells (`{ workspace := … }`): the kernel's own, read and written, no part of the
  math; no value at exit (an output's place the frame skips, its `tensor` unused) -/
  workspace : Bool := false
  /-- the tensor `var` names where it is one variable of the source (`var := mdQaccum`): its buffer,
  the memory its shape and strides span where the binding gives them (`TensorLayout.BufferCell`) -/
  buffer : Option String := none
  /-- the memory the host allocates for a tensor at a pointer (`allocated := n`, a raw pointer's
  `torch::empty`): that pointer and its count of elements, its buffer (`TensorLayout.BufferCell`) -/
  allocated : Option (Layout.Expr × Layout.Expr) := none

/-- A tensor's layout, its shape read off the type of `tensor`. -/
def TensorLayout.of {T τ α exprs : Type} [shapeOf : HasShape τ α exprs] [HasSpecEntryType α]
    (tensor : T → τ) (var : exprs) (f_layout : Option exprs) (scale : Option (T → τ) := none) :
    TensorLayout T :=
  ⟨fun values => cast shapeOf.eq (tensor values), cast shapeOf.exprsEq var,
    f_layout.map (cast shapeOf.exprsEq), none, none, none, none,
    scale.map fun s values => cast shapeOf.eq (s values), false, none, none⟩

/-- `view` of the tensor named `name` (`TensorLayout.buffer`). -/
def TensorLayout.withBuffer {T : Type} (view : TensorLayout T) (name : String) : TensorLayout T :=
  { view with buffer := some name }

/-- `view` of the memory the host allocates at `base`, `count` elements (`TensorLayout.allocated`). -/
def TensorLayout.withAllocation {T : Type} (view : TensorLayout T) (base count : Layout.Expr) : TensorLayout T :=
  { view with allocated := some (base, count) }

/-- `view`, stored to `tolerance`. -/
def TensorLayout.withTolerance {T : Type} (view : TensorLayout T) (tolerance : Tolerance) :
    TensorLayout T :=
  { view with tolerance := some tolerance }

/-- `view`, its tensor map copying `box` swizzled by `swizzle` bytes, of extents `extent` where given. -/
def TensorLayout.withBox {T : Type} (view : TensorLayout T) (box : List Layout.Expr) (swizzle : Layout.Expr)
    (extent : Option (List Layout.Expr) := none) : TensorLayout T :=
  { view with box := some box, swizzle := some swizzle, extent }

/-- A launch's values, as its outputs' entries see them: the state at the launch (`old(state)`), the
inputs, the state after it and the outputs. -/
structure Outcome (State In Out : Type) where
  oldState : State
  input : In
  state : State
  output : Out

/-- Where a kernel keeps the tensors of its spec: the ones it reads, of the state before the launch
and the inputs, and the ones it writes, of the state after the launch and the outputs (each seeing
the launch's arguments too, for a tolerance's scale). -/
structure Layout (State In Out : Type) where
  inputs : List (TensorLayout (State × In)) := []
  outputs : List (TensorLayout (Outcome State In Out)) := []

/-- `{ tensor := input.X[i, j]  var := X_ptr  layout := i * X_stride + j }`: a tensor of the state
(`state`), the inputs (`input`) or the outputs (`output`), with its indices named for `layout`. -/
syntax "{ " &"tensor" " := " term:max ppLine &"var" " := " term:max ppLine &"layout" " := " term
  " }" : term

/-- `{ tensor := input.eps  var := eps }`: a scalar argument, the variable itself. -/
syntax "{ " &"tensor" " := " term:max ppLine &"var" " := " term:max " }" : term

/-- `{ tensor := output.Y[i, j]  tolerance := (1e-5, 1.6e-2)  var := Y_ptr  layout := … }`: an
output stored to a tolerance, `(atol, rtol)` for `.allclose atol rtol`, or a `Tolerance`
(`(.calcDiff 1e-5)`). -/
syntax "{ " &"tensor" " := " term:max ppLine &"tolerance" " := " term:max ppLine
  &"var" " := " term:max ppLine &"layout" " := " term " }" : term

/-- `{ tensor := input.a[m, k]  var := tensor_map_a  box := (64, BLOCK_M)  extent := (shape_k, shape_m)
swizzle := 128  layout := … }`: a tensor the kernel moves by TMA, the box its tensor map copies, the
map's extents and its swizzle. -/
syntax "{ " &"tensor" " := " term:max ppLine &"var" " := " term:max ppLine
  &"box" " := " "(" term,* ")" ppLine &"extent" " := " "(" term,* ")" ppLine &"swizzle" " := " term:max ppLine
  &"layout" " := " term " }" : term

/-- `{ tensor := output.d[s, m, n]  tolerance := (.calcDiff 1e-8)  var := tensor_map_d  box := (32, BLOCK_M)
extent := (N, M)  swizzle := 128  layout := … }`: an output the kernel stores by TMA, to a tolerance, the box its
tensor map copies, the map's extents and its swizzle. -/
syntax "{ " &"tensor" " := " term:max ppLine &"tolerance" " := " term:max ppLine &"var" " := " term:max ppLine
  &"box" " := " "(" term,* ")" ppLine &"extent" " := " "(" term,* ")" ppLine &"swizzle" " := " term:max ppLine
  &"layout" " := " term " }" : term

/-- `{ tensor := input.a[m, k]  var := tensor_map_a  box := (64, BLOCK_M)  swizzle := 128  layout := … }`:
a tensor the kernel moves by TMA, its map's extents not given. -/
syntax "{ " &"tensor" " := " term:max ppLine &"var" " := " term:max ppLine
  &"box" " := " "(" term,* ")" ppLine &"swizzle" " := " term:max ppLine &"layout" " := " term " }" : term

/-- `{ tensor := state[b, i, h, d]  var := dq_accum_ptr  allocated := n  layout := … }`: a tensor at a
raw pointer the host allocates `n` elements for (`torch::empty`): its buffer, padding past its view
(`TensorLayout.allocated`). -/
syntax "{ " &"tensor" " := " term:max ppLine &"var" " := " term:max ppLine &"allocated" " := " term:max ppLine
  &"layout" " := " term " }" : term

/-- `{ tensor := output.D[b, h, i]  tolerance := …  var := dsoftmax_sum  allocated := n  layout := … }`: an
output stored to a tolerance at a raw pointer the host allocates `n` elements for. -/
syntax "{ " &"tensor" " := " term:max ppLine &"tolerance" " := " term:max ppLine
  &"var" " := " term:max ppLine &"allocated" " := " term:max ppLine &"layout" " := " term " }" : term

/-- `{ tensor := output.Y[g, i]  tolerance := (…, …)  var := q[g * 4 + i] * s[g] }`: an output
stored to a tolerance, its value an expression of the source's (codes times their scale). -/
syntax "{ " &"tensor" " := " term:max ppLine &"tolerance" " := " term:max ppLine
  &"var" " := " term:max " }" : term

/-- `{ tensor := state[g, m, n]  tolerance := (.scaled tol floor)  scale := (|old(state)| + …)[g, m, n]
var := D_ptr  layout := … }`: an output stored to a `scaled` tolerance, its magnitudes `scale` (a tensor
of the launch's arguments, indexed as `tensor`). -/
syntax "{ " &"tensor" " := " term:max ppLine &"tolerance" " := " term:max ppLine
  &"scale" " := " term:max ppLine &"var" " := " term:max ppLine &"layout" " := " term " }" : term

/-- `{ tensor := state[s, b, i, h, d]  tolerance := (.scaled tol floor)  scale := (…)[s, b, i, h, d]  var := dq_accum_ptr
allocated := n  layout := … }`: an output stored to a `scaled` tolerance at a raw pointer the host allocates `n`
elements for (FA2's `dq_accum`). -/
syntax "{ " &"tensor" " := " term:max ppLine &"tolerance" " := " term:max ppLine
  &"scale" " := " term:max ppLine &"var" " := " term:max ppLine &"allocated" " := " term:max ppLine
  &"layout" " := " term " }" : term

/-- `{ tensor := state.dk[b, j, g, d]  tolerance := (.scaled tol floor)  scale := (…)[b, j, g, d]  var := tma_store_dK
box := (64, 128, 1, 1)  swizzle := 128  layout := … }`: an output a TMA store writes, stored to a `scaled` tolerance. -/
syntax "{ " &"tensor" " := " term:max ppLine &"tolerance" " := " term:max ppLine
  &"scale" " := " term:max ppLine &"var" " := " term:max ppLine
  &"box" " := " "(" term,* ")" ppLine &"swizzle" " := " term:max ppLine &"layout" " := " term " }" : term

/-- `{ tensor := output.d[s, m, n]  tolerance := (.scaled tol floor)  scale := (…)[s, m, n]  var := tensor_map_d
box := (…, …)  extent := (…, …)  swizzle := …  layout := … }`: a TMA output with an explicit extent,
stored to a `scaled` tolerance. -/
syntax "{ " &"tensor" " := " term:max ppLine &"tolerance" " := " term:max ppLine
  &"scale" " := " term:max ppLine &"var" " := " term:max ppLine
  &"box" " := " "(" term,* ")" ppLine &"extent" " := " "(" term,* ")" ppLine
  &"swizzle" " := " term:max ppLine &"layout" " := " term " }" : term

/-- `old(e)`: `e` at the launch, its `state` the state then; in an output's entry (`scale := …`). -/
syntax:max "old(" term ")" : term

open Lean Elab Term Meta in
/-- `layout_roots% values x`: `x` with the names an entry's expressions use bound to the parts of
`values`: an input's (`State × In`) `state` and `input` (`output` the inputs too, no input naming it),
an output's (`Outcome`) the state after the launch, the inputs and the outputs. -/
elab "layout_roots% " values:ident x:term : term <= expectedType => do
  let valuesType ← whnfR (← instantiateMVars (← inferType (← elabTerm values none)))
  tryPostponeIfMVar valuesType
  let stx ← if valuesType.isAppOf ``Outcome then
      `(let $(mkIdent `state) := Outcome.state $values; let $(mkIdent `input) := Outcome.input $values;
        let $(mkIdent `output) := Outcome.output $values; $x)
    else
      `(let $(mkIdent `state) := Prod.fst $values; let $(mkIdent `input) := Prod.snd $values;
        let $(mkIdent `output) := Prod.snd $values; $x)
  -- `x` elaborated on its own, its parts waiting for each other (`input.w.map fun ws => …`) where
  -- this runs late, when nothing may wait
  withReader (fun ctx => { ctx with mayPostpone := true }) <| withSynthesize <| elabTerm stx expectedType

open Lean in
macro_rules
  | `(old($e)) => `(let $(mkIdent `state) := Outcome.oldState $(mkIdent `layoutValues); $e)

macro_rules
  | `({ tensor := $x var := $v allocated := $n layout := $l }) =>
    `(TensorLayout.withAllocation { tensor := $x var := $v layout := $l } ($v : Layout.Expr) ($n : Layout.Expr))
  | `({ tensor := $x tolerance := $t var := $v allocated := $n layout := $l }) =>
    `(TensorLayout.withAllocation { tensor := $x tolerance := $t var := $v layout := $l } ($v : Layout.Expr)
        ($n : Layout.Expr))
  | `({ tensor := $x tolerance := $t scale := $sc var := $v allocated := $n layout := $l }) =>
    `(TensorLayout.withAllocation { tensor := $x tolerance := $t scale := $sc var := $v layout := $l }
        ($v : Layout.Expr) ($n : Layout.Expr))
  | `({ tensor := $x var := $v box := ($bs,*) extent := ($es,*) swizzle := $sw layout := $l }) =>
    `(TensorLayout.withBox { tensor := $x var := $v layout := $l } [$bs,*] $sw (some [$es,*]))
  | `({ tensor := $x var := $v box := ($bs,*) swizzle := $sw layout := $l }) =>
    `(TensorLayout.withBox { tensor := $x var := $v layout := $l } [$bs,*] $sw)
  | `({ tensor := $x tolerance := $t scale := $sc var := $v box := ($bs,*) swizzle := $sw layout := $l }) =>
    `(TensorLayout.withBox { tensor := $x tolerance := $t scale := $sc var := $v layout := $l } [$bs,*] $sw)
  | `({ tensor := $x tolerance := $t scale := $sc var := $v box := ($bs,*) extent := ($es,*) swizzle := $sw layout := $l }) =>
    `(TensorLayout.withBox { tensor := $x tolerance := $t scale := $sc var := $v layout := $l } [$bs,*] $sw
        (some [$es,*]))
  | `({ tensor := $x tolerance := $t var := $v box := ($bs,*) extent := ($es,*) swizzle := $sw layout := $l }) =>
    `(TensorLayout.withBox (TensorLayout.withTolerance { tensor := $x var := $v layout := $l } $t) [$bs,*] $sw
        (some [$es,*]))
  | `({ tensor := $x tolerance := ($atol, $rtol) var := $v layout := $l }) =>
    `(TensorLayout.withTolerance { tensor := $x var := $v layout := $l } (.allclose $atol $rtol))
  | `({ tensor := $x tolerance := ($atol, $rtol) var := $v }) =>
    `(TensorLayout.withTolerance { tensor := $x var := $v } (.allclose $atol $rtol))
  | `({ tensor := $x tolerance := $t var := $v layout := $l }) =>
    `(TensorLayout.withTolerance { tensor := $x var := $v layout := $l } $t)
  | `({ tensor := $x tolerance := $t var := $v }) =>
    `(TensorLayout.withTolerance { tensor := $x var := $v } $t)

open Lean in
macro_rules
  | `({ tensor := $x[$i, $js,*] tolerance := $t scale := $sc[$_si, $_sjs,*] var := $v layout := $l }) =>
    `(TensorLayout.withTolerance
        (TensorLayout.of
          (fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $x)
          (by exact fun $i $js* => $v) (by exact some fun $i $js* => $l)
          (some fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $sc)) $t)
  | `({ tensor := $x[$i] tolerance := $t scale := $sc[$_si] var := $v layout := $l }) =>
    `(TensorLayout.withTolerance
        (TensorLayout.of
          (fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $x)
          (by exact fun $i => $v) (by exact some fun $i => $l)
          (some fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $sc)) $t)
  | `({ tensor := $x[$i, $js,*] var := $v layout := $l }) =>
    `(TensorLayout.of
        (fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $x)
        (by exact fun $i $js* => $v) (by exact some fun $i $js* => $l))
  | `({ tensor := $x[$i] var := $v layout := $l }) =>
    `(TensorLayout.of
        (fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $x)
        (by exact fun $i => $v) (by exact some fun $i => $l))
  | `({ tensor := $x[$i, $js,*] var := $v }) =>
    `(TensorLayout.of
        (fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $x)
        (by exact fun $i $js* => $v) none)
  | `({ tensor := $x[$i] var := $v }) =>
    `(TensorLayout.of
        (fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $x)
        (by exact fun $i => $v) none)
  | `({ tensor := $x var := $v layout := $l }) =>
    `(@TensorLayout.mk _ _ .scalar _
        (fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $x)
        $v (some $l) none none none none none false none none)
  | `({ tensor := $x var := $v }) =>
    `(@TensorLayout.mk _ _ .scalar _
        (fun $(mkIdent `layoutValues) => layout_roots% $(mkIdent `layoutValues) $x)
        $v none none none none none none false none none)

/-- The three extents of a grid, `x` the first. -/
def Layout.Expr.ofExtents (x y z : Layout.Expr) : Fin 3 → Layout.Expr
  | 0 => x
  | 1 => y
  | 2 => z

/-- `{ grid := (n_rows, 1, 1) }`: the grid the host launches the kernel with, as the source computes
it from the kernel's arguments (`grid = (n_rows,)`): `gridDim.x == n_rows`, `gridDim.y == 1`,
`gridDim.z == 1`. -/
syntax (name := gridEntry) "{ " &"grid" " := " "(" term ", " term ", " term ")" " }" : term

macro_rules (kind := gridEntry)
  | `({ grid := ($x, $y, $z) }) =>
    `(@TensorLayout.mk _ Bool (.dim 3 fun _ => .scalar) _ (fun _ _ => true)
        (Layout.Expr.ofExtents (Layout.Expr.eq (Layout.Expr.var "gridDim.x") $x)
          (Layout.Expr.eq (Layout.Expr.var "gridDim.y") $y)
          (Layout.Expr.eq (Layout.Expr.var "gridDim.z") $z)) none none none none none none false none none)

/-- `{ block := (128, 1, 1) }`: the extent of the CTAs the host launches the kernel with, as the source
computes it (`kernel<<<grid, Kernel_traits::kNThreads>>>`): `blockDim.x == 128`, `blockDim.y == 1`,
`blockDim.z == 1`. A kernel whose PTX fixes it (`.reqntid`) needs none. -/
syntax (name := blockEntry) "{ " &"block" " := " "(" term ", " term ", " term ")" " }" : term

macro_rules (kind := blockEntry)
  | `({ block := ($x, $y, $z) }) =>
    `(@TensorLayout.mk _ Bool (.dim 3 fun _ => .scalar) _ (fun _ _ => true)
        (Layout.Expr.ofExtents (Layout.Expr.eq (Layout.Expr.var "blockDim.x") $x)
          (Layout.Expr.eq (Layout.Expr.var "blockDim.y") $y)
          (Layout.Expr.eq (Layout.Expr.var "blockDim.z") $z)) none none none none none none false none none)

/-- `{ cluster := (1, 2, 1) }`: the extent in CTAs of the clusters the host launches the kernel with, as the source
computes it (CuTe DSL's `.launch(…, cluster=(*self.cluster_shape_mn, 1))`, CUDA's `cudaLaunchAttributeClusterDimension`):
`clusterDim.x == 1`, `clusterDim.y == 2`, `clusterDim.z == 1` (`%cluster_nctaid`). A kernel whose PTX fixes it
(`.reqnctapercluster`) needs none; with neither, clusters of one CTA. -/
syntax (name := clusterEntry) "{ " &"cluster" " := " "(" term ", " term ", " term ")" " }" : term

macro_rules (kind := clusterEntry)
  | `({ cluster := ($x, $y, $z) }) =>
    `(@TensorLayout.mk _ Bool (.dim 3 fun _ => .scalar) _ (fun _ _ => true)
        (Layout.Expr.ofExtents (Layout.Expr.eq (Layout.Expr.var "clusterDim.x") $x)
          (Layout.Expr.eq (Layout.Expr.var "clusterDim.y") $y)
          (Layout.Expr.eq (Layout.Expr.var "clusterDim.z") $z)) none none none none none none false none none)

/-- `{ tmap := tensor_map_kv_scales  box := (BLOCK_KV, 1)  extent := (n, 1)  swizzle := 0 }`: a tensor map the host
builds for the kernel's TMA copies, its box and extents in elements (dimension 0 first) and its swizzle in bytes
(`make_tma_2d_desc`), stated on its own where no one view owns it (a view of two maps: DeepGEMM's MQA logits' `kv`, its
fp8 codes times each key's scale; the user, 2026-11-17): a view of no element (`none`, `absent`: nothing of memory said
of it), its map laid as the host builds it (`MapLaid`), its elements' type the binding's. -/
syntax (name := tmapEntry) "{ " &"tmap" " := " term:max ppLine &"box" " := " "(" term,* ")" ppLine
  &"extent" " := " "(" term,* ")" ppLine &"swizzle" " := " term:max " }" : term

macro_rules (kind := tmapEntry)
  | `({ tmap := $m box := ($bs,*) extent := ($es,*) swizzle := $sw }) =>
    `(@TensorLayout.mk _ (Option Bool) .scalar _ (fun _ => (none : Option Bool)) ($m : Layout.Expr) none none
        (some [$bs,*]) (some ($sw : Layout.Expr)) (some [$es,*]) none false none none)

/-- `{ tmap := tensor_map_kv  box := (D, BLOCK_KV, 1)  swizzle := D }`: a tensor map stated on its own, its extents not
given (a size the host has and the kernel does not: DeepGEMM's paged MQA logits' KV cache's number of blocks). -/
syntax (name := tmapBoxEntry) "{ " &"tmap" " := " term:max ppLine &"box" " := " "(" term,* ")" ppLine
  &"swizzle" " := " term:max " }" : term

macro_rules (kind := tmapBoxEntry)
  | `({ tmap := $m box := ($bs,*) swizzle := $sw }) =>
    `(@TensorLayout.mk _ (Option Bool) .scalar _ (fun _ => (none : Option Bool)) ($m : Layout.Expr) none none
        (some [$bs,*]) (some ($sw : Layout.Expr)) none none false none none)

/-- `{ holds := n_cols ≤ BLOCK_SIZE }`: a condition of the source the host makes hold when it
launches the kernel (a block size it picks from the sizes, `triton.next_power_of_2(n_cols)`). -/
syntax (name := holdsEntry) "{ " &"holds" " := " term " }" : term

macro_rules (kind := holdsEntry)
  | `({ holds := $c }) =>
    `(@TensorLayout.mk _ Bool .scalar _ (fun _ => true) ($c : Layout.Expr) none none none none none none false none none)

/-- `{ holds := ∀ j : Fin Skv, 0 ≤ kv_scales[(j : Layout.Expr)] }`: a condition of the source the
host makes hold for every index below a size of the spec (the scales its quantizer writes are
powers of 2). -/
macro_rules (kind := holdsEntry)
  | `({ holds := ∀ $j:ident : Fin $n, $c }) =>
    `(@TensorLayout.mk _ Bool (.dim $n fun _ => .scalar) _ (fun _ _ => true)
        (fun ($j : Fin $n) => ($c : Layout.Expr)) none none none none none none false none none)

/-- `{ holds := ∀ b b' : Fin B, c }`: a condition of the source the host makes hold for every pair of indices below
a size of the spec, a Bool tensor of shape `[n, n]` `true` everywhere (the one-index `holds` with one more dimension;
user 2026-11-14): FA3 FwdCombine's `varlen_batch_idx_ptr` one to one, the batches' permutation
`prepare_varlen_num_blocks` sorts (`flash_prepare_scheduler.cu:171`, `:179`, `:203`). -/
macro_rules (kind := holdsEntry)
  | `({ holds := ∀ $j:ident $k:ident : Fin $n, $c }) =>
    `(@TensorLayout.mk _ Bool (.dim $n fun _ => .dim $n fun _ => .scalar) _ (fun _ _ _ => true)
        (fun ($j : Fin $n) ($k : Fin $n) => ($c : Layout.Expr)) none none none none none none false none none)

/-- `{ workspace := scheduler.tile_count_semaphore[0] }`: a cell of the kernel's workspace, which the
kernel reads and writes and which is no part of the math (FA-3's tile counter, CUTLASS's semaphores):
an output's place without a value, the frame skipping it. A condition it needs at launch is a `holds`
(`{ holds := scheduler.tile_count_semaphore[0] = 0 }`). -/
syntax (name := workspaceEntry) "{ " &"workspace" " := " term " }" : term

macro_rules (kind := workspaceEntry)
  | `({ workspace := $p[$i] }) =>
    `(@TensorLayout.mk _ Bool .scalar _ (fun _ => true) ($p : Layout.Expr) (some ($i : Layout.Expr))
        none none none none none true none none)

/-- `{ workspace := ∀ i : Fin n, dq_semaphore[(i : Layout.Expr)] }`: `n` cells of the workspace, one
for every index below a size of the spec. -/
macro_rules (kind := workspaceEntry)
  | `({ workspace := ∀ $j:ident : Fin $n, $p[$i] }) =>
    `(@TensorLayout.mk _ Bool (.dim $n fun _ => .scalar) _ (fun _ _ => true)
        (fun ($j : Fin $n) => ($p : Layout.Expr)) (some fun ($j : Fin $n) => ($i : Layout.Expr))
        none none none none none true none none)

/-- `trigger x`: `x`, the trigger of the `∀`s of a spec's conditions that read it (Verus' `#[trigger]`): an
element of a spec's tensor at the indices of a `∀` (`trigger input.block_table[b, q]`). Each `∀` of `pre`
reading that tensor's element at its indices is stated whole in a query (its law), the solver taking it
where the query reads the element (`Check.Statement.triggers`). -/
def trigger {α : Sort _} (x : α) : α := x

/-- `as(fused_kv_cache, e4m3)`: a pointer read as another element type (`Layout.Expr.as`), one of
`Layout.ElemType`'s (`e4m3`, `bf16`, `f32`, `u8`, `u32`, `i32`). -/
syntax:max "as(" term ", " ident ")" : term

open Lean in
macro_rules
  | `(as($p, $t)) =>
    `(Layout.Expr.as $(mkIdentFrom t (`Spec.Layout.ElemType ++ t.getId)) ($p : Layout.Expr))

/-- `with (X_ptr, X_stride, params) layout`: a layout over the source variables of these names, and
of the fields of these (`params.q_row_stride`). -/
syntax:lead "with" " (" ident,* ")" ppLine term : term

open Lean in
mutual
/-- The names in `roots` in `stx` as source variables, except in `tensor := …` (which names the
spec's tensor); an `if` as `Layout.Expr.ite`, whose branches may be conditions too
(`if NTokens then 1 else M_BLOCKS = cdiv(M, BLOCK_M)`). -/
meta partial def Layout.sourceVars (roots : Array Name) (stx : Syntax) : MacroM Syntax := do
  -- a source variable's tensor (`var := mdQaccum`): its buffer (`TensorLayout.buffer`)
  let withBuffer (v : TSyntax `term) (entry : TSyntax `term) : MacroM Syntax :=
    if v.raw.isIdent && roots.contains v.raw.getId.getRoot then
      `(TensorLayout.withBuffer $entry $(quote (v.raw.getId.toString (escape := false))))
    else pure entry
  match stx with
  | `({ tensor := $x var := $v layout := $l }) => do
    withBuffer v (← `({ tensor := $x var := $(⟨← sourceVars roots v⟩) layout := $(⟨← sourceVars roots l⟩) }))
  | `({ tensor := $x var := $v }) => `({ tensor := $x var := $(⟨← sourceVars roots v⟩) })
  | `({ tensor := $x var := $v allocated := $n layout := $l }) =>
    `({ tensor := $x var := $(⟨← sourceVars roots v⟩) allocated := $(⟨← sourceVars roots n⟩)
        layout := $(⟨← sourceVars roots l⟩) })
  | `({ tensor := $x tolerance := $t var := $v allocated := $n layout := $l }) =>
    `({ tensor := $x tolerance := $t var := $(⟨← sourceVars roots v⟩) allocated := $(⟨← sourceVars roots n⟩)
        layout := $(⟨← sourceVars roots l⟩) })
  | `({ tensor := $x tolerance := $t scale := $sc var := $v allocated := $n layout := $l }) =>
    `({ tensor := $x tolerance := $t scale := $sc var := $(⟨← sourceVars roots v⟩)
        allocated := $(⟨← sourceVars roots n⟩) layout := $(⟨← sourceVars roots l⟩) })
  | `({ tensor := $x var := $v box := ($bs,*) extent := ($es,*) swizzle := $sw layout := $l }) => do
    let bs ← bs.getElems.mapM fun b => do return (⟨← sourceVars roots b⟩ : TSyntax `term)
    let es ← es.getElems.mapM fun e => do return (⟨← sourceVars roots e⟩ : TSyntax `term)
    `({ tensor := $x var := $(⟨← sourceVars roots v⟩) box := ($bs,*) extent := ($es,*) swizzle := $(⟨← sourceVars roots sw⟩)
        layout := $(⟨← sourceVars roots l⟩) })
  | `({ tensor := $x var := $v box := ($bs,*) swizzle := $sw layout := $l }) => do
    let bs ← bs.getElems.mapM fun b => do return (⟨← sourceVars roots b⟩ : TSyntax `term)
    `({ tensor := $x var := $(⟨← sourceVars roots v⟩) box := ($bs,*) swizzle := $(⟨← sourceVars roots sw⟩)
        layout := $(⟨← sourceVars roots l⟩) })
  | `({ tensor := $x tolerance := $t var := $v box := ($bs,*) extent := ($es,*) swizzle := $sw layout := $l }) => do
    let bs ← bs.getElems.mapM fun b => do return (⟨← sourceVars roots b⟩ : TSyntax `term)
    let es ← es.getElems.mapM fun e => do return (⟨← sourceVars roots e⟩ : TSyntax `term)
    withBuffer v (← `({ tensor := $x tolerance := $t var := $(⟨← sourceVars roots v⟩) box := ($bs,*) extent := ($es,*)
        swizzle := $(⟨← sourceVars roots sw⟩) layout := $(⟨← sourceVars roots l⟩) }))
  | `({ tensor := $x tolerance := $t scale := $sc var := $v box := ($bs,*) swizzle := $sw layout := $l }) => do
    let bs ← bs.getElems.mapM fun b => do return (⟨← sourceVars roots b⟩ : TSyntax `term)
    withBuffer v (← `({ tensor := $x tolerance := $t scale := $sc var := $(⟨← sourceVars roots v⟩) box := ($bs,*)
        swizzle := $(⟨← sourceVars roots sw⟩) layout := $(⟨← sourceVars roots l⟩) }))
  | `({ tensor := $x tolerance := $t scale := $sc var := $v box := ($bs,*) extent := ($es,*) swizzle := $sw layout := $l }) => do
    let bs ← bs.getElems.mapM fun b => do return (⟨← sourceVars roots b⟩ : TSyntax `term)
    let es ← es.getElems.mapM fun e => do return (⟨← sourceVars roots e⟩ : TSyntax `term)
    withBuffer v (← `({ tensor := $x tolerance := $t scale := $sc var := $(⟨← sourceVars roots v⟩) box := ($bs,*) extent := ($es,*)
        swizzle := $(⟨← sourceVars roots sw⟩) layout := $(⟨← sourceVars roots l⟩) }))
  | `({ tensor := $x tolerance := $t var := $v layout := $l }) => do
    withBuffer v (← `({ tensor := $x tolerance := $t var := $(⟨← sourceVars roots v⟩)
        layout := $(⟨← sourceVars roots l⟩) }))
  | `({ tensor := $x tolerance := $t scale := $sc var := $v layout := $l }) => do
    withBuffer v (← `({ tensor := $x tolerance := $t scale := $sc var := $(⟨← sourceVars roots v⟩)
        layout := $(⟨← sourceVars roots l⟩) }))
  | `({ tensor := $x tolerance := $t var := $v }) =>
    `({ tensor := $x tolerance := $t var := $(⟨← sourceVars roots v⟩) })
  | `({ tmap := $m box := ($bs,*) extent := ($es,*) swizzle := $sw }) => do
    let bs ← bs.getElems.mapM fun b => do return (⟨← sourceVars roots b⟩ : TSyntax `term)
    let es ← es.getElems.mapM fun e => do return (⟨← sourceVars roots e⟩ : TSyntax `term)
    `({ tmap := $(⟨← sourceVars roots m⟩) box := ($bs,*) extent := ($es,*) swizzle := $(⟨← sourceVars roots sw⟩) })
  | `({ tmap := $m box := ($bs,*) swizzle := $sw }) => do
    let bs ← bs.getElems.mapM fun b => do return (⟨← sourceVars roots b⟩ : TSyntax `term)
    `({ tmap := $(⟨← sourceVars roots m⟩) box := ($bs,*) swizzle := $(⟨← sourceVars roots sw⟩) })
  | `({ holds := ∀ $j:ident : Fin $n, $c }) =>
    `({ holds := ∀ $j:ident : Fin $n, $(⟨← sourceCond roots c⟩) })
  | `({ holds := $c }) => `({ holds := $(⟨← sourceCond roots c⟩) })
  | `(if $c then $a else $b) =>
    `((Layout.Expr.ite $(⟨← sourceCond roots c⟩) $(⟨← sourceCond roots a⟩)
        $(⟨← sourceCond roots b⟩) : Layout.Expr))
  | _ =>
    if stx.isIdent && roots.contains stx.getId.getRoot then
      return (← `((Layout.Expr.var $(quote (stx.getId.toString (escape := false)))))).raw
    match stx with
    | .node info kind args =>
      -- the field of a projection (`state.1.lse`) is no source variable
      if kind == ``Lean.Parser.Term.proj then
        return .node info kind (args.set! 0 (← sourceVars roots args[0]!))
      return .node info kind (← args.mapM (sourceVars roots))
    | _ => return stx

/-- The condition of an `if` in a layout as an `Expr`: comparisons and `∧`, `∨`, `¬` of them, or an
expression, true when nonzero. -/
meta partial def Layout.sourceCond (roots : Array Name) (stx : Syntax) : MacroM Syntax := do
  let e (x : Syntax) : MacroM (TSyntax `term) := return ⟨← sourceVars roots x⟩
  let c (x : Syntax) : MacroM (TSyntax `term) := return ⟨← sourceCond roots x⟩
  match stx with
  | `(($x)) => sourceCond roots x
  | `($x < $y) => `(Layout.Expr.lt $(← e x) $(← e y))
  | `($x > $y) => `(Layout.Expr.lt $(← e y) $(← e x))
  | `($x ≤ $y) => `(Layout.Expr.le $(← e x) $(← e y))
  | `($x ≥ $y) => `(Layout.Expr.le $(← e y) $(← e x))
  | `($x = $y) => `(Layout.Expr.eq $(← e x) $(← e y))
  | `($x ≠ $y) => `(Layout.Expr.ne $(← e x) $(← e y))
  | `($x ∧ $y) => `(Layout.Expr.and $(← c x) $(← c y))
  | `($x ∨ $y) => `(Layout.Expr.or $(← c x) $(← c y))
  | `(¬ $x) => `(Layout.Expr.not $(← c x))
  | _ => sourceVars roots stx
end

open Lean in
macro_rules
  | `(with ($xs,*) $body) => do
    let body ← Layout.sourceVars (xs.getElems.map (·.getId)) body.raw
    `(some $(⟨body⟩))

end Spec
