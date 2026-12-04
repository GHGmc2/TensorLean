module

public import Spec.Lowering.LoweredSpec
public import PtxSem.Semantics.Float

@[expose] public section

/-!
# MemSpec

What a kernel's proof assumes of a launch `L` and the memory at launch `M₀` (`pre`), and what it must
establish of the memory at exit `M₁` (`post`, `frame`), from its spec lowered onto PTX memory
(`LoweredSpec`):

```
S.pre L M₀ → Safe K L M₀ ∧ Terminates K L M₀ ∧ S.post L M₀ (M_sym K L M₀) ∧ S.frame L M₀ (M_sym K L M₀)
```

`M_sym` is the memory symbolic execution composes from the kernel's writes (`CellFnMem`), every
finished run's memory where the kernel is safe; `Safe` (no undefined behavior, no data race) and `Terminates` are of
the kernel's runs, not of memory, and are not a spec's. The spec's data stays in it: the spec of each
size, the kernel's `.param`s, the binding and the CTA's extent, so a solver encodes the obligations
from the same source the Lean proof proves them from. `MemSpec.of` is the one way to build it, its
`pre`, `post` and `frame` the lowered spec's (`pre_of`, `post_of`); `lowspecgen` (`specs/`) builds
each PTX entry's, `memSpec` beside its `lowered`, the spec's sizes a structure (`Sizes`), the CTA's
extent the kernel's `.reqntid` or else the layout's `block`, the cluster's its `.reqnctapercluster` or else the layout's
`cluster` (one CTA where neither), the host's launch.
-/

namespace Spec.Lowering
open PtxSem.Semantics Frontend

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

/-- The views of a spec's state among its layout's inputs and outputs, by their places (conditions
counted): an input and an output both of the state may share cells (one tensor updated in place).
`lowspecgen` reads them off the spec: a view whose tensor is a term of its `state` alone. -/
structure StateViews where
  inputs : List ℕ := []
  outputs : List ℕ := []

/-- A kernel's proof obligations, from its spec lowered onto PTX memory. -/
structure MemSpec (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] where
  /-- the spec's sizes (FlashAttention-2's batch, heads, head dimension and sequence lengths) -/
  Sizes : Type
  State : Sizes → Type
  In    : Sizes → Type
  Out   : Sizes → Type
  /-- the spec, of each size -/
  spec    : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)
  /-- the kernel's `.param` declarations -/
  params  : List Param
  /-- where the source's variables are in PTX -/
  binding : Binding
  /-- the CTA's extent the proof covers: the kernel's `.reqntid`, or the one the host launches (the
  layout's `block`) -/
  block   : Dim3
  /-- the cluster's extent in CTAs the proof covers: the kernel's `.reqnctapercluster`, or the one the host launches (the
  layout's `cluster`), else one CTA -/
  cluster : Dim3 := ⟨1, 1, 1⟩
  /-- the values the compiled entry is specialized on: each source variable's (a pointer's address) a
  multiple of its number (Triton's `tt.divisibility`, which its launcher checks before it picks the
  entry) -/
  divisibleBy : List (String × ℕ)
  /-- the views of the spec's state, which `OutputsApart` lets share cells -/
  stateViews : StateViews
  /-- what a launch assumes: CTAs of `block`, the values `divisibleBy` names multiples; for some size,
  state and inputs, the spec's `Pre` and
  every input element where the layout puts it in memory at launch; for every such size, state and
  inputs, its views in the 64-bit address space, its outputs apart from the rest (`OutputsApart`), and
  its inputs within their types' ranges (`TypeRanges`), its tensor maps as the host builds them
  (`TensorMapsLaid`), the cells its views read to find their places in the address space
  (`CellsReadInMemory`), its inputs' buffers there and apart from its outputs (`BuffersPlaced`), its
  outputs' buffers there, apart from the rest and over cells of their own (`OutputBuffersPlaced`) -/
  pre   : Launch 𝕜 → Mem 𝕜 → Prop
  /-- what memory at exit holds: for every size, state and inputs memory at launch holds, every
  output element (and the state after) where the layout puts it, to its tolerance -/
  post  : Launch 𝕜 → Mem 𝕜 → CellFnMem 𝕜 → Prop
  /-- no other cell changes -/
  frame : Launch 𝕜 → Mem 𝕜 → CellFnMem 𝕜 → Prop

/-- Source variable `name`'s value at launch `L` (a pointer's address) is a multiple of `k`. -/
def DivisibleAt (binding : Binding) (params : List Param) (L : Launch 𝕜) (name : String) (k : ℕ) : Prop :=
  ∃ v z, srcVar binding params L name = some v ∧ v.toInt = some z ∧ (k : ℤ) ∣ z

/-- The specializations of `S`'s entry hold at launch `L`: each value `divisibleBy` names a multiple of its
number. -/
def MemSpec.Specialized (S : MemSpec 𝕜) (L : Launch 𝕜) : Prop :=
  ∀ d ∈ S.divisibleBy, DivisibleAt S.binding S.params L d.1 d.2

/-- Each element of a view lies in the 64-bit address space, its cell as wide as its source type:
`⟪var[i] + f_layout[i]⟫` at launch `L` from memory `M₀`. -/
def _root_.Spec.TensorLayout.InMemory {T : Type} (view : TensorLayout T) (params : List Param) (binding : Binding)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  ∀ f_layout, view.f_layout = some f_layout → ∀ (i : view.shape.Index) (p : ℤ) (target : SrcType) (w : Width),
    eval binding params L M₀ (view.var[i] + f_layout[i]) = some (.pointer p target) → target.ptxWidth = some w →
    0 ≤ p ∧ p + w.bytes ≤ 2 ^ 64

/-- The views of `spec`, its inputs and outputs, lie in the 64-bit address space, as a launch's
tensors do. -/
def ViewsInMemory {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  ∀ layout, spec.Layout = some layout →
    (∀ view ∈ layout.inputs, view.InMemory params binding L M₀) ∧
    (∀ view ∈ layout.outputs, view.InMemory params binding L M₀)

/-- Element `i` of `view` at launch `L` from memory `M₀` is the `w`-wide cell at `p`. -/
def _root_.Spec.TensorLayout.CellAt {T : Type} (view : TensorLayout T) (params : List Param) (binding : Binding)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (i : view.shape.Index) (p : ℤ) (w : Width) : Prop :=
  ∃ f_layout, view.f_layout = some f_layout ∧ ∃ target,
    eval binding params L M₀ (view.var[i] + f_layout[i]) = some (.pointer p target) ∧ target.ptxWidth = some w

/-- The shape and strides of the source's tensor `name` at launch `L`, dimension 0 first, as the binding
gives them (`name.shape[k]`, `name.stride[k]`: a CuTe tensor's, the host's own tensor); none where it
gives no shape. -/
def bufferDims (binding : Binding) (params : List Param) (L : Launch 𝕜) (name : String) : Option (List (ℤ × ℤ)) :=
  let rank := ((List.range 8).takeWhile fun k => (binding (name ++ ".shape[" ++ toString k ++ "]")).isSome).length
  if rank = 0 then none else
  (List.range rank).mapM fun k => do
    pure ((← (srcVar binding params L (name ++ ".shape[" ++ toString k ++ "]")).bind SrcValue.toInt),
      (← (srcVar binding params L (name ++ ".stride[" ++ toString k ++ "]")).bind SrcValue.toInt))

/-- The memory the host allocates for `view` at launch `L` (`TensorLayout.allocated`): its pointer, the
pointer's target and its count of elements, of the launch's arguments (no memory read). -/
def _root_.Spec.TensorLayout.allocation {T : Type} (view : TensorLayout T) (binding : Binding) (params : List Param)
    (L : Launch 𝕜) : Option (ℤ × SrcType × ℤ) := do
  let (b, n) ← view.allocated
  let .pointer base target ← eval binding params L (Mem.empty : Mem 𝕜) b | none
  let count ← (eval binding params L (Mem.empty : Mem 𝕜) n).bind SrcValue.toInt
  pure (base, target, count)

/-- Cell `p` of `w` bytes is in `view`'s buffer: of the tensor `TensorLayout.buffer` names (a shape the
binding gives), at coordinates below the tensor's shape from its pointer by its strides, in elements
of `w` bytes; or of the memory the host allocates at a pointer (`TensorLayout.allocated`), an element
below its count from the pointer. -/
def _root_.Spec.TensorLayout.BufferCell {T : Type} (view : TensorLayout T) (params : List Param) (binding : Binding)
    (L : Launch 𝕜) (p : ℤ) (w : Width) : Prop :=
  (∃ name, view.buffer = some name ∧ ∃ base target, srcVar binding params L name = some (.pointer base target) ∧
    target.ptxWidth = some w ∧ ∃ dims, bufferDims binding params L name = some dims ∧
    ∃ c : List ℤ, List.Forall₂ (fun c d => 0 ≤ c ∧ c < d.1) c dims ∧
      p = base + (List.zipWith (fun c d => c * d.2) c dims).sum * w.bytes) ∨
  (∃ base target n, view.allocation binding params L = some (base, target, n) ∧ target.ptxWidth = some w ∧
    ∃ c : ℤ, 0 ≤ c ∧ c < n ∧ p = base + c * w.bytes)

/-- Cell `p` of `w` bytes is in `view`'s buffer at coordinates `c` (`BufferCell`'s, its coordinates
named). -/
def _root_.Spec.TensorLayout.BufferCellAt {T : Type} (view : TensorLayout T) (params : List Param) (binding : Binding)
    (L : Launch 𝕜) (c : List ℤ) (p : ℤ) (w : Width) : Prop :=
  (∃ name, view.buffer = some name ∧ ∃ base target, srcVar binding params L name = some (.pointer base target) ∧
    target.ptxWidth = some w ∧ ∃ dims, bufferDims binding params L name = some dims ∧
    List.Forall₂ (fun c d => 0 ≤ c ∧ c < d.1) c dims ∧
      p = base + (List.zipWith (fun c d => c * d.2) c dims).sum * w.bytes) ∨
  (∃ base target n, view.allocation binding params L = some (base, target, n) ∧ target.ptxWidth = some w ∧
    ∃ k : ℤ, c = [k] ∧ 0 ≤ k ∧ k < n ∧ p = base + k * w.bytes)

/-- Whether `view` has a buffer at launch `L`: it names a tensor whose shape the binding gives, or the
host allocates its memory at a pointer (`TensorLayout.allocation`). -/
def _root_.Spec.TensorLayout.hasBuffer {T : Type} (view : TensorLayout T) (binding : Binding) (params : List Param)
    (L : Launch 𝕜) : Bool :=
  match view.buffer with
  | some name => (binding (name ++ ".shape[0]")).isSome && (bufferDims binding params L name).isSome
  | none => (view.allocation binding params L).isSome

/-- Element `i` of `view` as the source computes it: its place `var[i] + f_layout[i]`, or its value
`var[i]` where it has no layout. -/
def _root_.Spec.TensorLayout.expr {T : Type} (view : TensorLayout T) (i : view.shape.Index) : Layout.Expr :=
  match view.f_layout with
  | some f_layout => view.var[i] + f_layout[i]
  | none => view.var[i]

/-- The outputs of `spec` overlap nothing else of it, as a launch's tensors do (the host allocates its
outputs): an output element's cell overlaps no other output element's, no input element's but where
both views are of the state (`stateViews`, one tensor updated in place), and no cell a view's element
reads to find its place or value (`cellsRead`: a paged cache's `block_table`, a cache index, a
sequence's length). Inputs may overlap each other. -/
def OutputsApart {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (stateViews : StateViews) (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  ∀ layout, spec.Layout = some layout → ∀ (k : ℕ) (o : TensorLayout (Outcome State In Out)), layout.outputs[k]? = some o →
    ∀ (e : o.shape.Index) (p : ℤ) (w : Width), o.CellAt params binding L M₀ e p w →
      (∀ (j : ℕ) (v : TensorLayout (State × In)), layout.inputs[j]? = some v →
        ¬ (j ∈ stateViews.inputs ∧ k ∈ stateViews.outputs) → ∀ (e' : v.shape.Index) (q : ℤ) (w' : Width),
        v.CellAt params binding L M₀ e' q w' → p + w.bytes ≤ q ∨ q + w'.bytes ≤ p) ∧
      (∀ (k' : ℕ) (o' : TensorLayout (Outcome State In Out)), layout.outputs[k']? = some o' →
        ∀ (e' : o'.shape.Index) (q : ℤ) (w' : Width), o'.CellAt params binding L M₀ e' q w' →
          (k = k' → ¬ HEq e e') → p + w.bytes ≤ q ∨ q + w'.bytes ≤ p) ∧
      (∀ (j : ℕ) (v : TensorLayout (State × In)), layout.inputs[j]? = some v → ∀ (e' : v.shape.Index),
        ∀ c ∈ cellsRead binding params L M₀ (v.expr e'), p + w.bytes ≤ c.1 ∨ c.1 + c.2.bytes ≤ p) ∧
      (∀ (k' : ℕ) (o' : TensorLayout (Outcome State In Out)), layout.outputs[k']? = some o' → ∀ (e' : o'.shape.Index),
        ∀ c ∈ cellsRead binding params L M₀ (o'.expr e'), p + w.bytes ≤ c.1 ∨ c.1 + c.2.bytes ≤ p)

/-- The buffers of `spec`'s inputs (`TensorLayout.BufferCell`) lie in the 64-bit address space, apart
from its outputs' cells but where both views are of the state, as a launch's tensors do: the host
allocates each, its outputs apart. -/
def BuffersPlaced {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (stateViews : StateViews) (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  ∀ layout, spec.Layout = some layout → ∀ (j : ℕ) (v : TensorLayout (State × In)), layout.inputs[j]? = some v →
    ∀ (p : ℤ) (w : Width), v.BufferCell params binding L p w →
      (0 ≤ p ∧ p + w.bytes ≤ 2 ^ 64) ∧
      ∀ (k : ℕ) (o : TensorLayout (Outcome State In Out)), layout.outputs[k]? = some o →
        ¬ (j ∈ stateViews.inputs ∧ k ∈ stateViews.outputs) →
        ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
          p + w.bytes ≤ q ∨ q + wo.bytes ≤ p

/-- The buffers of `spec`'s outputs (`TensorLayout.BufferCell`: the tensors the host allocates, a
view's elements and the padding past them) lie in the 64-bit address space, each over cells of its
own (cells at two coordinates apart: a layout that does not overlap itself), apart from the inputs'
cells and buffers but where both views are of the state, and from the cells and buffers of the
outputs of other tensors. -/
def OutputBuffersPlaced {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (stateViews : StateViews) (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  ∀ layout, spec.Layout = some layout → ∀ (k : ℕ) (o : TensorLayout (Outcome State In Out)), layout.outputs[k]? = some o →
    (∀ (p : ℤ) (w : Width), o.BufferCell params binding L p w →
      (0 ≤ p ∧ p + w.bytes ≤ 2 ^ 64) ∧
      (∀ (j : ℕ) (v : TensorLayout (State × In)), layout.inputs[j]? = some v →
        ¬ (j ∈ stateViews.inputs ∧ k ∈ stateViews.outputs) →
        (∀ (e : v.shape.Index) (q : ℤ) (wv : Width), v.CellAt params binding L M₀ e q wv →
          p + w.bytes ≤ q ∨ q + wv.bytes ≤ p) ∧
        (∀ (q : ℤ) (wv : Width), v.BufferCell params binding L q wv → p + w.bytes ≤ q ∨ q + wv.bytes ≤ p)) ∧
      (∀ (k' : ℕ) (o' : TensorLayout (Outcome State In Out)), layout.outputs[k']? = some o' → o'.buffer ≠ o.buffer →
        (∀ (e : o'.shape.Index) (q : ℤ) (wo : Width), o'.CellAt params binding L M₀ e q wo →
          p + w.bytes ≤ q ∨ q + wo.bytes ≤ p) ∧
        (∀ (q : ℤ) (wo : Width), o'.BufferCell params binding L q wo → p + w.bytes ≤ q ∨ q + wo.bytes ≤ p))) ∧
    ∀ (c c' : List ℤ) (p p' : ℤ) (w : Width), o.BufferCellAt params binding L c p w →
      o.BufferCellAt params binding L c' p' w → c ≠ c' → p + w.bytes ≤ p' ∨ p' + w.bytes ≤ p

/-- The cells `spec`'s views read at launch to find an element's place or value (`cellsRead`: a varlen
batch's `cu_seqlens_q[b]` and `cu_seqlens_q[b + 1]`, a paged cache's `block_table`) lie in the 64-bit
address space, each as wide as its source type, as a launch's tensors do: the host allocates the
arrays they are elements of. -/
def CellsReadInMemory {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  ∀ layout, spec.Layout = some layout →
    (∀ view ∈ layout.inputs, ∀ e : view.shape.Index,
      ∀ c ∈ cellsRead binding params L M₀ (view.expr e), 0 ≤ c.1 ∧ c.1 + c.2.bytes ≤ 2 ^ 64) ∧
    (∀ view ∈ layout.outputs, ∀ e : view.shape.Index,
      ∀ c ∈ cellsRead binding params L M₀ (view.expr e), 0 ≤ c.1 ∧ c.1 + c.2.bytes ≤ 2 ^ 64)

/-- Each element of `view` whose place is a float type's is a value that type holds: within its
format's range (`FloatFormat.InRange`), its tensor at `tensors`. -/
def _root_.Spec.TensorLayout.InTypeRange {T : Type} (view : TensorLayout T) (tensors : T) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  ∀ f_layout, view.f_layout = some f_layout → ∀ (e : view.shape.Index) (p : ℤ) (F : Spec.Numerics.FloatFormat),
    eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float F)) →
    ∀ x : 𝕜, (⌞(view.tensor tensors)[e]⌟ : Option (SrcValue 𝕜)) = some (.real ((x : 𝕜) : ExtReal 𝕜)) → F.InRange x

/-- The input views of `spec` within their types' ranges at state `s` and inputs `i`, as a launch's
are: its inputs' elements values their types hold. (The outputs' math values are exact, whatever
their types' ranges: those are the error analysis's.) -/
def TypeRanges {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param) (binding : Binding)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (s : State) (i : In) : Prop :=
  ∀ layout, spec.Layout = some layout →
    ∀ view ∈ layout.inputs, view.InTypeRange (s, i) params binding L M₀

/-- A tensor descriptor compiled into a kernel (a Triton `tensordesc`, which the launcher encodes with
its kernel's metadata, `make_tensordesc_arg`): its box (dimension 0 first) and swizzle in bytes, and
the arguments it is encoded from, its extents (dimension 0 first) and its strides in elements (of
dimensions 1, 2, …), each over the source's variables. -/
structure TensorDesc where
  box     : List ℕ
  swizzle : ℕ
  dims    : List Layout.Expr
  strides : List Layout.Expr

/-- The tensor map `view`'s TMA copies move it through, as the host builds it: at the descriptor where
the binding puts the view's variable (a `.tensorMap`'s base, `make_tma_2d_desc`), its elements of
the view's type, its box and swizzle the layout's (`box`, `swizzle` in bytes, 0 for none), its
extents the layout's where it gives them (`extent`), each a number at launch, dimension 0 first; a
view whose layout gives no box, its descriptor's compiled in (`tensorDescs`, by the variable's name):
its box and swizzle, its extents and its byte strides the descriptor's arguments'. -/
def _root_.Spec.TensorLayout.MapLaid {T : Type} (view : TensorLayout T) (params : List Param) (binding : Binding)
    (tensorDescs : List (String × TensorDesc)) (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  (∀ box, view.box = some box → ∀ (i : view.shape.Index) (name : String), view.var[i] = .var name →
    ∀ ptxName offset target, binding name = some (.tensorMap ptxName offset .base (.pointer target)) →
      ∀ p ∈ params, p.name = ptxName → ∃ m, L.tmaps (p.offset + offset) = some m ∧
        target.ptxWidth = some m.elem ∧
        box.map (fun b => (eval binding params L M₀ b).bind SrcValue.toInt) = m.box.map (fun x => some (x : ℤ)) ∧
        (eval binding params L M₀ (view.swizzle.getD 0)).bind SrcValue.toInt = some (m.swizzle.bytes : ℤ) ∧
        ∀ ext, view.extent = some ext →
          ext.map (fun e => (eval binding params L M₀ e).bind SrcValue.toInt) = m.dims.map (fun x => some (x : ℤ))) ∧
  (view.box = none → ∀ (i : view.shape.Index) (name : String), view.var[i] = .var name →
    ∀ desc, tensorDescs.lookup name = some desc →
    ∀ ptxName offset target, binding name = some (.tensorMap ptxName offset .base (.pointer target)) →
      ∀ p ∈ params, p.name = ptxName → ∃ m, L.tmaps (p.offset + offset) = some m ∧
        target.ptxWidth = some m.elem ∧ m.box = desc.box ∧ m.swizzle.bytes = desc.swizzle ∧
        desc.dims.map (fun e => (eval binding params L M₀ e).bind SrcValue.toInt) = m.dims.map (fun x => some (x : ℤ)) ∧
        desc.strides.map (fun e => ((eval binding params L M₀ e).bind SrcValue.toInt).map (· * (m.elem.bytes : ℤ))) =
          m.strides.map (fun x => some (x : ℤ)))

/-- The tensor maps of the kernel's compiled descriptors `tensorDescs` as the host builds them before
the launch, whatever the problem's sizes (a view of no element reads none, its map built all the
same): each one the binding names, its element type's width, box and swizzle the descriptor's. -/
def DescsLaid (params : List Param) (binding : Binding) (tensorDescs : List (String × TensorDesc))
    (L : Launch 𝕜) : Prop :=
  ∀ nd ∈ tensorDescs,
    ∀ ptxName offset target, binding nd.1 = some (.tensorMap ptxName offset .base (.pointer target)) →
      ∀ p ∈ params, p.name = ptxName → ∃ m, L.tmaps (p.offset + offset) = some m ∧
        target.ptxWidth = some m.elem ∧ m.box = nd.2.box ∧ m.swizzle.bytes = nd.2.swizzle

/-- The tensor maps of `spec`'s views as the host builds them (`MapLaid`), its descriptors' boxes and
swizzles compiled in `tensorDescs`. -/
def TensorMapsLaid {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (tensorDescs : List (String × TensorDesc)) (L : Launch 𝕜) (M₀ : Mem 𝕜) : Prop :=
  ∀ layout, spec.Layout = some layout →
    (∀ view ∈ layout.inputs, view.MapLaid params binding tensorDescs L M₀) ∧
    (∀ view ∈ layout.outputs, view.MapLaid params binding tensorDescs L M₀)

/-- An output element of `spec` lowered at launch `L` from memory `M₀` lies at `p`, a `w`-wide cell:
`⟪var[i] + f_layout[i]⟫` of an output view, its addresses read from `M₀` (`cu_seqlens_q[b]`). -/
def OutputCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.outputs, ∃ f_layout, view.f_layout = some f_layout ∧
    ∃ (i : view.shape.Index) (target : SrcType),
      eval binding params L M₀ (view.var[i] + f_layout[i]) = some (.pointer p target) ∧ target.ptxWidth = some w

/-- A cell of an output's buffer (`TensorLayout.BufferCell`): `w` bytes at `p` in the tensor an output
view names, its elements or the padding past them. -/
def OutputBufferCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.outputs, view.BufferCell params binding L p w

/-- Only the outputs' cells change: a cell starting where no output element's cell, nor a cell of an
output's buffer (its padding, `OutputBufferCell`), can overlap it (cells are at most 8 bytes wide), for
every size, state and inputs the launch holds, is `M₀`'s. -/
def frameOf {Sizes : Type} {State In Out : Sizes → Type}
    (spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)) (params : List Param) (binding : Binding)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) : Prop :=
  ∀ a : Addr,
    (∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ p w, OutputCell (spec sz) params binding L M₀ p w ∨ OutputBufferCell (spec sz) params binding L p w →
        (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
    M₁.cell a = M₀.rd a

/-- The obligations of `spec` lowered by the kernel's `params` and `binding`, its CTAs of extent
`block`, the values `divisibleBy` names multiples, the views of its state `stateViews`, its tensor
descriptors' boxes and swizzles compiled in `tensorDescs` (by the source variable's name). -/
def MemSpec.of {Sizes : Type} {State In Out : Sizes → Type}
    (spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)) (params : List Param) (binding : Binding)
    (block : Dim3) (divisibleBy : List (String × ℕ)) (stateViews : StateViews)
    (tensorDescs : List (String × TensorDesc) := []) (cluster : Dim3 := ⟨1, 1, 1⟩) : MemSpec 𝕜 where
  Sizes
  State
  In
  Out
  spec
  params
  binding
  block
  cluster
  divisibleBy
  stateViews
  pre L M₀ := L.ntid = some block ∧ L.cluster = cluster ∧ (∀ d ∈ divisibleBy, DivisibleAt binding params L d.1 d.2) ∧
    DescsLaid params binding tensorDescs L ∧
    (∃ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀) ∧
    ∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ViewsInMemory (spec sz) params binding L M₀ ∧ OutputsApart (spec sz) params binding stateViews L M₀ ∧
        TypeRanges (spec sz) params binding L M₀ s i ∧ TensorMapsLaid (spec sz) params binding tensorDescs L M₀ ∧
        CellsReadInMemory (spec sz) params binding L M₀ ∧ BuffersPlaced (spec sz) params binding stateViews L M₀ ∧
        OutputBuffersPlaced (spec sz) params binding stateViews L M₀
  post L M₀ M₁ := ∀ sz, (LoweredSpec.of (spec sz) params binding L).toProp M₀ M₁
  frame := frameOf spec params binding

section
variable {Sizes : Type} {State In Out : Sizes → Type} (spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz))
  (params : List Param) (binding : Binding) (block : Dim3) (divisibleBy : List (String × ℕ))
  (stateViews : StateViews) (tensorDescs : List (String × TensorDesc)) (cluster : Dim3) (L : Launch 𝕜) (M₀ : Mem 𝕜)
  (M₁ : CellFnMem 𝕜)

theorem pre_of : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs cluster).pre L M₀ ↔
    L.ntid = some block ∧ L.cluster = cluster ∧ (∀ d ∈ divisibleBy, DivisibleAt binding params L d.1 d.2) ∧
      DescsLaid params binding tensorDescs L ∧
      (∃ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀) ∧
      ∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
        ViewsInMemory (spec sz) params binding L M₀ ∧ OutputsApart (spec sz) params binding stateViews L M₀ ∧
          TypeRanges (spec sz) params binding L M₀ s i ∧ TensorMapsLaid (spec sz) params binding tensorDescs L M₀ ∧
        CellsReadInMemory (spec sz) params binding L M₀ ∧ BuffersPlaced (spec sz) params binding stateViews L M₀ ∧
        OutputBuffersPlaced (spec sz) params binding stateViews L M₀ :=
  Iff.rfl

theorem post_of : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs cluster).post L M₀ M₁ ↔
    ∀ sz, (LoweredSpec.of (spec sz) params binding L).toProp M₀ M₁ := Iff.rfl

end

end Spec.Lowering
