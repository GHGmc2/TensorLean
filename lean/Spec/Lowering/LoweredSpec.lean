module

public import Spec.SpecDefinition
public import Spec.Lowering.Lower

@[expose] public section

/-!
# Lowered spec

A kernel spec lowered onto PTX memory: what memory holds at launch (`pre`) and what it holds once
every thread has exited (`post`), as `{pre} kernel {post}`. Memory at exit is given by its cells
(`CellFnMem`): a run's final memory, or the one a kernel's writes compose to.
-/

namespace Spec.Lowering
open PtxSem.Semantics Frontend

variable {𝕜 : Type} {In Out State : Type}

/-- The spec lowered onto PTX memory, for each state and input of the spec.

- pre: `Pre state input`, and memory at launch holds `state` and `input` where the layout puts them
- post: memory once every thread has exited holds `f_machine state input` and
  `f_math state input` where the layout puts them -/
structure LoweredSpec (𝕜 State In : Type) where
  pre : State → In → Mem 𝕜 → Prop
  post : State → In → CellFnMem 𝕜 → Prop

/-- `spec` lowered by its layout. A spec without a layout claims nothing: its `pre` is `False`, no
launch of the kernel (DeepGEMM's GEMMs give a layout for some `GemmType`s only, the others not the
kernel's).

- spec: the math spec
- params: the kernel's `.param` declarations
- binding: where the kernel's source variables are in PTX
- launch: the launch's arguments, grid and tensor maps -/
def LoweredSpec.of [Field 𝕜] [LinearOrder 𝕜]
    (spec : KernelSpec In Out State)
    (params : List Param)
    (binding : Binding)
    (launch : Launch 𝕜) : LoweredSpec 𝕜 State In where
  pre state input mem_pre :=
    match spec.Layout with
    | some layout =>
      spec.Pre state input ∧
      lower ⟨layout.inputs, binding⟩ (state, input) params launch mem_pre
    | none => False
  post state input mem_post :=
    match spec.Layout with
    | some layout =>
      -- the outputs but a workspace's places, which hold no value at exit
      lower ⟨layout.outputs.filter (!·.workspace), binding⟩
        ⟨state, input, spec.f_machine state input, spec.f_math state input⟩ params launch mem_post
    | none => False

/-- If memory at launch `mem_pre` meets `pre`, memory at exit `mem_post` meets `post`. -/
def LoweredSpec.toProp (lowered : LoweredSpec 𝕜 State In) (mem_pre : Mem 𝕜) (mem_post : CellFnMem 𝕜) : Prop :=
  ∀ state input, lowered.pre state input mem_pre → lowered.post state input mem_post

end Spec.Lowering
