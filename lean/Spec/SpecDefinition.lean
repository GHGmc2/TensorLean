module

public import Spec.Lowering.Layout

@[expose] public section

/-!
# Spec definitions

A spec says what a kernel launch computes, mathematically: a pure function `f_math`
from the logical inputs to the logical outputs, on the inputs satisfying a precondition `Pre`.
Inputs and outputs are values (tensors, scalars, indices). How they are stored, which buffer an
output goes to, and the launch configuration are not part of `f_math`; a spec may give where the
kernel keeps its tensors as an optional `Layout` (`Spec/Lowering`).

A kernel that updates tensors in place, such as a cache or an accumulator, has a state: those
tensors. Its spec says what the state becomes (`f_machine`) and what the outputs are (`f_math`).

```
  before       after

  State -----> State   = f_machine(State, In)
        \   /
          X
        /   \
  In    -----> Out     = f_math(State, In)

  Pre(State, In) : Prop, the states and inputs the spec covers
```
-/

namespace Spec

/-- Spec of a kernel. On a state and inputs satisfying `Pre`, the state after the launch is
`f_machine` of the state before and the inputs, and the outputs are `f_math` of the state before and
the inputs. A kernel without a state has the default `State := Unit` and `f_machine`; a kernel
without outputs (`Out := Unit`) needs no `f_math`. The layout is optional. -/
structure KernelSpec (In Out : Type) (State : Type := Unit) where
  /-- the states and inputs the spec covers -/
  Pre : State → In → Prop := fun _ _ => True
  /-- the state after the launch -/
  f_machine : State → In → State := fun s _ => s
  /-- the outputs, from the state before the launch and the inputs (none to give for `Unit`) -/
  f_math : State → In → Out := by exact fun _ _ => ()
  /-- where the kernel keeps the tensors, if given -/
  Layout : Option (Layout State In Out) := none

end Spec
