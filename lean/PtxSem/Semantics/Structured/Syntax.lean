module

public import PtxSem.Semantics.Syntax

@[expose] public section

/-! Structured statements: control flow as syntax instead of `bra`. -/

namespace PtxSem.Semantics

inductive Stmt where
  | skip
  /-- a guarded non-branch instruction -/
  | instr (g : GInstr)
  | seq (s₁ s₂ : Stmt)
  /-- `if c then s₁ else s₂` -/
  | ite (c : Guard) (s₁ s₂ : Stmt)
  /-- run `body`, then repeat while `c` holds -/
  | doWhile (body : Stmt) (c : Guard)

end PtxSem.Semantics
