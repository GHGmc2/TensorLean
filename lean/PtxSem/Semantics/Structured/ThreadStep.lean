import PtxSem.Semantics.ThreadStep
import PtxSem.Semantics.Structured.Syntax

/-! Per-thread semantics of structured code. Instruction effects reuse `execG`. -/

namespace PtxSem.Semantics

/-- A thread running structured code: the continuation replaces `pc` (`th.pc` is unused). -/
structure SThread (𝕜 : Type) where
  th   : Thread 𝕜
  cont : List Stmt

inductive SOutcome (𝕜 : Type) where
  | next (t : SThread 𝕜) (sh : CTAShared 𝕜)
  | wrong (why : String)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- One step of a thread; `none` when it has none: its continuation is empty, or it waits. -/
def sexec (L : Launch 𝕜) (tid : Nat) (t : SThread 𝕜) (sh : CTAShared 𝕜) : Option (SOutcome 𝕜) :=
  match t.cont with
  | [] => none
  | s :: k =>
    match s with
    -- skip: drop it
    | .skip => some (.next { t with cont := k } sh)
    -- seq: run s₁, then s₂
    | .seq s₁ s₂ => some (.next { t with cont := s₁ :: s₂ :: k } sh)
    -- ite: pick a branch by the guard
    | .ite c s₁ s₂ => some (.next { t with cont := (if c.holds t.th.regs then s₁ else s₂) :: k } sh)
    -- doWhile: run the body, then test the condition
    | .doWhile b c => some (.next { t with cont := b :: .ite c (.doWhile b c) .skip :: k } sh)
    -- instr: one instruction via `execG`; `bra` must not appear in structured code
    | .instr g =>
      match g.instr with
      | .bra _ => some (.wrong "bra in structured code")
      | _ =>
        match execG L tid g t.th sh with
        | .next th sh' => some (.next { th := th, cont := k } sh')
        | .block => none
        | .wrong w => some (.wrong w)

end PtxSem.Semantics
