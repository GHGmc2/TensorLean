import PtxSemSemantics
import Frontend
import Spec
import PtxSem.Symbolic.SymTerm
import PtxSem.Symbolic.ValueEval
import PtxSem.Symbolic.Rounding
import PtxSem.Symbolic.ReadExp
import PtxSem.Symbolic.MetaTheory.TermEval
import PtxSem.Symbolic.MetaTheory.ValueEval
import PtxSem.Symbolic.MetaTheory.IntReading
import PtxSem.Symbolic.MetaTheory.StepSound
import PtxSem.Symbolic.MetaTheory.StepSoundVal
import PtxSem.Symbolic.MetaTheory.GridSoundVal
import PtxSem.Symbolic.MetaTheory.LoopSound
import Reconstruct.Denote
import Reconstruct.Rules
import Reconstruct.CertRules
import Reconstruct.Replay
import Reconstruct.Tactic
import Reconstruct.SmtTactic
import Reconstruct.CertTactic
import Reconstruct.Bridge
import Reconstruct.StmtElab
import Reconstruct.Summary
import Reconstruct.SummaryTactic
import Reconstruct.GridBridge
import Reconstruct.StepVal
import Reconstruct.StmtCert
import Reconstruct.PureCert
import Reconstruct.TermEquiv
import Reconstruct.ApproxBridge
import Reconstruct.Numerics.StandardModel
import Reconstruct.Numerics.FloatSemantics
import Reconstruct.Numerics.Approximate
import Reconstruct.Numerics.Perturbation
import Reconstruct.Numerics.Fold
import Reconstruct.Numerics.TensorCore
import Reconstruct.Numerics.Gemm
import Reconstruct.Numerics.SignCopy
import Reconstruct.Numerics.Widening
import Reconstruct.Numerics.Dyadic
import Reconstruct.Numerics.Core
import Reconstruct.Numerics.Replay
import Reconstruct.Numerics.IntCond
import Reconstruct.Numerics.BoxCond
import Reconstruct.Numerics.InfReplay
import Reconstruct.Numerics.FwdShift
import Reconstruct.Numerics.FwdReplay
import Reconstruct.Numerics.FwdNested
import Reconstruct.Numerics.BwdReplay
import Reconstruct.Numerics.GemmReplay
import Reconstruct.Numerics.Sm100Replay
import Reconstruct.DlfDrf.SyncModel
import Reconstruct.DlfDrf.DrfModel
import Reconstruct.DlfDrf.CertCore
import Reconstruct.DlfDrf.Summary
import Reconstruct.DlfDrf.ProofTrack
import Reconstruct.DlfDrf.TrackedDrf
import Reconstruct.DlfDrf.BarSyncLoopDrf
import Reconstruct.DlfDrf.NestedBarLoopDrf
import Reconstruct.DlfDrf.MbarSyncReplay
import Reconstruct.DlfDrf.PipeDlf
import Reconstruct.DlfDrf.FwdPipe2D
import Reconstruct.DlfDrf.PipeBridge
import Reconstruct.DlfDrf.SimdVec
import Reconstruct.DlfDrf.LoopDrf
import Reconstruct.DlfDrf.PipeDrf2D
import Reconstruct.StructuralCert
import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.FootprintCert
import Reconstruct.Disproof

/-! Release-clean umbrella module for the public proof-checking kernel (`ProofCore`):
- `PtxSemSemantics`: PTX operational semantics (`PtxSem.Semantics.*`),
- `Frontend`: PTX parser/elaborator,
- `Spec`: high-level & lowered specifications (`Spec.*`),
- `PtxSem.Symbolic` expression + denotation + metatheory soundness core (`SymTerm`, `ValueEval`,
  `MetaTheory.*`),
- `Reconstruct` proof-checking core (`Denote`, `Rules`, `CertRules`, `Replay`, `Tactic`,
  `SmtTactic`, `CertTactic`, `Bridge`, `StmtElab`, `Summary`, `GridBridge`, `StepVal`, `StmtCert`,
  `PureCert`, `TermEquiv`, `ApproxBridge`).

Transitively free of `Check.*`, `HB`/`DLF`/`DRF`/`Alias`/`ErrorBound`, and the
private symbolic-execution/analysis engine (`GroupRun`, `Loop`, `Quasi`, `Build`, `AddrInverse`,
`BitPoly`, `Rewrite.*`, etc.). External Lean proof-automation libraries (`Smt`/`cvc5`, `Auto`,
`Std.Tactic.BVDecide`, `native_decide`) are permitted inside `ProofCore` tactics (`SmtTactic`). -/
