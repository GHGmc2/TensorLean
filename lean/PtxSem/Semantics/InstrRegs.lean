module

public import PtxSem.Semantics.Syntax

@[expose] public section

/-! The registers an instruction reads and writes, by class and index (guards aside). -/

namespace PtxSem.Semantics

def Operand.regs {τ : Ty} : Operand τ → List (Ty × Nat)
  | .reg r => [(τ, r.idx)]
  | .imm _ | .shared _ => []

def Address.regs {τ : Ty} : Address τ → List (Ty × Nat)
  | .reg r _ => [(τ, r.idx)]
  | .imm _ | .shared _ => []
  | .wide r _ => [(.bits .w64, r.idx)]

/-- The registers a wgmma's A reads: its descriptor's, or its fragments'. -/
def WgA.readRegs : WgA → List (Ty × Nat)
  | .desc d => d.regs
  | .regs rs => rs.map fun r => (B32, r.idx)

/-- The registers an instruction writes (a wgmma's accumulators: when it is performed). -/
def Instr.dsts : Instr → List (Ty × Nat)
  | .ld _ _ w d _ => [(.bits w, d.idx)]
  | .ldv _ _ w ds _ => ds.map fun d => (.bits w, d.idx)
  | .cvtaToGlobal d _ | .cvtaParam d _ | .cvtaShared d _ | .cvtaToShared d _ => [(B64, d.idx)]
  | .mbarArrive (some d) .. => [(B64, d.idx)]
  | .mbarTryWaitParity p .. => [(.pred, p.idx)]
  | .shfl _ d p .. => (B32, d.idx) :: p.toList.map fun p => (.pred, p.idx)
  | .elect d p _ => (.pred, p.idx) :: d.toList.map fun d => (B32, d.idx)
  | .atom _ _ t d .. => d.map fun d => (.bits t.width, d.idx)
  | .vote _ d .. => [(.pred, d.idx)]
  | .ballot d .. | .redux _ _ _ d .. => [(B32, d.idx)]
  | .ldmatrix _ ds _ => ds.map fun d => (B32, d.idx)
  | .movSReg d _ => [(B32, d.idx)]
  | .movSReg64 d _ => [(B64, d.idx)]
  | .setp _ _ d .. | .pbin _ d .. | .pnot d _ => [(.pred, d.idx)]
  | .fsetp _ _ _ _ p q .. => (.pred, p.idx) :: q.toList.map fun q => (.pred, q.idx)
  | .ibin _ t d .. | .iun _ t d .. | .shl t d .. | .shr t d .. | .bfe t d .. | .madLo t d ..
  | .selp t d .. => [(.bits t.width, d.idx)]
  | .popc _ d _ => [(B32, d.idx)]
  | .mulWide t d .. | .madWide t d .. => [(.bits t.width.dbl, d.idx)]
  | .mov τ d _ => [(τ, d.idx)]
  | .mapa d _ _ => [(B32, d.idx)]
  | .fbin _ _ t d .. | .ffma _ t d .. | .fun1 _ _ t d .. | .ffmaMix _ t _ d .. | .fmax3 _ t d .. => [(.bits t.width, d.idx)]
  | .cvt _ _ _ _ dw _ d _ => [(.bits dw, d.idx)]
  | .cvtPack _ d .. | .cvtFromF8x2 _ d _ => [(B32, d.idx)]
  | .cvtToF8x2 _ d .. => [(.bits .w16, d.idx)]
  | .pack p d .. => [(.bits p.whole, d.idx)]
  | .unpack p lo hi _ => (lo.toList ++ hi.toList).map fun r => (.bits p.part, r.idx)
  | .wgmma _ _ d .. => d.map fun r => (B32, r.idx)
  | .tcLd _ d .. => d.map fun r => (B32, r.idx)
  | .addc _ _ _ t d .. | .bfi t d .. | .brev t d .. => [(.bits t.width, d.idx)]
  | .lop3 d .. | .shf _ _ d .. | .clz _ d _ | .bfind _ _ d _ | .prmt d .. | .addx2 _ d .. => [(B32, d.idx)]
  | .mmaSync _ _ d .. => d.map fun r => (B32, r.idx)
  | .clcIsCanceled p _ => [(.pred, p.idx)]
  | .clcFirstCtaid _ d _ => [(B32, d.idx)]
  | _ => []

/-- The registers an instruction reads (a wgmma's accumulators: when it is performed). -/
def Instr.srcs : Instr → List (Ty × Nat)
  | .ld _ _ _ _ a => a.regs
  | .ldv _ _ _ _ a => a.regs
  | .st _ _ _ a v => a.regs ++ v.regs
  | .stv _ _ _ a vs => a.regs ++ vs.flatMap (·.regs)
  | .stBulk a _ n => a.regs ++ n.regs
  | .cvtaToGlobal _ a | .cvtaParam _ a | .cvtaShared _ a | .cvtaToShared _ a => a.regs
  | .atom _ _ _ _ a vs u => a.regs ++ vs.flatMap (·.regs) ++ (u.map (·.regs)).getD []
  | .bulkReduce _ _ d s n => d.regs ++ s.regs ++ n.regs
  | .bulkStore d s n => d.regs ++ s.regs ++ n.regs
  | .bar _ a b => a.regs ++ (b.map (·.regs)).getD []
  | .mbarInit a c => a.regs ++ c.regs
  | .mbarArrive _ a c tx => a.regs ++ c.regs ++ (tx.map (·.regs)).getD []
  | .mbarExpectTx a tx => a.regs ++ tx.regs
  | .mbarInval a => a.regs
  | .mbarTryWaitParity _ a p => a.regs ++ p.regs
  | .cpAsyncBulk d s n m => d.regs ++ s.regs ++ n.regs ++ m.regs
  | .tmaLoad d t cs m _ k _ => d.regs ++ t.regs ++ cs.flatMap (·.regs) ++ m.regs ++ ((k.map (·.regs)).getD [])
  | .cpAsyncBulkCluster d s n m => d.regs ++ s.regs ++ n.regs ++ m.regs
  | .clcTryCancel a m _ => a.regs ++ m.regs
  | .clcIsCanceled _ h | .clcFirstCtaid _ _ h => h.regs
  | .tmaStore t cs s _ => t.regs ++ cs.flatMap (·.regs) ++ s.regs
  | .cpAsync d s _ ss => d.regs ++ s.regs ++ (ss.map (·.regs)).getD []
  | .shfl _ _ _ a b c m => a.regs ++ b.regs ++ c.regs ++ m.regs
  | .elect _ _ m | .warpSync m => m.regs
  | .vote _ _ a m | .ballot _ a m => a.regs ++ m.regs
  | .redux _ _ _ _ a m => a.regs ++ m.regs
  | .ldmatrix _ _ a => a.regs
  | .stmatrix _ src _ a => src.map (fun r => (B32, r.idx)) ++ a.regs
  | .setp _ _ _ a b => a.regs ++ b.regs
  | .fsetp _ _ _ _ _ _ a b => a.regs ++ b.regs
  | .ibin _ _ _ a b => a.regs ++ b.regs
  | .iun _ _ _ a => a.regs
  | .shl _ _ a n => a.regs ++ n.regs
  | .shr _ _ a n => a.regs ++ n.regs
  | .bfe _ _ a p l => a.regs ++ p.regs ++ l.regs
  | .popc _ _ a => a.regs
  | .mulWide _ _ a b => a.regs ++ b.regs
  | .madLo _ _ a b c => a.regs ++ b.regs ++ c.regs
  | .madWide _ _ a b c => a.regs ++ b.regs ++ c.regs
  | .mov _ _ a => a.regs
  | .mapa _ a r => a.regs ++ r.regs
  | .selp _ _ a b c => a.regs ++ b.regs ++ c.regs
  | .pbin _ _ a b => a.regs ++ b.regs
  | .pnot _ a => a.regs
  | .fbin _ _ _ _ a b => a.regs ++ b.regs
  | .ffma _ _ _ a b c => a.regs ++ b.regs ++ c.regs
  | .fmax3 _ _ _ a b c => a.regs ++ b.regs ++ c.regs
  | .ffmaMix _ _ _ _ a b c => a.regs ++ b.regs ++ c.regs
  | .fun1 _ _ _ _ a => a.regs
  | .cvt _ _ _ _ _ _ _ a => a.regs
  | .cvtPack _ _ a b => a.regs ++ b.regs
  | .cvtFromF8x2 _ _ a => a.regs
  | .cvtToF8x2 _ _ a b => a.regs ++ b.regs
  | .pack _ _ lo hi => lo.regs ++ hi.regs
  | .unpack _ _ _ a => a.regs
  | .wgmma _ _ d a b sc .. => d.map (fun r => (B32, r.idx)) ++ a.readRegs ++ b.regs ++ sc.regs
  | .tcAlloc _ d n => d.regs ++ n.regs
  | .tcDealloc _ a n => a.regs ++ n.regs
  | .tcMma _ _ d a b i en dis sc _ => d.regs ++ (match a with | .desc o => o.regs | .tmem x => x.regs) ++ b.regs ++ i.regs ++
    en.regs ++ dis.flatMap (·.regs) ++ (sc.map fun (x, y) => x.regs ++ y.regs).getD []
  | .tcCp _ _ a s => a.regs ++ s.regs
  | .cpAsyncArrive _ m => m.regs
  | .tcCommit _ m k => m.regs ++ (k.map (·.regs)).getD []
  | .tcLd _ _ a _ => a.regs
  | .tcSt _ a _ ss => a.regs ++ ss.map fun r => (B32, r.idx)
  | .addc _ _ _ _ _ a b => a.regs ++ b.regs
  | .lop3 _ a b c _ | .prmt _ a b c => a.regs ++ b.regs ++ c.regs
  | .addx2 _ _ a b => a.regs ++ b.regs
  | .shf _ _ _ a b c => a.regs ++ b.regs ++ c.regs
  | .bfi _ _ a b p l => a.regs ++ b.regs ++ p.regs ++ l.regs
  | .brev _ _ a => a.regs
  | .clz _ _ a => a.regs
  | .bfind _ _ _ a => a.regs
  | .mmaSync _ _ _ a b c _ => (a ++ b ++ c).map fun r => (B32, r.idx)
  | .trap | .noEffect _ | .cpAsyncWaitAll | .tcRelinquish _ | .tcWait _ | .clusterArrive _ | .clusterWait | .movSReg .. | .movSReg64 .. | .cpAsyncCommit | .cpAsyncWait _ | .bulkCommit | .bulkWait _ | .fenceProxyAsync _
  | .wgmmaFence | .wgmmaCommit | .wgmmaWait _ | .bra _ | .ret => []

end PtxSem.Semantics
