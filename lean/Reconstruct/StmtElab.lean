import PtxSem.Semantics.Structured.Syntax
import Frontend.Kernel
import Frontend.Translate

/-!
# Elaborator for Structured PTX Statements (`stmt_of%`)

Provides `Lean.ToExpr` instances for `PtxSem.Semantics.Stmt` (and its underlying `Instr`, `GInstr`,
`Guard`, `Operand`, `Address`, `Reg`, and syntax enums), together with the `stmt_of%` elaborator:
parses a PTX entry via `Frontend.parseEntry` and translates its flat program to a structured `Stmt`
via `Frontend.Translate.translateE`, elaborating the result directly as a concrete Lean `Stmt` term.

Completely decoupled from `Check/` and `PtxSem/Symbolic/` (depends only on `PtxSem.Semantics` and
`Frontend`). -/

namespace PtxSem.Symbolic.Reconstruct.StmtElab
open PtxSem.Semantics Frontend

section SemanticsToExpr

deriving instance Lean.ToExpr for Basic
deriving instance Lean.ToExpr for Width
deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for SReg
deriving instance Lean.ToExpr for ITy
deriving instance Lean.ToExpr for IUn
deriving instance Lean.ToExpr for IBin
deriving instance Lean.ToExpr for Cmp
deriving instance Lean.ToExpr for PBin
deriving instance Lean.ToExpr for PackTy
deriving instance Lean.ToExpr for IRnd
deriving instance Lean.ToExpr for FTy
deriving instance Lean.ToExpr for CTy
deriving instance Lean.ToExpr for FBin
deriving instance Lean.ToExpr for FUn
deriving instance Lean.ToExpr for F8
deriving instance Lean.ToExpr for FRnd
deriving instance Lean.ToExpr for FMods
deriving instance Lean.ToExpr for Space
deriving instance Lean.ToExpr for AtomTy
deriving instance Lean.ToExpr for AtomOp
deriving instance Lean.ToExpr for ShflMode
deriving instance Lean.ToExpr for VoteMode
deriving instance Lean.ToExpr for ReduxOp
deriving instance Lean.ToExpr for WgElem
deriving instance Lean.ToExpr for WgAcc
deriving instance Lean.ToExpr for WgTypes
deriving instance Lean.ToExpr for TcKind
deriving instance Lean.ToExpr for TcCpShape
deriving instance Lean.ToExpr for TcShape
deriving instance Lean.ToExpr for TcCpShape
deriving instance Lean.ToExpr for WgShape
deriving instance Lean.ToExpr for MmaShape

end SemanticsToExpr

instance (τ : Ty) : Lean.ToExpr (Reg τ) where
  toExpr r := Lean.mkApp2 (Lean.mkConst ``Reg.mk) (Lean.toExpr τ) (Lean.toExpr r.idx)
  toTypeExpr := Lean.mkApp (Lean.mkConst ``Reg) (Lean.toExpr τ)

instance (τ : Ty) : Lean.ToExpr (Operand τ) where
  toExpr
    | .reg r => Lean.mkApp2 (Lean.mkConst ``Operand.reg) (Lean.toExpr τ) (Lean.toExpr r)
    | .imm v =>
      let ve : Lean.Expr := match τ, v with
        | .pred, b => Lean.toExpr b
        | .bits _, z => Lean.toExpr z
      Lean.mkApp2 (Lean.mkConst ``Operand.imm) (Lean.toExpr τ) ve
    | .shared off => Lean.mkApp2 (Lean.mkConst ``Operand.shared) (Lean.toExpr τ) (Lean.toExpr off)
  toTypeExpr := Lean.mkApp (Lean.mkConst ``Operand) (Lean.toExpr τ)

instance (τ : Ty) : Lean.ToExpr (Address τ) where
  toExpr
    | .reg r off => Lean.mkApp3 (Lean.mkConst ``Address.reg) (Lean.toExpr τ) (Lean.toExpr r) (Lean.toExpr off)
    | .imm a => Lean.mkApp2 (Lean.mkConst ``Address.imm) (Lean.toExpr τ) (Lean.toExpr a)
    | .wide r off => Lean.mkApp3 (Lean.mkConst ``Address.wide) (Lean.toExpr τ) (Lean.toExpr r) (Lean.toExpr off)
    | .shared off => Lean.mkApp2 (Lean.mkConst ``Address.shared) (Lean.toExpr τ) (Lean.toExpr off)
  toTypeExpr := Lean.mkApp (Lean.mkConst ``Address) (Lean.toExpr τ)

instance : Lean.ToExpr TcA where
  toExpr
    | .desc d => Lean.mkApp (Lean.mkConst ``TcA.desc) (Lean.toExpr d)
    | .tmem a => Lean.mkApp (Lean.mkConst ``TcA.tmem) (Lean.toExpr a)
  toTypeExpr := Lean.mkConst ``TcA

instance : Lean.ToExpr WgA where
  toExpr
    | .desc d => Lean.mkApp (Lean.mkConst ``WgA.desc) (Lean.toExpr d)
    | .regs rs => Lean.mkApp (Lean.mkConst ``WgA.regs) (Lean.toExpr rs)
  toTypeExpr := Lean.mkConst ``WgA

instance : Lean.ToExpr Guard where
  toExpr g := Lean.mkApp2 (Lean.mkConst ``Guard.mk) (Lean.toExpr g.pred) (Lean.toExpr g.neg)
  toTypeExpr := Lean.mkConst ``Guard

private def mkC (n : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst n) args

instance : Lean.ToExpr Instr where
  toExpr
    | .ld sp t w dst addr => mkC ``Instr.ld #[Lean.toExpr sp, Lean.toExpr t, Lean.toExpr w, Lean.toExpr dst, Lean.toExpr addr]
    | .ldv sp t w dst addr => mkC ``Instr.ldv #[Lean.toExpr sp, Lean.toExpr t, Lean.toExpr w, Lean.toExpr dst, Lean.toExpr addr]
    | .st sp t w addr src => mkC ``Instr.st #[Lean.toExpr sp, Lean.toExpr t, Lean.toExpr w, Lean.toExpr addr, Lean.toExpr src]
    | .stv sp t w addr src => mkC ``Instr.stv #[Lean.toExpr sp, Lean.toExpr t, Lean.toExpr w, Lean.toExpr addr, Lean.toExpr src]
    | .stBulk addr w size => mkC ``Instr.stBulk #[Lean.toExpr addr, Lean.toExpr w, Lean.toExpr size]
    | .cvtaToGlobal dst src => mkC ``Instr.cvtaToGlobal #[Lean.toExpr dst, Lean.toExpr src]
    | .bar sync a b => mkC ``Instr.bar #[Lean.toExpr sync, Lean.toExpr a, Lean.toExpr b]
    | .mbarInit addr count => mkC ``Instr.mbarInit #[Lean.toExpr addr, Lean.toExpr count]
    | .mbarArrive state addr count txCount => mkC ``Instr.mbarArrive #[Lean.toExpr state, Lean.toExpr addr, Lean.toExpr count, Lean.toExpr txCount]
    | .mbarExpectTx addr txCount => mkC ``Instr.mbarExpectTx #[Lean.toExpr addr, Lean.toExpr txCount]
    | .mbarInval addr => mkC ``Instr.mbarInval #[Lean.toExpr addr]
    | .mbarTryWaitParity wc addr parity => mkC ``Instr.mbarTryWaitParity #[Lean.toExpr wc, Lean.toExpr addr, Lean.toExpr parity]
    | .cpAsyncBulk dst src size mbar => mkC ``Instr.cpAsyncBulk #[Lean.toExpr dst, Lean.toExpr src, Lean.toExpr size, Lean.toExpr mbar]
    | .tmaLoad dst tmap coords mbar pair mask gather4 => mkC ``Instr.tmaLoad #[Lean.toExpr dst, Lean.toExpr tmap, Lean.toExpr coords, Lean.toExpr mbar, Lean.toExpr pair, Lean.toExpr mask, Lean.toExpr gather4]
    | .cpAsyncBulkCluster dst src size mbar => mkC ``Instr.cpAsyncBulkCluster #[Lean.toExpr dst, Lean.toExpr src, Lean.toExpr size, Lean.toExpr mbar]
    | .clcTryCancel addr mbar multicast => mkC ``Instr.clcTryCancel #[Lean.toExpr addr, Lean.toExpr mbar, Lean.toExpr multicast]
    | .clcIsCanceled p h => mkC ``Instr.clcIsCanceled #[Lean.toExpr p, Lean.toExpr h]
    | .clcFirstCtaid dim d h => mkC ``Instr.clcFirstCtaid #[Lean.toExpr dim, Lean.toExpr d, Lean.toExpr h]
    | .tmaStore tmap coords src add => mkC ``Instr.tmaStore #[Lean.toExpr tmap, Lean.toExpr coords, Lean.toExpr src, Lean.toExpr add]
    | .cpAsync dst src size srcSize => mkC ``Instr.cpAsync #[Lean.toExpr dst, Lean.toExpr src, Lean.toExpr size, Lean.toExpr srcSize]
    | .cpAsyncCommit => Lean.mkConst ``Instr.cpAsyncCommit
    | .cpAsyncWait n => mkC ``Instr.cpAsyncWait #[Lean.toExpr n]
    | .cpAsyncArrive noinc mbar => mkC ``Instr.cpAsyncArrive #[Lean.toExpr noinc, Lean.toExpr mbar]
    | .cpAsyncWaitAll => Lean.mkConst ``Instr.cpAsyncWaitAll
    | .bulkReduce op t dst src size => mkC ``Instr.bulkReduce #[Lean.toExpr op, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr src, Lean.toExpr size]
    | .bulkStore dst src size => mkC ``Instr.bulkStore #[Lean.toExpr dst, Lean.toExpr src, Lean.toExpr size]
    | .bulkCommit => Lean.mkConst ``Instr.bulkCommit
    | .bulkWait n => mkC ``Instr.bulkWait #[Lean.toExpr n]
    | .cvtaParam dst src => mkC ``Instr.cvtaParam #[Lean.toExpr dst, Lean.toExpr src]
    | .atom sp op t d addr b c => mkC ``Instr.atom #[Lean.toExpr sp, Lean.toExpr op, Lean.toExpr t, Lean.toExpr d, Lean.toExpr addr, Lean.toExpr b, Lean.toExpr c]
    | .cvtaShared dst src => mkC ``Instr.cvtaShared #[Lean.toExpr dst, Lean.toExpr src]
    | .cvtaToShared dst src => mkC ``Instr.cvtaToShared #[Lean.toExpr dst, Lean.toExpr src]
    | .fenceProxyAsync sp => mkC ``Instr.fenceProxyAsync #[Lean.toExpr sp]
    | .shfl mode d p a b c mask => mkC ``Instr.shfl #[Lean.toExpr mode, Lean.toExpr d, Lean.toExpr p, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c, Lean.toExpr mask]
    | .elect d p mask => mkC ``Instr.elect #[Lean.toExpr d, Lean.toExpr p, Lean.toExpr mask]
    | .warpSync mask => mkC ``Instr.warpSync #[Lean.toExpr mask]
    | .vote mode d a mask => mkC ``Instr.vote #[Lean.toExpr mode, Lean.toExpr d, Lean.toExpr a, Lean.toExpr mask]
    | .ballot d a mask => mkC ``Instr.ballot #[Lean.toExpr d, Lean.toExpr a, Lean.toExpr mask]
    | .redux op abs t d a mask => mkC ``Instr.redux #[Lean.toExpr op, Lean.toExpr abs, Lean.toExpr t, Lean.toExpr d, Lean.toExpr a, Lean.toExpr mask]
    | .ldmatrix tr d addr => mkC ``Instr.ldmatrix #[Lean.toExpr tr, Lean.toExpr d, Lean.toExpr addr]
    | .stmatrix tr src w addr => mkC ``Instr.stmatrix #[Lean.toExpr tr, Lean.toExpr src, Lean.toExpr w, Lean.toExpr addr]
    | .movSReg dst src => mkC ``Instr.movSReg #[Lean.toExpr dst, Lean.toExpr src]
    | .movSReg64 dst src => mkC ``Instr.movSReg64 #[Lean.toExpr dst, Lean.toExpr src]
    | .mapa dst a rank => mkC ``Instr.mapa #[Lean.toExpr dst, Lean.toExpr a, Lean.toExpr rank]
    | .setp cmp t dst a b => mkC ``Instr.setp #[Lean.toExpr cmp, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .fsetp cmp u ftz t p q a b => mkC ``Instr.fsetp #[Lean.toExpr cmp, Lean.toExpr u, Lean.toExpr ftz, Lean.toExpr t, Lean.toExpr p, Lean.toExpr q, Lean.toExpr a, Lean.toExpr b]
    | .ibin op t dst a b => mkC ``Instr.ibin #[Lean.toExpr op, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .iun op t dst a => mkC ``Instr.iun #[Lean.toExpr op, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a]
    | .shl t dst a n => mkC ``Instr.shl #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr n]
    | .shr t dst a n => mkC ``Instr.shr #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr n]
    | .bfe t dst a pos len => mkC ``Instr.bfe #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr pos, Lean.toExpr len]
    | .popc t dst a => mkC ``Instr.popc #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a]
    | .mulWide t dst a b => mkC ``Instr.mulWide #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .madLo t dst a b c => mkC ``Instr.madLo #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c]
    | .madWide t dst a b c => mkC ``Instr.madWide #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c]
    | .mov τ dst src => mkC ``Instr.mov #[Lean.toExpr τ, Lean.toExpr dst, Lean.toExpr src]
    | .selp t dst a b c => mkC ``Instr.selp #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c]
    | .pbin op dst a b => mkC ``Instr.pbin #[Lean.toExpr op, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .pnot dst a => mkC ``Instr.pnot #[Lean.toExpr dst, Lean.toExpr a]
    | .fbin op m t dst a b => mkC ``Instr.fbin #[Lean.toExpr op, Lean.toExpr m, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .ffma m t dst a b c => mkC ``Instr.ffma #[Lean.toExpr m, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c]
    | .ffmaMix m t s dst a b c => mkC ``Instr.ffmaMix #[Lean.toExpr m, Lean.toExpr t, Lean.toExpr s, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c]
    | .fun1 op m t dst a => mkC ``Instr.fun1 #[Lean.toExpr op, Lean.toExpr m, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a]
    | .cvt irnd m dt st dw sw dst a => mkC ``Instr.cvt #[Lean.toExpr irnd, Lean.toExpr m, Lean.toExpr dt, Lean.toExpr st, Lean.toExpr dw, Lean.toExpr sw, Lean.toExpr dst, Lean.toExpr a]
    | .cvtPack t dst a b => mkC ``Instr.cvtPack #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .cvtFromF8x2 f dst a => mkC ``Instr.cvtFromF8x2 #[Lean.toExpr f, Lean.toExpr dst, Lean.toExpr a]
    | .cvtToF8x2 f dst a b => mkC ``Instr.cvtToF8x2 #[Lean.toExpr f, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .pack p dst lo hi => mkC ``Instr.pack #[Lean.toExpr p, Lean.toExpr dst, Lean.toExpr lo, Lean.toExpr hi]
    | .unpack p lo hi src => mkC ``Instr.unpack #[Lean.toExpr p, Lean.toExpr lo, Lean.toExpr hi, Lean.toExpr src]
    | .wgmma shape ty d a bDesc scaleD negA negB transA transB => mkC ``Instr.wgmma #[Lean.toExpr shape, Lean.toExpr ty, Lean.toExpr d, Lean.toExpr a, Lean.toExpr bDesc, Lean.toExpr scaleD, Lean.toExpr negA, Lean.toExpr negB, Lean.toExpr transA, Lean.toExpr transB]
    | .wgmmaFence => Lean.mkConst ``Instr.wgmmaFence
    | .wgmmaCommit => Lean.mkConst ``Instr.wgmmaCommit
    | .wgmmaWait n => mkC ``Instr.wgmmaWait #[Lean.toExpr n]
    | .tcAlloc pair dst nCols => mkC ``Instr.tcAlloc #[Lean.toExpr pair, Lean.toExpr dst, Lean.toExpr nCols]
    | .tcDealloc pair taddr nCols => mkC ``Instr.tcDealloc #[Lean.toExpr pair, Lean.toExpr taddr, Lean.toExpr nCols]
    | .tcRelinquish pair => mkC ``Instr.tcRelinquish #[Lean.toExpr pair]
    | .tcMma pair kind d a bDesc idesc enableD disable scales ws => mkC ``Instr.tcMma #[Lean.toExpr pair, Lean.toExpr kind, Lean.toExpr d, Lean.toExpr a, Lean.toExpr bDesc, Lean.toExpr idesc, Lean.toExpr enableD, Lean.toExpr disable, Lean.toExpr scales, Lean.toExpr ws]
    | .tcCommit pair mbar mask => mkC ``Instr.tcCommit #[Lean.toExpr pair, Lean.toExpr mbar, Lean.toExpr mask]
    | .tcCp pair shape taddr sDesc => mkC ``Instr.tcCp #[Lean.toExpr pair, Lean.toExpr shape, Lean.toExpr taddr, Lean.toExpr sDesc]
    | .tcLd shape d taddr split => mkC ``Instr.tcLd #[Lean.toExpr shape, Lean.toExpr d, Lean.toExpr taddr, Lean.toExpr split]
    | .tcSt shape taddr split s => mkC ``Instr.tcSt #[Lean.toExpr shape, Lean.toExpr taddr, Lean.toExpr split, Lean.toExpr s]
    | .tcWait ld => mkC ``Instr.tcWait #[Lean.toExpr ld]
    | .addc sub cin cout t dst a b => mkC ``Instr.addc #[Lean.toExpr sub, Lean.toExpr cin, Lean.toExpr cout, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .lop3 dst a b c lut => mkC ``Instr.lop3 #[Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c, Lean.toExpr lut]
    | .prmt dst a b c => mkC ``Instr.prmt #[Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c]
    | .addx2 sub dst a b => mkC ``Instr.addx2 #[Lean.toExpr sub, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b]
    | .shf left clamp dst a b c => mkC ``Instr.shf #[Lean.toExpr left, Lean.toExpr clamp, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c]
    | .bfi t dst a b pos len => mkC ``Instr.bfi #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr pos, Lean.toExpr len]
    | .brev t dst a => mkC ``Instr.brev #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a]
    | .clz t dst a => mkC ``Instr.clz #[Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a]
    | .bfind t shiftamt dst a => mkC ``Instr.bfind #[Lean.toExpr t, Lean.toExpr shiftamt, Lean.toExpr dst, Lean.toExpr a]
    | .mmaSync shape ty d a b c f16Acc => mkC ``Instr.mmaSync #[Lean.toExpr shape, Lean.toExpr ty, Lean.toExpr d, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c, Lean.toExpr f16Acc]
    | .clusterArrive relaxed => mkC ``Instr.clusterArrive #[Lean.toExpr relaxed]
    | .clusterWait => Lean.mkConst ``Instr.clusterWait
    | .fmax3 m t dst a b c => mkC ``Instr.fmax3 #[Lean.toExpr m, Lean.toExpr t, Lean.toExpr dst, Lean.toExpr a, Lean.toExpr b, Lean.toExpr c]
    | .trap => Lean.mkConst ``Instr.trap
    | .noEffect what => mkC ``Instr.noEffect #[Lean.toExpr what]
    | .bra target => mkC ``Instr.bra #[Lean.toExpr target]
    | .ret => Lean.mkConst ``Instr.ret
  toTypeExpr := Lean.mkConst ``Instr

instance : Lean.ToExpr GInstr where
  toExpr g := mkC ``GInstr.mk #[Lean.toExpr g.guard, Lean.toExpr g.instr, Lean.toExpr g.site, Lean.toExpr g.order, Lean.toExpr g.strong, Lean.toExpr g.strongScope]
  toTypeExpr := Lean.mkConst ``GInstr

private def stmtToExpr : Stmt → Lean.Expr
  | .skip => Lean.mkConst ``Stmt.skip
  | .instr g => mkC ``Stmt.instr #[Lean.toExpr g]
  | .seq s₁ s₂ => mkC ``Stmt.seq #[stmtToExpr s₁, stmtToExpr s₂]
  | .ite c s₁ s₂ => mkC ``Stmt.ite #[Lean.toExpr c, stmtToExpr s₁, stmtToExpr s₂]
  | .doWhile b c => mkC ``Stmt.doWhile #[stmtToExpr b, Lean.toExpr c]

instance : Lean.ToExpr Stmt where
  toExpr := stmtToExpr
  toTypeExpr := Lean.mkConst ``Stmt

/-- Parse PTX source `ptx` at entry `entry` and translate its flat program into a structured `Stmt`. -/
def parseStmt (ptx entry : String) : Except String Stmt := do
  let k ← Frontend.parseEntry ptx entry
  Frontend.Translate.translateE k.prog

/-- Boolean check that `s` equals the structured `Stmt` parsed from `ptx` at `entry`. -/
def stmtFromPtx (ptx entry : String) (s : Stmt) : Bool :=
  match parseStmt ptx entry with
  | .ok s' => Lean.toExpr s' == Lean.toExpr s
  | .error _ => false

open Lean Elab Term Meta in
/-- `stmt_of% ptx entry`: parse `ptx : String` at `entry : String` and elaborate its structured
`Stmt` directly as a concrete Lean term. -/
elab "stmt_of% " ptx:term:max entry:str : term => do
  let ptxExpr ← instantiateMVars (← elabTermEnsuringType ptx (mkConst ``String))
  let src ← unsafe evalExpr String (mkConst ``String) ptxExpr
  match parseStmt src entry.getString with
  | .ok s => pure (toExpr s)
  | .error msg => throwError "stmt_of% {entry.getString}: {msg}"

end PtxSem.Symbolic.Reconstruct.StmtElab
