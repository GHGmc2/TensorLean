import Reconstruct.StepVal
import Reconstruct.GridBridge

/-!
# General Reflective PTX `Stmt → SymStmt` Certifier (`StmtCert`)

Compiles any structured PTX statement `body : Stmt` (straight-line, predicated, or branching)
into its exact concrete symbolic execution summary `SymExecResult` (`regs`, `writes`, `reads`,
`stvBases`, `mayExit`) via a purely computable function `symExecStmt`, and proves **once and for
all** (`symExecStmt_sound`) that whenever `symExecStmt block E initSymRegs0 body = some res`:

- Every thread `(c, i)` of every non-clustered launch `L` satisfying `E.LaunchFits block L`
  satisfies `GridSoundVal.SymStmt (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀
    (readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads) initSymRegs0 body res.regs res.writes res.mayExit`;
- Combined with `stmtIsNoCollAsync body = true`, `threadSim_and_aux_of_symExecStmt` directly
  constructs both `ThreadSim` and `CTAAuxSound` with **zero `sorryAx`**, **zero SMT axioms**,
  and **zero kernel-specific boilerplate**.

Also provides general memory/interval helpers (`disjoint_aligned8_of_covered_apart`,
`writesEvenPaired_of_stv_even`, `stvNoWrap_of_aligned`, `load_packed2_float_of_readsLand`)
for discharging `hfitM0`, `WritesEvenPaired`, `hstv`, and `GridReadsSeeInitial` directly from
`MemSpec.pre` + `ReadsLand` + `WritesLand`.
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.Summary Spec Spec.Lowering Frontend

/-! ## 1. Symbolic Global Reads, Vector Store Bases, Footprint, and `SymStmt` Monotonicity -/

/-- A symbolic global-memory load event emitted by a PTX `ld.global` / `ldv.global` instruction. -/
structure SymGlobalRead where
  guard : SymTerm
  addr  : SymTerm
  width : Width
  deriving Repr, DecidableEq

/-- A vector global-store base record `(addr, width, len)` for checking 64-bit address non-wrap. -/
structure SymStvBase where
  addr  : SymTerm
  width : Width
  len   : Nat
  deriving Repr, DecidableEq

/-- Result of reflective symbolic execution `symExecStmt` over a structured PTX `Stmt`. -/
structure SymExecResult where
  regs      : SymRegs
  writes    : List SymGlobalWrite
  reads     : List SymGlobalRead
  stvBases  : List SymStvBase
  iteGuards : List SymTerm := []
  mayExit   : Bool

/-- Concrete global-memory read footprint induced by a list of symbolic global reads `rs`. -/
def readsFootprint {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜]
    (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (rs : List SymGlobalRead) (a_r : Nat) (w_r : Width) : Prop :=
  ∃ sr ∈ rs,
    sr.guard.evalVal envV M₀ = some (.int 1) ∧
    sr.addr.evalVal envV M₀ = some (.int a_r) ∧
    sr.width = w_r ∧
    a_r % w_r.bytes = 0

/-- Fast-path-free boolean conjunction on `SymTerm` guards. -/
def mkAndSimple (a b : SymTerm) : SymTerm :=
  if a == .const 1 then b else if b == .const 1 then a else .app2 (.pbin .and) a b

theorem evalVal_mkAndSimple_one {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (ha : a.evalVal envV M₀ = some (.int 1)) (hb : b.evalVal envV M₀ = some (.int 1)) :
    (mkAndSimple a b).evalVal envV M₀ = some (.int 1) := by
  unfold mkAndSimple
  split_ifs
  · exact hb
  · exact ha
  · simp [SymTerm.evalVal, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval]

/-- Conjoin a path/instruction guard `g` onto a list of symbolic global reads. -/
def guardReads (g : SymTerm) (rs : List SymGlobalRead) : List SymGlobalRead :=
  rs.map fun sr => { sr with guard := mkAndSimple g sr.guard }

theorem readsFootprint_guardReads {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {g : SymTerm} {rs : List SymGlobalRead}
    (hg : g.evalVal envV M₀ = some (.int 1))
    {a_r : Nat} {w_r : Width}
    (hr : readsFootprint envV M₀ rs a_r w_r) :
    readsFootprint envV M₀ (guardReads g rs) a_r w_r := by
  obtain ⟨sr, hmem, hsr_g, hsr_a, hsr_w, hsr_al⟩ := hr
  exact ⟨{ sr with guard := mkAndSimple g sr.guard }, List.mem_map.mpr ⟨sr, hmem, rfl⟩,
    evalVal_mkAndSimple_one hg hsr_g, hsr_a, hsr_w, hsr_al⟩

theorem readsFootprint_subset {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {rs₁ rs₂ : List SymGlobalRead}
    (hsub : ∀ sr ∈ rs₁, sr ∈ rs₂) {a_r : Nat} {w_r : Width}
    (hr : readsFootprint envV M₀ rs₁ a_r w_r) :
    readsFootprint envV M₀ rs₂ a_r w_r := by
  obtain ⟨sr, hmem, h1, h2, h3, h4⟩ := hr
  exact ⟨sr, hsub sr hmem, h1, h2, h3, h4⟩

/-- Weakening the read footprint `R₁ ⊆ R₂` preserves any `SymStmt` derivation. -/
theorem symStmt_mono_reads {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R₁ R₂ : Nat → Width → Prop} (hsub : ∀ a w, R₁ a w → R₂ a w)
    {r₀ r₁ : SymRegs} {s : Stmt} {ws : List SymGlobalWrite} {e : Bool}
    (h : SymStmt L tid envV M₀ R₁ r₀ s r₁ ws e) :
    SymStmt L tid envV M₀ R₂ r₀ s r₁ ws e := by
  induction h with
  | skip r => exact .skip r
  | instr_pure hnbra hng hbase_eq hstep =>
    exact .instr_pure hnbra hng hbase_eq fun th th' sh sh' hr hbase hstat hreads hge =>
      hstep th th' sh sh' hr hbase hstat (fun a w h1 => hreads a w (hsub a w h1)) hge
  | instr_ret hret => exact .instr_ret hret
  | instr_st hgi hsp hweq hgd haddr => exact .instr_st hgi hsp hweq hgd haddr
  | instr_stv hgi hsp hweq hgd haddr => exact .instr_stv hgi hsp hweq hgd haddr
  | seq hexit _ _ ih1 ih2 => exact .seq hexit ih1 ih2
  | ite_true ht _ ih => exact .ite_true ht ih
  | ite_false hf _ ih => exact .ite_false hf ih
  | ite_merge hb1 hb2 hgd hd1 hd2 hfast _ _ ih1 ih2 => exact .ite_merge hb1 hb2 hgd hd1 hd2 hfast ih1 ih2
  | doWhile_base hf _ ih => exact .doWhile_base hf ih
  | doWhile_step ht _ _ ih1 ih2 => exact .doWhile_step ht ih1 ih2
  | weaken hbase hpost _ ih => exact .weaken hbase hpost ih

/-! ## 2. `defIntVar` and `LaunchFits` Bridges -/

/-- Variables guaranteed to evaluate to an integer (`Val.int z`) for every thread of a launch
satisfying `E.LaunchFits block L`. -/
def defIntVar (E : KernelSummary) : Var → Bool
  | .tid => true
  | .sreg _ => true
  | .sharedWindowHigh => true
  | .param off w => E.params.contains (off, w) && E.isIntParam off w
  | _ => false

theorem launch_cta_param {𝕜 : Type} (L : Launch 𝕜) (c : Nat) :
    (L.cta c).param = L.param := by
  unfold Launch.cta; split_ifs <;> rfl

theorem launch_cta_sharedBase_of_unit_cluster {𝕜 : Type} {L : Launch 𝕜}
    (hcl : L.cluster = ⟨1, 1, 1⟩) (c tid : Nat) :
    (L.cta c).sharedBase tid = 0 := by
  have hcs : L.cluster.size = 1 := by simp [hcl, Dim3.size]
  have hcta : L.cta c = { L with ctaid := L.nctaid.pos c } := by simp [Launch.cta, hcs]
  have hcl' : (L.cta c).clustered = false := by simp [Launch.clustered, hcta, hcl, Dim3.size]
  simp [Launch.sharedBase, hcl']

theorem defTotalInt_of_launchFits {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {E : KernelSummary} {block : Dim3} {L : Launch 𝕜}
    (hL : E.LaunchFits block L) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    DefTotalInt (gridEnvV L E.ntid c i) (defIntVar E) := by
  intro v hv
  cases v with
  | tid =>
    exact ⟨(fun _ _ h => by cases h), ⟨i.val, rfl⟩⟩
  | sharedWindowHigh =>
    exact ⟨(fun _ _ h => by cases h), ⟨L.sharedWindowHigh, rfl⟩⟩
  | sreg sr =>
    refine ⟨(fun _ _ h => by cases h), ?_⟩
    have hnt : L.ntid = some block := hL.1
    cases sr <;> simp [gridEnvV, threadEnv, Launch.sreg, hnt]
  | param off w =>
    simp only [defIntVar, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hv
    obtain ⟨hmem, hint⟩ := hv
    have hpf := KernelSummary.LaunchFits.param_int_of_true (hL.2.2.2.2.2 (off, w) hmem) hint
    have hld := Summary.load_param_of_fits hpf.1
    exact ⟨(fun _ _ h => by cases h), ⟨Summary.paramInt L off w, by simpa [gridEnvV, threadEnv] using hld⟩⟩
  | _ => simp [defIntVar] at hv

theorem paramVal_of_launchFits {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {E : KernelSummary} {block : Dim3} {L : Launch 𝕜}
    (hL : E.LaunchFits block L) {c : Fin L.nctaid.size} {i : Fin E.ntid}
    {off : Nat} {w : Width} (hmem : E.params.contains (off, w) = true)
    {u : Val 𝕜} (hu : gridEnvV L E.ntid c i (.param off w) = some u) :
    (L.cta c.val).param.load off w = some u ∧ u.IntFits w := by
  have hmem' : (off, w) ∈ E.params := by simpa [List.contains_eq_mem] using hmem
  have hld_eq : (L.cta c.val).param.load off w = some u := by
    rw [launch_cta_param]; exact hu
  refine ⟨hld_eq, ?_⟩
  rcases hL.2.2.2.2.2 (off, w) hmem' with ⟨hpf, h0, hlt⟩ | ⟨-, fmt, x, hnum⟩
  · have hld := Summary.load_param_of_fits hpf
    have : MemRead.load L.param off w = some u := hu
    rw [hld, Option.some.injEq] at this
    subst this
    exact ⟨h0, hlt⟩
  · have : MemRead.load L.param off w = some u := hu
    rw [hnum, Option.some.injEq] at this
    subst this
    trivial

/-! ## 3. Pure Computable Single-Instruction Symbolic Stepper (`stepInstrVal`) -/

/-- Purely computable value-level symbolic stepper for non-global-store, non-`bra`, non-`ret`
instructions. Returns `some (r', rs)` where `r'` is the updated `SymRegs` and `rs` is the list of
unguarded global-memory reads performed by the instruction. -/
def stepInstrVal (block : Dim3) (E : KernelSummary) (r : SymRegs) (i : Instr) :
    Option (SymRegs × List SymGlobalRead) :=
  let defV := defIntVar E
  match i with
  | .movSReg d s =>
    if s.width == .w32 then some (r.set B32 d.idx (sregTermBlock block s), []) else none
  | .mov τ d s =>
    some (r.set τ d.idx (r.opnd s), [])
  | .unpack p lo hi s =>
    let x := r.opnd s
    let r1 := match lo with | some d => r.set (.bits p.part) d.idx (SymTerm.mk1 (.lo p) x) | none => r
    let r2 := match hi with | some d => r1.set (.bits p.part) d.idx (SymTerm.mk1 (.hi p) x) | none => r1
    some (r2, [])
  | .pack p d lo hi =>
    if isDataNonIntTerm (r.opnd lo) && isDataNonIntTerm (r.opnd hi) then
      some (r.set (.bits p.whole) d.idx (SymTerm.mk2 (.pack p) (r.opnd lo) (r.opnd hi)), [])
    else none
  | .selp t d a b c =>
    some (r.set (.bits t.width) d.idx (mkSelpSimple (r.opnd c) (r.opnd a) (r.opnd b)), [])
  | .fbin op m t d a b =>
    some (r.set (.bits t.width) d.idx (SymTerm.mk2 (.fbin op m.recorded t) (r.opnd a) (r.opnd b)), [])
  | .ffma m t d a b c =>
    some (r.set (.bits t.width) d.idx (SymTerm.mk3 (.ffma m.recorded t) (r.opnd a) (r.opnd b) (r.opnd c)), [])
  | .ffmaMix m t s d a b c =>
    some (r.set (.bits t.width) d.idx (SymTerm.mk3 (.ffmaMix m.recorded t s) (r.opnd a) (r.opnd b) (r.opnd c)), [])
  | .fun1 op m t d a =>
    some (r.set (.bits t.width) d.idx (SymTerm.mk1 (.fun1 op m.recorded t) (r.opnd a)), [])
  | .fsetp c u _ t p q a b =>
    let lo := SymTerm.mk2 (.fsetp c u t false) (r.opnd a) (r.opnd b)
    let hi := if t.packed then SymTerm.mk2 (.fsetp c u t true) (r.opnd a) (r.opnd b) else SymTerm.mk1 .pnot lo
    let r1 := r.set .pred p.idx lo
    let r2 := match q with | some q' => r1.set .pred q'.idx hi | none => r1
    some (r2, [])
  | .cvtPack t d a b =>
    some (r.set B32 d.idx (SymTerm.mk2 (.cvtPack t) (r.opnd a) (r.opnd b)), [])
  | .cvtToF8x2 f d a b =>
    some (r.set (.bits .w16) d.idx (SymTerm.mk2 (.cvtToF8x2 f) (r.opnd a) (r.opnd b)), [])
  | .cvtFromF8x2 f d a =>
    some (r.set B32 d.idx (SymTerm.mk1 (.cvtFromF8x2 f) (r.opnd a)), [])
  | .cvt irnd m dt st dw sw d a =>
    match dt, st with
    | .int sd dtW, .int ss stW =>
      let out := SymTerm.mk1 (.cvt ss stW sd dtW dw) (r.opnd a)
      if isTotalInt defV (r.opnd a) && !(r.opnd a).dependsOnRun &&
          decide (stW.bits ≤ sw.bits) && isIntOnly defV out then
        some (r.set (.bits dw) d.idx out, [])
      else none
    | _, _ =>
      if decide (st.width.bits ≤ sw.bits) then
        some (r.set (.bits dw) d.idx (SymTerm.mk1 (.cvtData irnd m.recorded dt st dw sw) (r.opnd a)), [])
      else none
  | .ibin op t d a b =>
    let out := SymTerm.mk2 (.ibin op t) (r.opnd a) (r.opnd b)
    if isTotalInt defV (r.opnd a) && isTotalInt defV (r.opnd b) && isIntOnly defV out then
      some (r.set (.bits t.width) d.idx out, [])
    else if (op == .and || op == .or || op == .xor) && t == ⟨.b, .w32⟩ &&
        isScalar32ValTerm (r.opnd a) && isScalar32ValTerm (r.opnd b) then
      some (r.set (.bits t.width) d.idx out, [])
    else none
  | .iun op t d a =>
    let out := SymTerm.mk1 (.iun op t) (r.opnd a)
    if isIntOnly defV out then some (r.set (.bits t.width) d.idx out, []) else none
  | .shl t d a n =>
    let out := SymTerm.mk2 (.shl t) (r.opnd a) (r.opnd n)
    if isTotalInt defV (r.opnd a) && isIntOnly defV out then
      some (r.set (.bits t.width) d.idx out, [])
    else none
  | .shr t d a n =>
    let out := SymTerm.mk2 (.shr t) (r.opnd a) (r.opnd n)
    if isTotalInt defV (r.opnd a) && isIntOnly defV out then
      some (r.set (.bits t.width) d.idx out, [])
    else none
  | .mulWide t d a b =>
    let out := SymTerm.mk2 (.mulWide t) (r.opnd a) (r.opnd b)
    if isIntOnly defV out then some (r.set (.bits t.width.dbl) d.idx out, []) else none
  | .madLo t d a b c =>
    let out := SymTerm.mk3 (.madLo t) (r.opnd a) (r.opnd b) (r.opnd c)
    if isIntOnly defV out then some (r.set (.bits t.width) d.idx out, []) else none
  | .madWide t d a b c =>
    let out := SymTerm.mk3 (.madWide t) (r.opnd a) (r.opnd b) (r.opnd c)
    if isIntOnly defV out then some (r.set (.bits t.width.dbl) d.idx out, []) else none
  | .bfe t d a p l =>
    let out := SymTerm.mk3 (.bfe t) (r.opnd a) (r.opnd p) (r.opnd l)
    if isTotalInt defV (r.opnd a) && isIntOnly defV out then
      some (r.set (.bits t.width) d.idx out, [])
    else none
  | .popc t d a =>
    let out := SymTerm.mk1 (.popc t) (r.opnd a)
    if isIntOnly defV out then some (r.set B32 d.idx out, []) else none
  | .setp c t d a b =>
    let out := SymTerm.mk2 (.setp c t) (r.opnd a) (r.opnd b)
    if isIntOnly defV out then some (r.set .pred d.idx out, []) else none
  | .pbin op d a b =>
    let out := SymTerm.mk2 (.pbin op) (r.opnd a) (r.opnd b)
    if isIntOnly defV out then some (r.set .pred d.idx out, []) else none
  | .pnot d a =>
    let out := SymTerm.mk1 .pnot (r.opnd a)
    if isIntOnly defV out then some (r.set .pred d.idx out, []) else none
  | .cvtaToGlobal d s =>
    if isIntOnly defV (r.opnd s) then some (r.set B64 d.idx (r.opnd s), []) else none
  | .cvtaParam d s =>
    if isIntOnly defV (r.opnd s) then some (r.set B64 d.idx (r.opnd s), []) else none
  | .noEffect _ | .fenceProxyAsync _ =>
    some (r, [])
  | .ld .param t w d a =>
    match r.addr a with
    | .const off =>
      if decide (0 ≤ off) && E.params.contains (off.toNat, t.width) then
        some (r.set (.bits w) d.idx (SymRegs.paramValue t w (.const off) 0), [])
      else none
    | _ => none
  | .ldv .param t w ds a =>
    match r.addr a with
    | .const off =>
      if decide (0 ≤ off) &&
          (List.range ds.length).all fun j => E.params.contains (off.toNat + j * t.width.bytes, t.width) then
        let r' := ds.zipIdx.foldl (fun acc (d, j) => acc.set (.bits w) d.idx (SymRegs.paramValue t w (.const off) j)) r
        some (r', [])
      else none
    | _ => none
  | .ld .global t w d a =>
    if isTotalInt defV (r.addr a) then
      some (r.set (.bits w) d.idx (globalInitCellTerm t w (r.addr a)),
        [⟨.const 1, r.addr a, t.width⟩])
    else none
  | .ldv .global t w ds a =>
    if (ds.length == 1 || ds.length == 2 || ds.length == 4) && isTotalInt defV (r.addr a) then
      let r' := ds.zipIdx.foldl (fun acc (d, j) =>
        acc.set (.bits w) d.idx (globalInitCellTerm t w (vecCellTerm (r.addr a) t j))) r
      let rs := (List.range ds.length).map fun j => ⟨.const 1, vecCellTerm (r.addr a) t j, t.width⟩
      some (r', rs)
    else none
  | _ => none

theorem stepInstrVal_base {block : Dim3} {E : KernelSummary} {r r' : SymRegs}
    {i : Instr} {rs : List SymGlobalRead}
    (h : stepInstrVal block E r i = some (r', rs)) :
    r'.base = r.base := by
  cases i with
  | movSReg _ _ | mov _ _ _ | pack _ _ _ _ | selp _ _ _ _ _ | fbin _ _ _ _ _ _ | ffma _ _ _ _ _ _
  | ffmaMix _ _ _ _ _ _ _ | fun1 _ _ _ _ _ | cvtPack _ _ _ _ | cvtToF8x2 _ _ _ _ | cvtFromF8x2 _ _ _
  | ibin _ _ _ _ _ | iun _ _ _ _ | shl _ _ _ _ | shr _ _ _ _ | mulWide _ _ _ _
  | madLo _ _ _ _ _ | madWide _ _ _ _ _ | bfe _ _ _ _ _ | popc _ _ _ | setp _ _ _ _ _
  | pbin _ _ _ _ | pnot _ _ | cvtaToGlobal _ _ | cvtaParam _ _ | noEffect _ | fenceProxyAsync _ =>
    simp only [stepInstrVal] at h
    try split_ifs at h
    all_goals (cases h; rfl)
  | unpack p lo hi s =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    cases lo <;> cases hi <;> rfl
  | fsetp c u ftz t p q a b =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    cases q <;> rfl
  | cvt irnd m dt st dw sw d a =>
    simp only [stepInstrVal] at h
    cases dt <;> cases st <;> (dsimp only at h; split_ifs at h; cases h; rfl)
  | ld sp t w d a =>
    cases sp with
    | param =>
      simp only [stepInstrVal] at h
      cases haddr : r.addr a <;> rw [haddr] at h <;> dsimp only at h
      · split_ifs at h; cases h; rfl
      all_goals cases h
    | global =>
      simp only [stepInstrVal] at h
      split_ifs at h; cases h; rfl
    | shared | generic => simp [stepInstrVal] at h
  | ldv sp t w ds a =>
    cases sp with
    | param =>
      simp only [stepInstrVal] at h
      cases haddr : r.addr a <;> rw [haddr] at h <;> dsimp only at h
      · split_ifs at h; cases h
        exact SymRegs.base_foldl_set ds.zipIdx (fun (d, j) => (.bits w, d.idx, SymRegs.paramValue t w (.const _) j)) r
      all_goals cases h
    | global =>
      simp only [stepInstrVal] at h
      split_ifs at h; cases h
      exact SymRegs.base_foldl_set ds.zipIdx (fun (d, j) => (.bits w, d.idx, globalInitCellTerm t w (vecCellTerm (r.addr a) t j))) r
    | shared | generic => simp [stepInstrVal] at h
  | _ => simp [stepInstrVal] at h

theorem stepInstrVal_ne_bra_ret {block : Dim3} {E : KernelSummary} {r r' : SymRegs}
    {i : Instr} {rs : List SymGlobalRead}
    (h : stepInstrVal block E r i = some (r', rs)) :
    (∀ tgt, i ≠ .bra tgt) ∧ i ≠ .ret ∧ i.mayWriteGlobal = false := by
  cases i with
  | bra _ | ret | st _ _ _ _ _ | stv _ _ _ _ _ | atom _ _ _ _ _ _ _ | tmaStore _ _ _ _
  | bulkReduce _ _ _ _ _ | bulkStore _ _ _ => simp [stepInstrVal] at h
  | _ => exact ⟨(fun _ h' => by cases h'), (fun h' => by cases h'), rfl⟩

/-- Master single-instruction soundness theorem for `stepInstrVal` (zero `sorry`). -/
theorem stepInstrVal_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {block : Dim3} {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    {c : Fin L.nctaid.size} {i_th : Fin E.ntid}
    {r r' : SymRegs} {instr : Instr} {rs : List SymGlobalRead}
    (hstep : stepInstrVal block E r instr = some (r', rs))
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hr : r.DescribesVal (gridEnvV L E.ntid c i_th) M₀ th.regs)
    (hbase : r.BaseReadsVal (gridEnvV L E.ntid c i_th) M₀ th)
    (hreads : ∀ a_r w_r, readsFootprint (gridEnvV L E.ntid c i_th) M₀ rs a_r w_r →
      sh.global.load a_r w_r = M₀.load a_r w_r)
    (hfitM0 : ∀ a_r w_r, readsFootprint (gridEnvV L E.ntid c i_th) M₀ rs a_r w_r →
      ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hexec : exec (L.cta c.val) i_th.val instr th sh = .next th' sh') :
    r'.DescribesVal (gridEnvV L E.ntid c i_th) M₀ th'.regs := by
  have hvar : DefTotalInt (gridEnvV L E.ntid c i_th) (defIntVar E) :=
    defTotalInt_of_launchFits hL c i_th
  cases instr with
  | movSReg d s =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hw
    cases hstep
    have hsz : block.size = E.ntid := hL.2.1
    let i_b : Fin block.size := ⟨i_th.val, hsz.symm ▸ i_th.isLt⟩
    have henv_eq : gridEnvV L E.ntid c i_th = gridEnvV L block.size c i_b := rfl
    rw [henv_eq] at hr ⊢
    exact step_movSReg_block_val hL.1 hcluster hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1
      hbx hby hbz hbsize hr hexec
  | mov τ d s =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_mov_val (site := 0) hr hbase hexec
  | unpack p lo hi s =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_unpack_val (site := 0) hr hbase hexec
  | pack p d lo hi =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    simp only [Bool.and_eq_true] at hc
    exact step_pack_data_val hr hbase hc.1 hc.2 hexec
  | selp t d a b c' =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_selp_simple_val hr hbase hexec
  | fbin op m t d a b =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_fbin_val (site := 0) hr hbase hexec
  | ffma m t d a b c' =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_ffma_val (site := 0) hr hbase hexec
  | ffmaMix m t s d a b c' =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_ffmaMix_val (site := 0) hr hbase hexec
  | fun1 op m t d a =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_fun1_val (site := 0) hr hbase hexec
  | fsetp cmp u ftz t p q a b =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_fsetp_val (site := 0) hr hbase hexec
  | cvtPack t d a b =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_cvtPack_val (site := 0) hr hbase hexec
  | cvtToF8x2 f d a b =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_cvtToF8x2_val (site := 0) hr hbase hexec
  | cvtFromF8x2 f d a =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_cvtFromF8x2_val (site := 0) hr hbase hexec
  | cvt irnd m dt st dw sw d a =>
    cases dt with
    | int sd dtW =>
      cases st with
      | int ss stW =>
        simp only [stepInstrVal] at hstep
        split_ifs at hstep with hc
        cases hstep
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        exact step_cvt_int_val hvar hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 hr hbase hexec
      | flt tf =>
        simp only [stepInstrVal] at hstep
        split_ifs at hstep with hc
        cases hstep
        simp only [decide_eq_true_eq] at hc
        have hstep_f := step_cvt_float_val (site := 0) (Or.inr rfl) hc hr hbase hexec
        simpa [SymRegs.step] using hstep_f
    | flt tf =>
      simp only [stepInstrVal] at hstep
      split_ifs at hstep with hc
      cases hstep
      simp only [decide_eq_true_eq] at hc
      have hstep_f := step_cvt_float_val (site := 0) (Or.inl rfl) hc hr hbase hexec
      cases st <;> simpa [SymRegs.step] using hstep_f
  | ibin op t d a b =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc1 hc2
    · cases hstep
      simp only [Bool.and_eq_true] at hc1
      exact step_ibin_int_val hvar hr hbase hc1.1.1 hc1.1.2 hc1.2 hexec
    · cases hstep
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc2
      obtain ⟨⟨⟨hop, ht⟩, ha⟩, hb⟩ := hc2
      have hop' : op = .and ∨ op = .or ∨ op = .xor := by
        rcases hop with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rcases ht with rfl
      exact step_ibin_logic32_val hop' hr hbase ha hb hexec
  | iun op t d a =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_iun_int_val hvar.toDefIntSound hr hbase hc hexec
  | shl t d a n =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    simp only [Bool.and_eq_true] at hc
    exact step_shl_int_val hvar hr hbase hc.1 hc.2 hexec
  | shr t d a n =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    simp only [Bool.and_eq_true] at hc
    exact step_shr_int_val hvar hr hbase hc.1 hc.2 hexec
  | mulWide t d a b =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_mulWide_int_val hvar.toDefIntSound hr hbase hc hexec
  | madLo t d a b c' =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_madLo_int_val hvar.toDefIntSound hr hbase hc hexec
  | madWide t d a b c' =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_madWide_int_val hvar.toDefIntSound hr hbase hc hexec
  | bfe t d a p l =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    simp only [Bool.and_eq_true] at hc
    exact step_bfe_int_val hvar hr hbase hc.1 hc.2 hexec
  | popc t d a =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_popc_int_val hvar.toDefIntSound hr hbase hc hexec
  | setp cmp t d a b =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_setp_int_val hvar.toDefIntSound hr hbase hc hexec
  | pbin op d a b =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_pbin_int_val hvar.toDefIntSound hr hbase hc hexec
  | pnot d a =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_pnot_int_val hvar.toDefIntSound hr hbase hc hexec
  | cvtaToGlobal d s =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_cvtaToGlobal_int_val hvar.toDefIntSound hr hbase hc hexec
  | cvtaParam d s =>
    simp only [stepInstrVal] at hstep
    split_ifs at hstep with hc
    cases hstep
    exact step_cvtaParam_int_val hvar.toDefIntSound hr hbase hc hexec
  | noEffect s =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_noEffect_val hr hexec
  | fenceProxyAsync s =>
    simp only [stepInstrVal, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact step_fenceProxyAsync_val hr hexec
  | ld sp t w d a =>
    cases sp with
    | param =>
      simp only [stepInstrVal] at hstep
      cases haddr : r.addr a with
      | const off =>
        rw [haddr] at hstep; dsimp only at hstep
        split_ifs at hstep with hc
        cases hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hstep_p := step_ld_param_at_val hr
          (fun p hp c' hc' => by
            rw [haddr, SymTerm.const.injEq] at hc'; subst hc'
            have heq := addr_evalVal_eq_of_intOnly hvar.toDefIntSound hr hbase
              (by rw [haddr]; rfl) hp (by rw [haddr]; rfl)
            injection heq with heq; omega)
          (fun c' hc' u hu => by
            rw [haddr, SymTerm.const.injEq] at hc'; subst hc'
            exact paramVal_of_launchFits hL hc.2 hu)
          hexec
        simpa [haddr] using hstep_p
      | _ => rw [haddr] at hstep; simp at hstep
    | global =>
      simp only [stepInstrVal] at hstep
      split_ifs at hstep with htot
      cases hstep
      exact step_ld_global_initCell_val hr
        (fun p hp u hu => addr_evalVal_eq_of_intOnly hvar.toDefIntSound hr hbase
          (isIntOnly_of_isTotalInt htot) hp hu)
        (fun p hp hmod => hreads p t.width
          ⟨⟨.const 1, r.addr a, t.width⟩, List.mem_cons_self, rfl,
            addr_evalVal_of_totalInt hvar hr hbase htot hp, rfl, hmod⟩)
        (fun p hp hmod v hv => hfitM0 p t.width
          ⟨⟨.const 1, r.addr a, t.width⟩, List.mem_cons_self, rfl,
            addr_evalVal_of_totalInt hvar hr hbase htot hp, rfl, hmod⟩ v hv)
        hexec
    | shared | generic => simp [stepInstrVal] at hstep
  | ldv sp t w ds a =>
    cases sp with
    | param =>
      simp only [stepInstrVal] at hstep
      cases haddr : r.addr a with
      | const off =>
        rw [haddr] at hstep; dsimp only at hstep
        split_ifs at hstep with hc
        cases hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
        have hstep_p := step_ldv_param_at_val hr
          (fun p hp c' hc' => by
            rw [haddr, SymTerm.const.injEq] at hc'; subst hc'
            have heq := addr_evalVal_eq_of_intOnly hvar.toDefIntSound hr hbase
              (by rw [haddr]; rfl) hp (by rw [haddr]; rfl)
            injection heq with heq; omega)
          (fun c' hc' j hj u hu => by
            rw [haddr, SymTerm.const.injEq] at hc'; subst hc'
            exact paramVal_of_launchFits hL (hc.2 j hj) hu)
          hexec
        simpa [haddr] using hstep_p
      | _ => rw [haddr] at hstep; simp at hstep
    | global =>
      simp only [stepInstrVal] at hstep
      split_ifs at hstep with hc
      cases hstep
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      have hlen : ds.length = 1 ∨ ds.length = 2 ∨ ds.length = 4 := by
        rcases hc.1 with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have htot := hc.2
      have hmem_j : ∀ j < ds.length,
          (⟨.const 1, vecCellTerm (r.addr a) t j, t.width⟩ : SymGlobalRead) ∈
            (List.range ds.length).map (fun j => ⟨.const 1, vecCellTerm (r.addr a) t j, t.width⟩) :=
        fun j hj => List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have hmod_j : ∀ p j, p % (ds.length * t.width.bytes) = 0 → (p + j * t.width.bytes) % t.width.bytes = 0 := by
        intro p j hm
        have hd : t.width.bytes ∣ p := Nat.dvd_trans ⟨ds.length, Nat.mul_comm _ _⟩ (Nat.dvd_of_mod_eq_zero hm)
        obtain ⟨q, rfl⟩ := hd
        rw [show t.width.bytes * q + j * t.width.bytes = t.width.bytes * (q + j) by ring]
        exact Nat.mul_mod_right _ _
      exact step_ldv_global_initCell_val hr
        (fun p hp hmod j hj u hu => by
          have hev := vecCellTerm_evalVal_of_totalInt hvar rfl hr hbase htot hp hlen hmod hj
          rw [hev, Option.some.injEq] at hu; exact hu.symm)
        (fun p hp hmod j hj => hreads (p + j * t.width.bytes) t.width
          ⟨_, hmem_j j hj, rfl,
            vecCellTerm_evalVal_of_totalInt hvar rfl hr hbase htot hp hlen hmod hj, rfl,
            hmod_j p j hmod⟩)
        (fun p hp hmod j hj v hv => hfitM0 (p + j * t.width.bytes) t.width
          ⟨_, hmem_j j hj, rfl,
            vecCellTerm_evalVal_of_totalInt hvar rfl hr hbase htot hp hlen hmod hj, rfl,
            hmod_j p j hmod⟩ v hv)
        hexec
    | shared | generic => simp [stepInstrVal] at hstep
  | _ => simp [stepInstrVal] at hstep

/-! ## 4. Compositional Reflective `Stmt` Symbolic Executor (`symExecStmt`) -/

/-- Purely computable compositional symbolic executor for structured PTX statements `Stmt`. -/
def symExecStmt (block : Dim3) (E : KernelSummary) (r : SymRegs) : Stmt → Option SymExecResult
  | .skip => some ⟨r, [], [], [], [], false⟩
  | .instr gi =>
    let defV := defIntVar E
    let gt := gInstrGuardTerm r gi
    match gi.instr with
    | .ret => some ⟨r, [], [], [], [], true⟩
    | .st .global t w a v =>
      if w == t.width && isTotalPred defV gt && isTotalInt defV (r.addr a) then
        some ⟨r, [⟨gt, r.addr a, t.width, r.opnd v⟩], [], [], [], false⟩
      else none
    | .stv .global t w a vs =>
      if w == t.width && (vs.length == 1 || vs.length == 2 || vs.length == 4) &&
          isTotalPred defV gt && isTotalInt defV (r.addr a) then
        let ws := vs.zipIdx.map fun (v, j) => ⟨gt, vecCellTerm (r.addr a) t j, t.width, r.opnd v⟩
        some ⟨r, ws, [], [⟨r.addr a, t.width, vs.length⟩], [], false⟩
      else none
    | _ =>
      match stepInstrVal block E r gi.instr with
      | none => none
      | some (rStep, rs) =>
        if rs.isEmpty || isTotalPred defV gt then
          some ⟨stepGuardedSimple gt r rStep gi.instr.dsts, [], guardReads gt rs, [], [], false⟩
        else none
  | .seq s₁ s₂ => do
    let o₁ ← symExecStmt block E r s₁
    let o₂ ← symExecStmt block E o₁.regs s₂
    if o₁.mayExit && !o₂.writes.isEmpty then none
    else some ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads,
               o₁.stvBases ++ o₂.stvBases, o₁.iteGuards ++ o₂.iteGuards,
               o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ => do
    let defV := defIntVar E
    let gc := r.guard c
    let o₁ ← symExecStmt block E r s₁
    let o₂ ← symExecStmt block E r s₂
    if o₁.writes.isEmpty && o₂.writes.isEmpty && o₁.mayExit == o₂.mayExit then
      let gs := (if isTotalPred defV gc then [] else [gc]) ++ o₁.iteGuards ++ o₂.iteGuards
      some ⟨mergeSimple gc o₁.regs o₂.regs, [],
            guardReads gc o₁.reads ++ guardReads (SymTerm.mk1 .pnot gc) o₂.reads,
            o₁.stvBases ++ o₂.stvBases, gs, o₁.mayExit⟩
    else none
  | .doWhile _ _ => none

theorem symExecStmt_base {block : Dim3} {E : KernelSummary} :
    ∀ {s : Stmt} {r : SymRegs} {res : SymExecResult},
      symExecStmt block E r s = some res → res.regs.base = r.base
  | .skip, _, _, h => by simp [symExecStmt] at h; subst h; rfl
  | .instr gi, r, res, h => by
    simp only [symExecStmt] at h
    cases hi : gi.instr with
    | ret => rw [hi] at h; simp at h; subst h; rfl
    | st sp t w a v =>
      rw [hi] at h
      cases sp with
      | global => dsimp only at h; split_ifs at h; cases h; rfl
      | shared | param | generic => simp [stepInstrVal] at h
    | stv sp t w a vs =>
      rw [hi] at h
      cases sp with
      | global => dsimp only at h; split_ifs at h; cases h; rfl
      | shared | param | generic => simp [stepInstrVal] at h
    | _ =>
      rw [hi] at h; dsimp only at h
      cases hs : stepInstrVal block E r _ with
      | none => rw [hs] at h; simp at h
      | some p =>
        rcases p with ⟨rStep, rs0⟩
        rw [hs] at h; dsimp only at h
        split_ifs at h; cases h
        exact base_stepGuardedSimple (stepInstrVal_base hs)
  | .seq s₁ s₂, r, res, h => by
    simp only [symExecStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    split_ifs at hfin
    cases hfin
    exact (symExecStmt_base h2).trans (symExecStmt_base h1)
  | .ite c s₁ s₂, r, res, h => by
    simp only [symExecStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    by_cases hc : (o₁.writes.isEmpty && o₂.writes.isEmpty && o₁.mayExit == o₂.mayExit) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hfin
      subst hfin
      exact (base_mergeSimple _ o₁.regs o₂.regs).trans (symExecStmt_base h1)
    · simp only [hc, ↓reduceIte, reduceCtorEq] at hfin
  | .doWhile _ _, _, _, h => by simp [symExecStmt] at h

/-- Helper: when `isTotalPred defV gt = true` and `gt` reads `true`, `gt.evalVal = some (.int 1)`. -/
private theorem guard_evalVal_one_of_holds {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {defV : Var → Bool}
    (hvar : DefTotalInt envV defV) {gt : SymTerm}
    (htot : isTotalPred defV gt = true)
    (hread : ReadsVal envV M₀ .pred gt true) :
    gt.evalVal envV M₀ = some (.int 1) := by
  obtain ⟨b, hb⟩ := evalVal_isBool_of_totalPred M₀ hvar htot
  have h1 := hread (.int (if b then 1 else 0)) hb
  cases b
  · simp at h1
  · exact hb

/-- Helper: if `gt.evalVal = some (.int 0)` then `(mk1 .pnot gt).evalVal = some (.int 1)`. -/
private theorem evalVal_mk1_pnot_one {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {gt : SymTerm}
    (h0 : gt.evalVal envV M₀ = some (.int 0)) :
    (SymTerm.mk1 .pnot gt).evalVal envV M₀ = some (.int 1) := by
  have hmk : (SymTerm.mk1 .pnot gt).evalVal envV M₀ = (SymTerm.app1 .pnot gt).evalVal envV M₀ := by
    cases gt with
    | const z => simp [SymTerm.mk1, SymTerm.evalVal, Fn1.evalVal, Fn1.isData, Fn1.eval]
    | unknown => simp [SymTerm.mk1, SymTerm.evalVal]
    | var _ => rfl
    | app1 f _ => cases f <;> simp [SymTerm.mk1, SymTerm.laneHalf, SymTerm.truncOfZext]
    | app2 f _ _ =>
      cases f with
      | ibin op _ => cases op <;> simp [SymTerm.mk1, SymTerm.halfOfOr]
      | _ => simp [SymTerm.mk1, SymTerm.halfOfPack, SymTerm.laneHalf]
    | app3 f _ _ _ => cases f <;> simp [SymTerm.mk1, SymTerm.laneHalf]
  rw [hmk]
  simp [SymTerm.evalVal, h0, Fn1.evalVal, Fn1.isData, Fn1.eval]

/-- Helper: `vecCellTerm` evaluation directly from a non-wrap bound `p + j * t.width.bytes < 2^64`. -/
private theorem vecCellTerm_evalVal_of_bound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {defV : Var → Bool}
    (hvar : DefTotalInt envV defV) {r : SymRegs} {th : Thread 𝕜}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    {a : Address Space.global.addrTy} (htot : isTotalInt defV (r.addr a) = true)
    {p j : Nat} {t : ITy} (ha : th.addrIn? .global a = some p)
    (hlt : p + j * t.width.bytes < 2 ^ 64) :
    (vecCellTerm (r.addr a) t j).evalVal envV M₀ = some (.int (p + j * t.width.bytes)) := by
  have hA := addr_evalVal_of_totalInt hvar hr hbase htot ha
  unfold vecCellTerm
  by_cases hj0 : j = 0
  · subst hj0; simpa using hA
  · simp only [hj0, ↓reduceIte]
    have hA_eval : (r.addr a).eval (envIntOf envV) = some (p : ℤ) := by
      obtain ⟨z, hz, he⟩ := evalVal_eq_eval_of_isIntOnly hvar.toDefIntSound (isIntOnly_of_isTotalInt htot) hA
      injection hz with hz; subst hz; exact he
    have hmk_eval : (SymTerm.mk2 (.ibin .add ⟨.b, .w64⟩) (r.addr a) (.const (j * t.width.bytes))).eval (envIntOf envV) =
        some ((p + j * t.width.bytes : Nat) : ℤ) := by
      rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)]
      simp only [SymTerm.eval, hA_eval, Option.bind_eq_bind, Option.bind_some, Fn2.eval,
        IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.map_some, Width.bits]
      congr 1
      have hcast : ((p : ℤ) + (j : ℤ) * (t.width.bytes : ℤ)) = ((p + j * t.width.bytes : Nat) : ℤ) := by
        push_cast; rfl
      rw [hcast]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
    exact SymTerm.evalVal_of_eval M₀ (fun _ _ h => envIntOf_some h)
      (fun _ _ _ h => by simp [envIntOf] at h) _ hmk_eval

/-- **Master Reflective `Stmt → SymStmt` Soundness Theorem** (zero `sorry`, completely general):
for ANY statement `s : Stmt`, if `symExecStmt block E r s = some res`, then for every CTA `c` and
thread `i_th` of any non-clustered launch `L` satisfying `E.LaunchFits block L`, `s` satisfies
`GridSoundVal.SymStmt` with read footprint `readsFootprint ... res.reads`! -/
theorem symExecStmt_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {block : Dim3} {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (c : Fin L.nctaid.size) (i_th : Fin E.ntid) :
    ∀ {s : Stmt} {r : SymRegs} {res : SymExecResult},
      symExecStmt block E r s = some res →
      (∀ a_r w_r, readsFootprint (gridEnvV L E.ntid c i_th) M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int (if b then 1 else 0))) →
      SymStmt (L.cta c.val) i_th.val (gridEnvV L E.ntid c i_th) M₀
        (readsFootprint (gridEnvV L E.ntid c i_th) M₀ res.reads)
        r s res.regs res.writes res.mayExit
  | .skip, r, res, h, _, _, _ => by
    simp only [symExecStmt, Option.some.injEq] at h
    subst h
    exact .skip r
  | .instr gi, r, res, h, hfitM0, hstv, _ => by
    have hvar : DefTotalInt (gridEnvV L E.ntid c i_th) (defIntVar E) :=
      defTotalInt_of_launchFits hL c i_th
    simp only [symExecStmt] at h
    cases hi : gi.instr with
    | ret =>
      rw [hi] at h; simp only [Option.some.injEq] at h; subst h
      exact .instr_ret hi
    | st sp t w a v =>
      rw [hi] at h
      cases sp with
      | global =>
        dsimp only at h
        split_ifs at h with hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hweq, hgtot⟩, hatot⟩ := hc
        exact .instr_st hi (Or.inl rfl) hweq
          (fun _ _ => evalVal_isBool_of_totalPred M₀ hvar hgtot)
          (fun th p hr hbase hp => addr_evalVal_of_totalInt hvar hr hbase hatot hp)
      | shared | param | generic => simp [stepInstrVal] at h
    | stv sp t w a vs =>
      rw [hi] at h
      cases sp with
      | global =>
        dsimp only at h
        split_ifs at h with hc
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hweq, _⟩, hgtot⟩, hatot⟩ := hc
        exact .instr_stv hi (Or.inl rfl) hweq
          (fun _ _ => evalVal_isBool_of_totalPred M₀ hvar hgtot)
          (fun th p hr hbase hp j hj => by
            have hA := addr_evalVal_of_totalInt hvar hr hbase hatot hp
            have hp64 : p < 2 ^ 64 := thread_addr?_lt (w := .w64) hp
            have hlt := hstv ⟨r.addr a, t.width, vs.length⟩ List.mem_cons_self p hA hp64 j hj
            exact vecCellTerm_evalVal_of_bound hvar hr hbase hatot hp hlt)
      | shared | param | generic => simp [stepInstrVal] at h
    | _ =>
      rw [hi] at h; dsimp only at h
      cases hs : stepInstrVal block E r gi.instr with
      | none => rw [hi] at hs; rw [hs] at h; simp at h
      | some pair =>
        rcases pair with ⟨rStep, rs0⟩
        rw [← hi] at h
        rw [hs] at h; dsimp only at h
        split_ifs at h with hguard_ok
        cases h
        obtain ⟨hnbra, hnret, hng⟩ := stepInstrVal_ne_bra_ret hs
        have hbase_step := stepInstrVal_base hs
        refine .instr_pure hnbra hng (base_stepGuardedSimple hbase_step) ?_
        intro th th' sh sh' hr hbase hstat hreads hge
        have hstatus_ne : th'.status ≠ .exited := by
          have hseq := execG_status_eq (fun _ _ he => exec_status_eq_of_ne_ret hnret he) hge
          rw [hseq, hstat]; simp
        refine ⟨?_, hstatus_ne⟩
        refine stepGuardedSimple_sound_val (readsVal_gInstrGuard hr gi) hr (fun hp th'' he => ?_) hge
        have hreads0 : ∀ a_r w_r, readsFootprint (gridEnvV L E.ntid c i_th) M₀ rs0 a_r w_r →
            sh.global.load a_r w_r = M₀.load a_r w_r := by
          intro a_r w_r hrf
          rcases Bool.or_eq_true _ _ |>.mp hguard_ok with hemp | hgtot
          · rw [List.isEmpty_iff] at hemp; subst hemp
            obtain ⟨_, hmem, _⟩ := hrf; cases hmem
          · have hg1 : (gInstrGuardTerm r gi).evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int 1) :=
              guard_evalVal_one_of_holds hvar hgtot (by simpa [hp] using readsVal_gInstrGuard hr gi)
            exact hreads a_r w_r (readsFootprint_guardReads hg1 hrf)
        have hfit0 : ∀ a_r w_r, readsFootprint (gridEnvV L E.ntid c i_th) M₀ rs0 a_r w_r →
            ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r := by
          intro a_r w_r hrf v hv
          rcases Bool.or_eq_true _ _ |>.mp hguard_ok with hemp | hgtot
          · rw [List.isEmpty_iff] at hemp; subst hemp
            obtain ⟨_, hmem, _⟩ := hrf; cases hmem
          · have hg1 : (gInstrGuardTerm r gi).evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int 1) :=
              guard_evalVal_one_of_holds hvar hgtot (by simpa [hp] using readsVal_gInstrGuard hr gi)
            exact hfitM0 a_r w_r (readsFootprint_guardReads hg1 hrf) v hv
        exact stepInstrVal_sound hL hcluster hbx hby hbz hbsize hs hr hbase hreads0 hfit0 he
  | .seq s₁ s₂, r, res, h, hfitM0, hstv, hite => by
    simp only [symExecStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    split_ifs at hfin with hbad
    cases hfin
    have hs1 := symExecStmt_sound hL hcluster hbx hby hbz hbsize c i_th h1
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_left _ hb))
      (fun g hg => hite g (List.mem_append_left _ hg))
    have hs2 := symExecStmt_sound hL hcluster hbx hby hbz hbsize c i_th h2
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_right _ hb))
      (fun g hg => hite g (List.mem_append_right _ hg))
    refine .seq (fun he1 sw hmem _ _ => ?_)
      (symStmt_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) hs1)
      (symStmt_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) hs2)
    have hemp : o₂.writes = [] := by
      rw [he1, Bool.true_and, Bool.not_eq_true'] at hbad
      exact List.isEmpty_iff.mp (Bool.eq_true_of_not_eq_false hbad)
    rw [hemp] at hmem; cases hmem
  | .ite c_g s₁ s₂, r, res, h, hfitM0, hstv, hite => by
    have hvar : DefTotalInt (gridEnvV L E.ntid c i_th) (defIntVar E) :=
      defTotalInt_of_launchFits hL c i_th
    simp only [symExecStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    by_cases hc : (o₁.writes.isEmpty && o₂.writes.isEmpty && o₁.mayExit == o₂.mayExit) = true
    swap
    · simp only [hc, ↓reduceIte, reduceCtorEq] at hfin
    simp only [hc, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
    obtain ⟨⟨hw1, hw2⟩, hexit_eq⟩ := hc
    obtain ⟨b, hb⟩ : ∃ b : Bool, (r.guard c_g).evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int (if b then 1 else 0)) := by
      by_cases hgtot : isTotalPred (defIntVar E) (r.guard c_g) = true
      · exact evalVal_isBool_of_totalPred M₀ hvar hgtot
      · exact hite (r.guard c_g) (by simp [hgtot])
    cases b with
    | true =>
      simp only [↓reduceIte] at hb
      have hs1 := symExecStmt_sound hL hcluster hbx hby hbz hbsize c i_th h1
        (fun a w hr v hv => hfitM0 a w
          (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) (readsFootprint_guardReads hb hr)) v hv)
        (fun b' hb' => hstv b' (List.mem_append_left _ hb'))
        (fun g hg => hite g (List.mem_append_left _ (List.mem_append_right _ hg)))
      have hpost : ∀ rf : RegFile 𝕜, o₁.regs.DescribesVal (gridEnvV L E.ntid c i_th) M₀ rf →
          (mergeSimple (r.guard c_g) o₁.regs o₂.regs).DescribesVal (gridEnvV L E.ntid c i_th) M₀ rf :=
        fun rf hrf => describesVal_mergeSimple (p := true)
          (fun u hu => by rw [hb, Option.some.injEq] at hu; exact hu.symm)
          (fun _ => hrf) (fun h' => by cases h')
      have hs1' : SymStmt (L.cta c.val) i_th.val (gridEnvV L E.ntid c i_th) M₀
          (readsFootprint (gridEnvV L E.ntid c i_th) M₀
            (guardReads (r.guard c_g) o₁.reads ++ guardReads (SymTerm.mk1 .pnot (r.guard c_g)) o₂.reads))
          r s₁ o₁.regs [] o₁.mayExit := by
        rw [← hw1]
        exact symStmt_mono_reads (fun _ _ hr =>
          readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) (readsFootprint_guardReads hb hr)) hs1
      exact .weaken (base_mergeSimple _ _ _) hpost (.ite_true hb hs1')
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      have hnot : (SymTerm.mk1 .pnot (r.guard c_g)).evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int 1) :=
        evalVal_mk1_pnot_one hb
      have hs2 := symExecStmt_sound hL hcluster hbx hby hbz hbsize c i_th h2
        (fun a w hr v hv => hfitM0 a w
          (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) (readsFootprint_guardReads hnot hr)) v hv)
        (fun b' hb' => hstv b' (List.mem_append_right _ hb'))
        (fun g hg => hite g (List.mem_append_right _ hg))
      have hpost : ∀ rf : RegFile 𝕜, o₂.regs.DescribesVal (gridEnvV L E.ntid c i_th) M₀ rf →
          (mergeSimple (r.guard c_g) o₁.regs o₂.regs).DescribesVal (gridEnvV L E.ntid c i_th) M₀ rf :=
        fun rf hrf => describesVal_mergeSimple (p := false)
          (fun u hu => by rw [hb, Option.some.injEq] at hu; exact hu.symm)
          (fun h' => by cases h') (fun _ => hrf)
      have hbase2 : (mergeSimple (r.guard c_g) o₁.regs o₂.regs).base = o₂.regs.base := by
        rw [base_mergeSimple, symExecStmt_base h1, ← symExecStmt_base h2]
      have hs2' : SymStmt (L.cta c.val) i_th.val (gridEnvV L E.ntid c i_th) M₀
          (readsFootprint (gridEnvV L E.ntid c i_th) M₀
            (guardReads (r.guard c_g) o₁.reads ++ guardReads (SymTerm.mk1 .pnot (r.guard c_g)) o₂.reads))
          r s₂ o₂.regs [] o₁.mayExit := by
        rw [← hw2, hexit_eq]
        exact symStmt_mono_reads (fun _ _ hr =>
          readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) (readsFootprint_guardReads hnot hr)) hs2
      exact .weaken hbase2 hpost (.ite_false hb hs2')
  | .doWhile _ _, _, _, h, _, _, _ => by simp [symExecStmt] at h

/-! ## 5. One-Shot `ThreadSim` + `CTAAuxSound` Builder from `symExecStmt` -/

/-- Canonical initial symbolic register file at kernel launch (empty map, shared base 0 for
non-clustered CTAs). -/
def initSymRegs0 : SymRegs := {}

theorem initSymRegs0_init_val {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {n : Nat} (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (c : Fin L.nctaid.size) (i : Fin n) (M₀ : Mem 𝕜) (rf : RegFile 𝕜) :
    initSymRegs0.DescribesVal (gridEnvV L n c i) M₀ rf ∧
    initSymRegs0.BaseReadsVal (gridEnvV L n c i) M₀
      { pc := 0, regs := rf, status := .running, sharedBase := (L.cta c.val).sharedBase i.val } := by
  refine ⟨fun τ k => ?_, ?_⟩
  · have hget : initSymRegs0.get τ k = .var (.initReg (tyCode τ) k) := by
      simp [initSymRegs0, SymRegs.get]
    rw [hget]
    cases τ with
    | pred =>
      intro u hu; simp [SymTerm.evalVal, gridEnvV, threadEnv] at hu
    | bits w =>
      apply readsValBits_of_app1_eq
      · intro u hu; simp [SymTerm.evalVal, gridEnvV, threadEnv] at hu
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · intro _; exact ⟨rfl, rfl⟩
      · intro _; exact ⟨rfl, rfl⟩
  · have hsb := launch_cta_sharedBase_of_unit_cluster hcluster c.val i.val
    simp only [initSymRegs0, SymRegs.BaseReadsVal, hsb, Nat.cast_zero]
    refine ⟨readsVal_const_int _ _ .w32 0 ⟨le_refl _, by decide⟩, by decide, ?_⟩
    intro w hw; simp [SymTerm.intWidth?] at hw

/-- Build `ThreadSim` for every CTA and thread directly from a certified `symExecStmt` run on a
collective-free, async-free `body : Stmt`. -/
def simOfSymExec {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {block : Dim3} {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {body : Stmt} {res : SymExecResult}
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (hbody_nc : stmtIsNoCollAsync body = true)
    (hcert : symExecStmt block E initSymRegs0 body = some res)
    (hfitM0 : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) a_r w_r,
      readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads a_r w_r →
      ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hstv : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64)
    (hite : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0)))
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀
      (readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads) res.writes body :=
  withNoCollAsync hbody_nc
    ((symExecStmt_sound hL hcluster hbx hby hbz hbsize c i hcert (hfitM0 c i) (hstv c i) (hite c i)).toThreadSim
      (initSymRegs0_init_val hcluster c i M₀))

/-- Matching `CTAAuxSound` for `simOfSymExec`. -/
def auxOfSymExec {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {block : Dim3} {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {body : Stmt} {res : SymExecResult}
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (hbody_nc : stmtIsNoCollAsync body = true)
    (hcert : symExecStmt block E initSymRegs0 body = some res)
    (hfitM0 : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) a_r w_r,
      readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads a_r w_r →
      ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hstv : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64)
    (hite : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0)))
    (c : Fin L.nctaid.size) :
    CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀
      (fun i => readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads)
      (fun _ => res.writes) body
      (simOfSymExec hL hcluster hbx hby hbz hbsize hbody_nc hcert hfitM0 hstv hite c) :=
  ctaAuxSound_of_noCollAsync hbody_nc fun i =>
    (symExecStmt_sound hL hcluster hbx hby hbz hbsize c i hcert (hfitM0 c i) (hstv c i) (hite c i)).toThreadSim
      (initSymRegs0_init_val hcluster c i M₀)

/-! ## 6. General Memory, Alignment, and Interval Discharge Helpers -/

/-- Any vector store base `p < 2^64` aligned to `b.len * b.width.bytes` (with `b.len ∈ {1, 2, 4}`)
never wraps 64-bit arithmetic at any element `j < b.len`. -/
theorem stvNoWrap_of_aligned {b : SymStvBase} {p : Nat}
    (hlen : b.len = 1 ∨ b.len = 2 ∨ b.len = 4)
    (hp : p < 2 ^ 64) (hal : p % (b.len * b.width.bytes) = 0)
    {j : Nat} (hj : j < b.len) :
    p + j * b.width.bytes < 2 ^ 64 := by
  have hdvd_pow : b.len * b.width.bytes ∣ 2 ^ 64 := by
    rcases hlen with h | h | h <;> cases b.width <;> simp [h, Width.bytes]
  have hdpos : 0 < b.len * b.width.bytes := Nat.mul_pos (by omega) b.width.bytes_pos
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hal
  obtain ⟨m, hm⟩ := hdvd_pow
  have hqm : q < m := by
    have : b.len * b.width.bytes * q < b.len * b.width.bytes * m := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hp_le : p + b.len * b.width.bytes ≤ 2 ^ 64 := by
    have : b.len * b.width.bytes * (q + 1) ≤ b.len * b.width.bytes * m :=
      Nat.mul_le_mul_left _ hqm
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hj_le : j * b.width.bytes + b.width.bytes ≤ b.len * b.width.bytes := by
    have : (j + 1) * b.width.bytes ≤ b.len * b.width.bytes :=
      Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hwpos := b.width.bytes_pos
  omega

/-- Pure interval disjointness from byte coverage: if every byte `y ∈ [a_w, a_w + len_w)` lies in
an output (or output-buffer) cell and every byte `x ∈ [b, b + len_r)` lies in an input cell, then
under `OutputsApart` + `OutputBuffersPlaced` (with no in-place state-view overlap), `[a_w, a_w + len_w)`
and `[b, b + len_r)` are strictly disjoint. -/
theorem disjoint_of_input_output_cover {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {State In Out : Type} {spec : KernelSpec In Out State}
    {params : List Param} {binding : Binding} {stateViews : StateViews}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {layout : Spec.Layout State In Out}
    (hlayout : spec.Layout = some layout)
    (hapart : OutputsApart spec params binding stateViews L M₀)
    (hobuf : OutputBuffersPlaced spec params binding stateViews L M₀)
    (hnostate : ∀ j k, ¬ (j ∈ stateViews.inputs ∧ k ∈ stateViews.outputs))
    {a_w len_w b len_r : Nat} (hw : 0 < len_w) (hr : 0 < len_r)
    (hcovW : ∀ y : Nat, a_w ≤ y → y < a_w + len_w →
      ∃ (k : Nat) (o : TensorLayout (Outcome State In Out)), layout.outputs[k]? = some o ∧
        ∃ (p : ℤ) (w_p : Width),
          ((∃ e : o.shape.Index, o.CellAt params binding L M₀ e p w_p) ∨
           o.BufferCell params binding L p w_p) ∧
          p ≤ (y : ℤ) ∧ (y : ℤ) < p + w_p.bytes)
    (hcovR : ∀ x : Nat, b ≤ x → x < b + len_r →
      ∃ (j : Nat) (v : TensorLayout (State × In)), layout.inputs[j]? = some v ∧
        ∃ (e : v.shape.Index), ∃ (q : ℤ) (w_q : Width),
          v.CellAt params binding L M₀ e q w_q ∧
          q ≤ (x : ℤ) ∧ (x : ℤ) < q + w_q.bytes) :
    a_w + len_w ≤ b ∨ b + len_r ≤ a_w := by
  by_contra h
  have h1 : b < a_w + len_w ∧ a_w < b + len_r := by omega
  set x := max a_w b
  have hxW : a_w ≤ x ∧ x < a_w + len_w := ⟨Nat.le_max_left _ _, by omega⟩
  have hxR : b ≤ x ∧ x < b + len_r := ⟨Nat.le_max_right _ _, by omega⟩
  obtain ⟨k, o, ho, p, w_p, hcellW, hp1, hp2⟩ := hcovW x hxW.1 hxW.2
  obtain ⟨j, v, hv, e_v, q, w_q, hcellR, hq1, hq2⟩ := hcovR x hxR.1 hxR.2
  have hdisj : p + w_p.bytes ≤ q ∨ q + w_q.bytes ≤ p := by
    rcases hcellW with ⟨e_o, hco⟩ | hbo
    · exact (hapart layout hlayout k o ho e_o p w_p hco).1 j v hv (hnostate j k) e_v q w_q hcellR
    · exact (((hobuf layout hlayout k o ho).1 p w_p hbo).2.1 j v hv (hnostate j k)).1 e_v q w_q hcellR
  rcases hdisj with hd | hd <;> omega

/-- Every byte in `[a_w, a_w + w.bytes)` of an enabled write `w ∈ E.writes` is covered by an
output cell or output buffer cell, directly from `WritesLand` and `MemSpec.pre`. -/
theorem bytes_covered_by_outputCells_of_writeLands {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {sz : Sizes} {s : State sz} {i_in : In sz}
    (hpre_sz : (LoweredSpec.of (spec sz) params binding L).pre s i_in M₀)
    {layout : Spec.Layout (State sz) (In sz) (Out sz)}
    (hlayout : (spec sz).Layout = some layout)
    {w : WriteSummary} (hw : w ∈ E.writes)
    {c : Fin L.nctaid.size} {i_th : Fin E.ntid} {a_w : Nat}
    (hguard : w.guard.holdsIn (gridEnvV L E.ntid c i_th) M₀)
    (haddr : w.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int a_w)) :
    ∀ y : Nat, a_w ≤ y → y < a_w + w.bytes →
      ∃ (k : Nat) (o : TensorLayout (Outcome (State sz) (In sz) (Out sz))), layout.outputs[k]? = some o ∧
        ∃ (p : ℤ) (w_p : Width),
          ((∃ e : o.shape.Index, o.CellAt params binding L M₀ e p w_p) ∨
           o.BufferCell params binding L p w_p) ∧
          p ≤ (y : ℤ) ∧ (y : ℤ) < p + w_p.bytes := by
  have hgrid : Summary.InGrid L E.ntid (L.nctaid.pos c.val) i_th.val := inGrid_of_fin c i_th
  have haddr_int : w.addr.evalIntS (threadEnv L (L.nctaid.pos c.val) i_th.val) M₀ = some (a_w : ℤ) := by
    rw [evalInt_eq_some_iff]; exact haddr
  dsimp only [MemSpec.of, KernelSummary.WritesLand, KernelSummary.WriteLands] at hland
  obtain ⟨view, hview, f_layout, hf, idx_w, _, start, hstart, hspan, hcellw, hrunW⟩ :=
    hland L M₀ sz s i_in hL hpre.2.2.1 hpre_sz w hw (L.nctaid.pos c.val) i_th.val hgrid hguard layout hlayout
  have hsb : start = (a_w : ℤ) := by
    dsimp only [SymTerm.evalIntS] at haddr_int
    rw [haddr_int, Option.some.injEq] at hstart; exact hstart.symm
  subst hsb
  have hmem_sz := hpre.2.2.2.2.2 sz s i_in hpre_sz
  have hin : view ∈ layout.outputs := List.mem_of_getElem? hview
  have hinm := (hmem_sz.1 layout hlayout).2 view hin f_layout hf
  have hcellk : ∀ k < w.span, ∃ (p : ℤ) (w_t : Width),
      (a_w : ℤ) = (p - k * w_t.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + w_t.bytes ≤ 2 ^ 64 ∧
      w.span * w_t.bytes = w.bytes ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
      ((∃ e : view.shape.Index, view.CellAt params binding L M₀ e p w_t) ∨
        view.BufferCell params binding L p w_t) := by
    intro k hk
    rcases hrunW with hrunW | ⟨-, hpad⟩
    · obtain ⟨hshape, hat⟩ := hrunW k hk
      obtain ⟨e, he⟩ := hshape.exists_toInts
      obtain ⟨p, target, w_t, heval, hw_t, hbytes, hsk, hal_k⟩ := hat e he
      obtain ⟨h0, hlt⟩ := hinm e p target w_t heval hw_t
      exact ⟨p, w_t, hsk, h0, hlt, hbytes, hal_k, Or.inl ⟨e, f_layout, hf, target, heval, hw_t⟩⟩
    · obtain ⟨-, p, w_t, hcell, hbytes, hsk, hal_k, -⟩ := hpad k hk
      obtain ⟨h0, hlt⟩ := ((hmem_sz.2.2.2.2.2.2 layout hlayout w.elem.view view hview).1 p w_t hcell).1
      exact ⟨p, w_t, hsk, h0, hlt, hbytes, hal_k, Or.inr hcell⟩
  obtain ⟨p₀, w_t, hs₀, h0₀, hlt₀, hbytes, halign₀, _⟩ := hcellk 0 hspan
  have hst : (a_w : ℤ) = p₀ :=
    (Summary.run_places hspan hcellw hspan hbytes ⟨h0₀, hlt₀⟩ ⟨h0₀, hlt₀⟩ hs₀ hs₀ halign₀).1
  intro y hy1 hy2
  have hy_lt : y - a_w < w.span * w_t.bytes := by omega
  set k := (y - a_w) / w_t.bytes
  have hk : k < w.span := (Nat.div_lt_iff_lt_mul w_t.bytes_pos).mpr hy_lt
  obtain ⟨p, w_t', hsk, h0, hlt, hbytes', -, hcov⟩ := hcellk k hk
  have hwt : w_t' = w_t := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan (hbytes'.trans hbytes.symm))
  subst hwt
  obtain ⟨-, hp⟩ := Summary.run_places hspan hcellw hk hbytes ⟨h0₀, hlt₀⟩ ⟨h0, hlt⟩ hs₀ hsk halign₀
  have h1 : k * w_t'.bytes ≤ y - a_w := Nat.div_mul_le_self _ _
  have h2 : y - a_w < k * w_t'.bytes + w_t'.bytes := Nat.lt_div_mul_add w_t'.bytes_pos
  have hp' : p = (a_w : ℤ) + ((k * w_t'.bytes : Nat) : ℤ) := by rw [hp, ← hst]; push_cast; ring
  exact ⟨w.elem.view, view, hview, p, w_t', hcov, by omega, by omega⟩

/-- Every byte in `[a_r, a_r + r.width.bytes)` of a live read `r ∈ w.reads` is covered by an
input cell (`v.CellAt`), directly from `ReadsLand` and `MemSpec.pre`. -/
theorem bytes_covered_by_inputCells_of_readLands {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {sz : Sizes} {s : State sz} {i_in : In sz}
    (hpre_sz : (LoweredSpec.of (spec sz) params binding L).pre s i_in M₀)
    {layout : Spec.Layout (State sz) (In sz) (Out sz)}
    (hlayout : (spec sz).Layout = some layout)
    {w : WriteSummary} (hw : w ∈ E.writes)
    {r : ValueRead} (hr : r ∈ w.reads)
    {c : Fin L.nctaid.size} {i_th : Fin E.ntid} {a_r : Nat}
    (hguard : w.guard.holdsIn (gridEnvV L E.ntid c i_th) M₀)
    (hcond : r.cond.holdsIn (gridEnvV L E.ntid c i_th) M₀)
    (haddr : r.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int a_r)) :
    ∀ x : Nat, a_r ≤ x → x < a_r + r.width.bytes →
      ∃ (j : Nat) (v : TensorLayout (State sz × In sz)), layout.inputs[j]? = some v ∧
        ∃ (e : v.shape.Index), ∃ (q : ℤ) (w_q : Width),
          v.CellAt params binding L M₀ e q w_q ∧
          q ≤ (x : ℤ) ∧ (x : ℤ) < q + w_q.bytes := by
  have hgrid : Summary.InGrid L E.ntid (L.nctaid.pos c.val) i_th.val := inGrid_of_fin c i_th
  have haddr_int : r.addr.evalIntS (threadEnv L (L.nctaid.pos c.val) i_th.val) M₀ = some (a_r : ℤ) := by
    rw [evalInt_eq_some_iff]; exact haddr
  dsimp only [MemSpec.of, KernelSummary.ReadsLand, KernelSummary.WriteReadsLand] at hreads
  obtain ⟨view', hv', f', hf'', idx_r, _, start', hstart', hrspan, hrunr⟩ :=
    hreads L M₀ sz s i_in hL hpre.2.2.1 hpre_sz w hw r hr (L.nctaid.pos c.val) i_th.val hgrid hguard hcond layout hlayout
  have hsb : start' = (a_r : ℤ) := by
    dsimp only [SymTerm.evalIntS] at haddr_int
    rw [haddr_int, Option.some.injEq] at hstart'; exact hstart'.symm
  subst hsb
  have hmem_sz := hpre.2.2.2.2.2 sz s i_in hpre_sz
  have hin' : view' ∈ layout.inputs := List.mem_of_getElem? hv'
  have hinm := (hmem_sz.1 layout hlayout).1 view' hin' f' hf''
  have hspan_pos : 0 < r.span := by omega
  obtain ⟨hshape₀, hat₀⟩ := hrunr 0 hspan_pos
  obtain ⟨e₀, he₀⟩ := hshape₀.exists_toInts
  obtain ⟨q₀, t₀, w₀, heval₀, hw₀, hbytes₀, hsq₀, hal₀⟩ := hat₀ e₀ he₀
  obtain ⟨hq0, hqlt0⟩ := hinm e₀ q₀ t₀ w₀ heval₀ hw₀
  have hal₀' : r.span = 1 ∨ (q₀ - 0 * w₀.bytes) % r.width.bytes = 0 := by
    rcases hal₀ with h | ⟨h, -⟩; exacts [.inl h, .inr h]
  have hst : (a_r : ℤ) = q₀ :=
    (Summary.run_places_of_width hspan_pos hspan_pos hbytes₀
      ⟨hq0, hqlt0⟩ ⟨hq0, hqlt0⟩ hsq₀ hsq₀ hal₀').1
  intro x hx1 hx2
  have hx_lt : x - a_r < r.span * w₀.bytes := by omega
  set k := (x - a_r) / w₀.bytes
  have hk : k < r.span := (Nat.div_lt_iff_lt_mul w₀.bytes_pos).mpr hx_lt
  obtain ⟨hshape_k, hat_k⟩ := hrunr k hk
  obtain ⟨e_k, he_k⟩ := hshape_k.exists_toInts
  obtain ⟨q_k, t_k, w_k, heval_k, hw_k, hbytes_k, hsq_k, _⟩ := hat_k e_k he_k
  have hwk : w_k = w₀ := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan_pos (hbytes_k.trans hbytes₀.symm))
  subst hwk
  obtain ⟨hqk0, hqklt⟩ := hinm e_k q_k t_k w_k heval_k hw_k
  obtain ⟨-, hqk⟩ := Summary.run_places_of_width hspan_pos hk hbytes₀
    ⟨hq0, hqlt0⟩ ⟨hqk0, hqklt⟩ hsq₀ hsq_k hal₀'
  have h1 : k * w_k.bytes ≤ x - a_r := Nat.div_mul_le_self _ _
  have h2 : x - a_r < k * w_k.bytes + w_k.bytes := Nat.lt_div_mul_add w_k.bytes_pos
  have hqk' : q_k = (a_r : ℤ) + ((k * w_k.bytes : Nat) : ℤ) := by rw [hqk, ← hst]; push_cast; ring
  exact ⟨r.elem.view, view', hv', e_k, q_k, w_k, ⟨f', hf'', t_k, heval_k, hw_k⟩, by omega, by omega⟩

/-- **Unconditional Packed-Float Load & `IntFits` Theorem**: for ANY packed 2-element read
(`r.span = 2`) backed by `ReadsLand` + `MemSpec.pre` + `CellsDisjoint M₀`, the load at `a_r`
is aligned, succeeds with `some (.pair (.num f₀ x₀) (.num f₁ x₁))`, AND satisfies `v.IntFits r.width`
with **zero extra hypotheses on `M₀`**! -/
theorem load_packed2_float_of_readLands {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hL : E.LaunchFits block L)
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hcells : MemRead.CellsDisjoint M₀)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {w : WriteSummary} (hw : w ∈ E.writes)
    {r : ValueRead} (hr : r ∈ w.reads) (hsp2 : r.span = 2)
    {c : Fin L.nctaid.size} {i_th : Fin E.ntid} {a_r : Nat}
    (hguard : w.guard.holdsIn (gridEnvV L E.ntid c i_th) M₀)
    (hcond : r.cond.holdsIn (gridEnvV L E.ntid c i_th) M₀)
    (haddr : r.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int a_r)) :
    a_r % r.width.bytes = 0 ∧
    (∃ f₀ f₁ x₀ x₁, M₀.load a_r r.width = some (.pair (.num f₀ x₀) (.num f₁ x₁))) ∧
    (∀ v, M₀.load a_r r.width = some v → v.IntFits r.width) := by
  obtain ⟨-, -, hspec, -, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  obtain ⟨layout, hlayout, hins, -⟩ := hforms sz₀
  dsimp only [MemSpec.of, MemSpec.HasViewForms] at hlayout hins
  have hgrid : Summary.InGrid L E.ntid (L.nctaid.pos c.val) i_th.val := inGrid_of_fin c i_th
  have haddr_int : r.addr.evalIntS (threadEnv L (L.nctaid.pos c.val) i_th.val) M₀ = some (a_r : ℤ) := by
    rw [evalInt_eq_some_iff]; exact haddr
  dsimp only [MemSpec.of, KernelSummary.ReadsLand, KernelSummary.WriteReadsLand] at hreads
  obtain ⟨view', hv', f', hf'', idx', hidx', start', hstart', -, hrunr⟩ :=
    hreads L M₀ sz₀ s₀ i₀ hL hspec hpre₀ w hw r hr (L.nctaid.pos c.val) i_th.val hgrid hguard hcond layout hlayout
  have hsb : start' = (a_r : ℤ) := by
    dsimp only [SymTerm.evalIntS] at haddr_int
    rw [haddr_int, Option.some.injEq] at hstart'; exact hstart'.symm
  subst hsb
  have hin' : view' ∈ layout.inputs := List.mem_of_getElem? hv'
  have hinm := ((hmem sz₀ s₀ i₀ hpre₀).1 layout hlayout).1 view' hin' f' hf''
  obtain ⟨hshape₀, hat₀⟩ := hrunr 0 (by omega)
  obtain ⟨e₀, he₀⟩ := hshape₀.exists_toInts
  obtain ⟨q₀, t₀, w₀, heval₀, hw₀, hbytes₀, hsq₀, hal₀⟩ := hat₀ e₀ he₀
  obtain ⟨hshape₁, hat₁⟩ := hrunr 1 (by omega)
  obtain ⟨e₁, he₁⟩ := hshape₁.exists_toInts
  obtain ⟨q₁, t₁, w₁, heval₁, hw₁, hbytes₁, hsq₁, hal₁⟩ := hat₁ e₁ he₁
  have hw10 : w₀ = w₁ := width_eq_of_bytes (by rw [hsp2] at hbytes₀ hbytes₁; omega)
  rcases hw10 with rfl
  obtain ⟨hq0, hqlt0⟩ := hinm e₀ q₀ t₀ w₀ heval₀ hw₀
  obtain ⟨hq1, hqlt1⟩ := hinm e₁ q₁ t₁ w₀ heval₁ hw₁
  rcases hal₀ with h | ⟨hal_r, ⟨f₀, rfl⟩, x₀, hx₀⟩
  · omega
  rcases hal₁ with h | ⟨-, ⟨f₁, rfl⟩, x₁, hx₁⟩
  · omega
  obtain ⟨hsq_eq, hq1_eq⟩ := Summary.run_places_of_width (by omega)
    (by omega : 1 < r.span) hbytes₀ ⟨hq0, hqlt0⟩ ⟨hq1, hqlt1⟩ hsq₀ hsq₁ (.inr hal_r)
  have hpre_exact : ∀ (e : view'.shape.Index) (q : ℤ) (F : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜),
      eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer q (.float F)) →
      (⌞(view'.tensor (s₀, i₀))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x) →
      SrcValue.Same (read M₀ q (.float F)) (some (.real x)) := by
    intro e q F x hev hx
    have hlow := hpre₀
    dsimp only [LoweredSpec.of] at hlow
    rw [hlayout] at hlow
    simp only [lower] at hlow
    have hv_in := hlow.2 view' hin'
    rw [hins view' hin', Tolerance.holds_none] at hv_in
    have hve := hv_in e
    have habs : Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s₀, i₀))[e] = false :=
      absent_eq_false_of_srcValue_some hx
    dsimp only [getElem] at hev habs hx ⊢
    simp only [hf'', getElem, deref, habs, Bool.false_eq_true, ↓reduceIte, hev, hx, Tolerance.ElemHolds] at hve
    exact hve
  have hl₀ := Summary.load_of_same_float hw₀ (hpre_exact e₀ q₀ f₀ x₀ heval₀ hx₀)
  have hl₁ := Summary.load_of_same_float hw₁ (hpre_exact e₁ q₁ f₁ x₁ heval₁ hx₁)
  have hd : w₀.double? = some r.width :=
    Summary.double_of_bytes (by rw [hsp2] at hbytes₀; omega)
  have hhalf : r.width.half? = some w₀ := by
    clear * - hd
    cases w₀ <;> cases hrw : r.width <;> simp [hrw, Width.double?, Width.half?] at hd ⊢
  have ha_eq : (a_r : ℤ) = q₀ := by
    have := (Summary.run_places_of_width (by omega)
      (by omega : 0 < r.span) hbytes₀ ⟨hq0, hqlt0⟩ ⟨hq0, hqlt0⟩ hsq₀ hsq₀ (.inr hal_r)).1
    exact this
  have hal_nat : a_r % r.width.bytes = 0 := by
    have h1 := Summary.toNat_emod_eq_zero hq0 (by simpa using hal_r)
    have hq0_nat : q₀.toNat = a_r := by omega
    rwa [hq0_nat] at h1
  have hload : M₀.load a_r r.width = some (.pair (.num f₀ x₀) (.num f₁ x₁)) := by
    have h0' : MemRead.load M₀ a_r w₀ = some (.num f₀ x₀) := by
      rw [show a_r = q₀.toNat by omega]; exact hl₀.2
    have h1' : MemRead.load M₀ (a_r + w₀.bytes) w₀ = some (.num f₁ x₁) := by
      rw [show a_r + w₀.bytes = q₁.toNat by omega]; exact hl₁.2
    exact MemRead.load_double_of_halves hcells hd hal_nat h0' h1'
  refine ⟨hal_nat, ⟨f₀, f₁, x₀, x₁, hload⟩, fun v hv => ?_⟩
  rw [hload, Option.some.injEq] at hv; subst hv
  exact ⟨w₀, hhalf, trivial, trivial⟩

end PtxSem.Symbolic.Reconstruct.StmtCert
