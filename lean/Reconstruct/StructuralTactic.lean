import Reconstruct.StructuralReplay

/-!
# General DAG-Memoizing Structural Replay Tactics (`Reconstruct.StructuralTactic`)

Kernel-independent, zero-`Check`, zero-SMT `ProofCore` metaprogramming tactics that replay
`SymTerm` DAG evaluations (`evalInt`, `EvalMod`, `HoldsIn`, `ViewElem.indicesAt`) in **O(|DAG|)**
linear time without exponential unfolding of shared `def t0 ... tN : SymTerm` bindings:

- `structural_eval_dag`: evaluates the `SymTerm` on the LHS of an `evalInt env M t = some _` or
  `EvalMod w env M t _` goal in O(|DAG|) time and closes/simplifies it to pure `ℤ` arithmetic.
- `structural_eval_guard h`: splits `h : HoldsIn env M g` over `pbin .and` (unfolding shared
  DAG definitions), evaluates each conjunct in O(|DAG|) time, and adds the pure `ℤ` / `Prop` facts
  to the local context.
- `structural_eval_indices`: closes `ViewElem.indicesAt e env M = some _` via O(|DAG|) replay.

Lives strictly inside `ProofCore` (zero `Check.*`, zero SMT, zero `sorryAx`, zero `native_decide`).
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.StructuralTactic

open Lean Meta Elab Tactic
open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay

/-! ## 1. Internal DAG Evaluation State & Helpers -/

structure DagRes where
  exact? : Option (Expr × Expr) := none           -- (val : ℤ, proof : evalInt env M t = some val)
  mod?   : Option (Nat × Expr × Expr) := none     -- (w, val : ℤ, proof : EvalMod w env M t val)

structure DagCtx where
  env : Expr
  mem : Expr

structure DagState where
  goal     : MVarId
  memo     : Std.HashMap Expr DagRes := {}
  ctxExact : Std.HashMap Expr (Expr × Expr) := {}
  ctxMod   : Std.HashMap Expr (Nat × Expr × Expr) := {}
  ctxLoads : Array (Expr × Expr × Expr × Expr) := #[]
  nextId   : Nat := 0

abbrev DagM := ReaderT DagCtx (StateRefT DagState TermElabM)

private partial def isIntLit? (e : Expr) : MetaM (Option ℤ) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return some (n : ℤ)
  if let some n := e.nat? then return some (n : ℤ)
  match_expr e with
  | Int.ofNat n =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (k : ℤ)
    if let some k := n.nat? then return some (k : ℤ)
    return none
  | Int.negSucc n =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (Int.negSucc k)
    if let some k := n.nat? then return some (Int.negSucc k)
    return none
  | OfNat.ofNat _ n _ =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (k : ℤ)
    if let some k := n.nat? then return some (k : ℤ)
    return none
  | Neg.neg _ _ a =>
    return (← isIntLit? a).map (- ·)
  | _ => return none

private def widthBitsOfExpr? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if e.isConstOf ``Width.w8 then return some 8
  if e.isConstOf ``Width.w16 then return some 16
  if e.isConstOf ``Width.w32 then return some 32
  if e.isConstOf ``Width.w64 then return some 64
  if e.isConstOf ``Width.w128 then return some 128
  return none

private def ityParts? (e : Expr) : MetaM (Option (Expr × Expr × Nat)) := do
  let e ← whnf e
  match_expr e with
  | ITy.mk bas w =>
    let some bits ← widthBitsOfExpr? w | return none
    return some (bas, w, bits)
  | _ => return none

private def lowMaskBits? (w : Nat) (m : ℤ) : Option Nat := Id.run do
  if m < 0 then return none
  let mut p : ℤ := 1
  for k in [0 : w + 1] do
    if m == p - 1 then return some k
    p := p * 2
  return none

private def highMaskBits? (w : Nat) (m : ℤ) : Option Nat := Id.run do
  let pw : ℤ := (2 : ℤ) ^ w
  let mut p : ℤ := 2
  for k in [1 : w] do
    if m == pw - p then return some k
    p := p * 2
  return none

private def shiftedMaskBits? (w : Nat) (m : ℤ) : Option (Nat × Nat) := Id.run do
  if m ≤ 0 then return none
  let mut q : ℤ := m
  let mut s : Nat := 0
  while q % 2 == 0 && s < w do
    q := q / 2
    s := s + 1
  if s == 0 then return none
  if let some k := lowMaskBits? (w - s) q then
    if s + k ≤ w then return some (s, k)
  return none

private def runTacticSilent (m : Expr) (tac : TSyntax `tactic) : MetaM (Option Expr) := do
  let saved ← saveState
  let savedLog ← Core.getMessageLog
  try
    Core.setMessageLog {}
    let (rem, _) ← Elab.runTactic m.mvarId! tac
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog savedLog
    if rem.isEmpty && !hasErr then
      let prf ← instantiateMVars m
      if !prf.hasSorry then
        return some prf
    saved.restore
    return none
  catch _ =>
    Core.setMessageLog savedLog
    saved.restore
    return none

private partial def tryProveOmega (g : MVarId) (ty : Expr) : MetaM (Option Expr) := do
  g.withContext do
    let m ← mkFreshExprMVar ty .syntheticOpaque
    if let some prf ← runTacticSilent m (← `(tactic| (
        try simp only [Width.bits, Nat.reduceSub, Int.reducePow, Cmp.eval, decide_eq_true_eq,
          Bool.and_eq_true, Bool.or_eq_true, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and,
          Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and, beq_iff_eq, beq_self_eq_true,
          ite_true, ite_false, ↓reduceIte, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one]
        all_goals (first | omega | (split_ifs <;> omega))))) then
      return some prf
    -- Fast structural fallback for non-linear variable divisor `a / b` and `a % b` bounds
    match_expr ty with
    | LE.le _ _ lo rhs =>
      match_expr rhs with
      | HDiv.hDiv _ _ _ _ a b =>
        if let (some hlo, some ha, some hb) :=
            (← tryProveOmega g (← mkAppM ``LE.le #[lo, toExpr (0 : ℤ)]),
             ← tryProveOmega g (← mkAppM ``LE.le #[toExpr (0 : ℤ), a]),
             ← tryProveOmega g (← mkAppM ``LE.le #[toExpr (0 : ℤ), b])) then
          let hdiv ← mkAppM ``Int.ediv_nonneg #[ha, hb]
          return some (← mkAppM ``le_trans #[hlo, hdiv])
      | HMod.hMod _ _ _ _ a b =>
        if let (some hlo, some hne) :=
            (← tryProveOmega g (← mkAppM ``LE.le #[lo, toExpr (0 : ℤ)]),
             ← tryProveOmega g (← mkAppM ``Ne #[b, toExpr (0 : ℤ)])) then
          let hmod ← mkAppM ``Int.emod_nonneg #[a, hne]
          return some (← mkAppM ``le_trans #[hlo, hmod])
      | _ => pure ()
    | LT.lt _ _ lhs hi =>
      match_expr lhs with
      | HDiv.hDiv _ _ _ _ a b =>
        if let (some ha, some hlt) :=
            (← tryProveOmega g (← mkAppM ``LE.le #[toExpr (0 : ℤ), a]),
             ← tryProveOmega g (← mkAppM ``LT.lt #[a, hi])) then
          let hle ← mkAppM ``Int.ediv_le_self #[b, ha]
          return some (← mkAppM ``lt_of_le_of_lt #[hle, hlt])
      | HMod.hMod _ _ _ _ a b =>
        if let (some hb0, some hle) :=
            (← tryProveOmega g (← mkAppM ``LT.lt #[toExpr (0 : ℤ), b]),
             ← tryProveOmega g (← mkAppM ``LE.le #[b, hi])) then
          let hmod ← mkAppM ``Int.emod_lt_of_pos #[a, hb0]
          return some (← mkAppM ``lt_of_lt_of_le #[hmod, hle])
      | _ => pure ()
    | _ => pure ()
    return none

private def tryProveDecide (g : MVarId) (ty : Expr) : MetaM (Option Expr) := do
  g.withContext do
    let m ← mkFreshExprMVar ty .syntheticOpaque
    runTacticSilent m (← `(tactic| decide))

private def noteProof (hint : String) (prf : Expr) : DagM Expr := do
  let st ← get
  let nm := Name.mkSimple s!"_dag_{hint}_{st.nextId}"
  let (fv, g') ← st.goal.withContext do
    let ty ← inferType prf
    st.goal.note nm prf ty
  set { st with goal := g', nextId := st.nextId + 1 }
  return mkFVar fv

private def harvestContext (ctx : DagCtx) (g : MVarId) : MetaM DagState := do
  g.withContext do
    let mut st : DagState := { goal := g }
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``EvalMod then
        let args := ty.getAppArgs
        if args.size >= 5 then
          let n := args.size
          let wE := args[n - 5]!
          let envE := args[n - 4]!
          let memE := args[n - 3]!
          let termE := args[n - 2]!
          let valE := args[n - 1]!
          if let some wv ← isIntLit? wE then
            if (← isDefEq envE ctx.env) && (← isDefEq memE ctx.mem) then
              st := { st with ctxMod := st.ctxMod.insert termE (wv.toNat, valE, d.toExpr) }
      if let some (_, lhs, rhs) := ty.eq? then
        if lhs.isAppOf ``Summary.evalInt then
          let args := lhs.getAppArgs
          if args.size >= 3 then
            let n := args.size
            let envE := args[n - 3]!
            let memE := args[n - 2]!
            let termE := args[n - 1]!
            if (← isDefEq envE ctx.env) && (← isDefEq memE ctx.mem) then
              match_expr rhs with
              | Option.some _ v =>
                st := { st with ctxExact := st.ctxExact.insert termE (v, d.toExpr) }
                match_expr v with
                | HMod.hMod _ _ _ _ u m =>
                  if let some mVal ← isIntLit? m then
                    if mVal == (2 : ℤ) ^ 64 then
                      st := { st with ctxMod := st.ctxMod.insert termE (64, u, d.toExpr) }
                    else if mVal == (2 : ℤ) ^ 32 then
                      st := { st with ctxMod := st.ctxMod.insert termE (32, u, d.toExpr) }
                | _ => pure ()
              | _ => pure ()
        if lhs.isAppOf ``StructuralCert.evalIntRV then
          let args := lhs.getAppArgs
          if args.size >= 4 then
            let n := args.size
            let rvE := args[n - 4]!
            let envE := args[n - 3]!
            let memE := args[n - 2]!
            let termE := args[n - 1]!
            let wEnv ← mkAppM ``StructuralCert.withRunVal #[rvE, envE]
            if (← isDefEq wEnv ctx.env) && (← isDefEq memE ctx.mem) then
              match_expr rhs with
              | Option.some _ v =>
                if let some hPure ← tryProveDecide g (← mkEq (← mkAppM ``StructuralCert.hasRunExt #[termE]) (mkConst ``Bool.false)) then
                  let eqBridge ← mkAppOptM ``evalIntRV_eq_evalInt
                    #[none, none, none, none, none, none, some rvE, some envE, some memE, some termE, some hPure]
                  let prfStd ← mkEqTrans (← mkEqSymm eqBridge) d.toExpr
                  st := { st with ctxExact := st.ctxExact.insert termE (v, prfStd) }
                  match_expr v with
                  | HMod.hMod _ _ _ _ u m =>
                    if let some mVal ← isIntLit? m then
                      if mVal == (2 : ℤ) ^ 64 then
                        st := { st with ctxMod := st.ctxMod.insert termE (64, u, prfStd) }
                      else if mVal == (2 : ℤ) ^ 32 then
                        st := { st with ctxMod := st.ctxMod.insert termE (32, u, prfStd) }
                  | _ => pure ()
              | _ => pure ()
        if lhs.isAppOf ``MemRead.load then
          let args := lhs.getAppArgs
          if args.size >= 3 then
            let n := args.size
            let memE := args[n - 3]!
            let addrE := args[n - 2]!
            let wE := args[n - 1]!
            if ← isDefEq memE ctx.mem then
              match_expr rhs with
              | Option.some _ valE =>
                if valE.isAppOf ``Val.int && valE.getAppArgs.size >= 2 then
                  let zE := valE.getAppArgs[1]!
                  st := { st with ctxLoads := st.ctxLoads.push (addrE, wE, zE, d.toExpr) }
              | _ => pure ()
    return st

private def ensureCong (w : Nat) (t : Expr) (res : DagRes) (signed : Bool := false) : DagM (Option (Expr × Expr)) := do
  let g := (← get).goal
  if let some (w', v, prf) := res.mod? then
    if w' == w then
      let p ← g.withContext do
        mkAppOptM ``EvalCong.of_evalMod
          #[none, none, none, none, none, none, some (mkNatLit w), none, none, some t, some v, some prf]
      return some (v, p)
  if let some (z, prf) := res.exact? then
    if signed then
      if let some zv ← g.withContext (isIntLit? z) then
        let half : ℤ := (2 : ℤ) ^ (w - 1)
        let full : ℤ := (2 : ℤ) ^ w
        if half ≤ zv && zv < full then
          let p ← g.withContext do
            mkAppOptM ``EvalCong.of_evalInt_signed
              #[none, none, none, none, none, none, some (mkNatLit w), none, none, some t, some z, some prf]
          let v ← g.withContext (mkAppM ``HSub.hSub #[z, toExpr full])
          return some (v, p)
    let p ← g.withContext do
      mkAppOptM ``EvalCong.of_evalInt
        #[none, none, none, none, none, none, some (mkNatLit w), none, none, some t, some z, some prf]
    return some (z, p)
  return none

private def ensureMod (w : Nat) (t : Expr) (res : DagRes) (signed : Bool := false) : DagM (Option (Expr × Expr)) := do
  if let some (w', v, prf) := res.mod? then
    if w' == w then return some (v, prf)
  if let some (z, prf) := res.exact? then
    let st ← get
    let g := st.goal
    let zeroE := toExpr (0 : ℤ)
    let boundE : Expr := toExpr ((2 : ℤ) ^ w)
    if signed then
      if let some zv ← g.withContext (isIntLit? z) then
        let half : ℤ := (2 : ℤ) ^ (w - 1)
        let full : ℤ := (2 : ℤ) ^ w
        if half ≤ zv && zv < full then
          let h0' ← g.withContext (tryProveDecide g (← mkAppM ``LE.le #[zeroE, z]))
          let hlt' ← g.withContext (tryProveDecide g (← mkAppM ``LT.lt #[z, boundE]))
          if let (some h0, some hlt) := (h0', hlt') then
            let prfNeg ← g.withContext do
              mkAppOptM ``EvalMod.of_evalInt_signed
                #[none, none, none, none, none, none, some (mkNatLit w), none, none, some t,
                  some z, some prf, some h0, some hlt]
            let v ← g.withContext (mkAppM ``HSub.hSub #[z, toExpr full])
            return some (v, prfNeg)
    let h0? ← tryProveOmega g (← g.withContext (mkAppM ``LE.le #[zeroE, z]))
    let hlt? ← tryProveOmega g (← g.withContext (mkAppM ``LT.lt #[z, boundE]))
    if let (some h0, some hlt) := (h0?, hlt?) then
      let prfMod ← g.withContext do
        mkAppOptM ``EvalMod.of_evalInt
          #[none, none, none, none, none, none, some (mkNatLit w), none, none, some t, some z,
            some prf, some h0, some hlt]
      return some (z, prfMod)
    if let some zv ← isIntLit? z then
      if 0 ≤ zv && zv < (2 : ℤ) ^ w then
        let h0' ← g.withContext (tryProveDecide g (← mkAppM ``LE.le #[zeroE, z]))
        let hlt' ← g.withContext (tryProveDecide g (← mkAppM ``LT.lt #[z, boundE]))
        if let (some h0, some hlt) := (h0', hlt') then
          let prfMod ← g.withContext do
            mkAppOptM ``EvalMod.of_evalInt
              #[none, none, none, none, none, none, some (mkNatLit w), none, none, some t, some z,
                some prf, some h0, some hlt]
          return some (z, prfMod)
  return none

private def ensureExact (t : Expr) (res : DagRes) : DagM (Option (Expr × Expr)) := do
  if let some (z, prf) := res.exact? then
    return some (z, prf)
  if let some (w, v, prf) := res.mod? then
    let st ← get
    let g := st.goal
    let zeroE := toExpr (0 : ℤ)
    let boundE : Expr := toExpr ((2 : ℤ) ^ w)
    let h0? ← tryProveOmega g (← g.withContext (mkAppM ``LE.le #[zeroE, v]))
    let hlt? ← tryProveOmega g (← g.withContext (mkAppM ``LT.lt #[v, boundE]))
    if let (some h0, some hlt) := (h0?, hlt?) then
      let prfEx ← g.withContext do
        mkAppOptM ``EvalMod.to_evalInt
          #[none, none, none, none, none, none, some (mkNatLit w), none, none, some t, some v,
            some prf, some h0, some hlt]
      return some (v, prfEx)
    let modVal ← g.withContext do
      mkAppM ``HMod.hMod #[v, ← mkAppM ``HPow.hPow #[toExpr (2 : ℤ), mkNatLit w]]
    return some (modVal, prf)
  return none

private def evalVarLeaf (t : Expr) : DagM (Option DagRes) := do
  let ctx ← read
  let st ← get
  if let some (v, p) := st.ctxExact.get? t then
    return some { exact? := some (v, p), mod? := st.ctxMod.get? t }
  if let some (w, v, p) := st.ctxMod.get? t then
    return some { mod? := some (w, v, p) }
  st.goal.withContext do
    let evalApp ← mkAppM ``Summary.evalInt #[ctx.env, ctx.mem, t]
    let reduced ← whnf evalApp
    match_expr reduced with
    | Option.some _ v =>
      let eqTy ← mkEq evalApp (← mkAppOptM ``Option.some #[some (mkConst ``Int), some v])
      let prf ← mkExpectedTypeHint (← mkEqRefl evalApp) eqTy
      if ← isDefEq evalApp reduced then
        return some { exact? := some (v, prf) }
    | _ => pure ()
    let mVal ← mkFreshExprMVar (mkConst ``Int)
    let rhs ← mkAppOptM ``Option.some #[some (mkConst ``Int), some mVal]
    let eqTy ← mkEq evalApp rhs
    let m ← mkFreshExprMVar eqTy .syntheticOpaque
    if let some prf ← runTacticSilent m (← `(tactic| (
        simp only [Summary.evalInt, SymTerm.evalVal, cutIterEnv, cutThreadEnv, withCutVal,
          withRunVal, LoopSummary.envAt, Summary.threadEnv, Summary.launchEnv, Launch.sreg,
          Summary.atIndices, cutIterBoxEnv, boxEnvAt, ↓reduceIte, *]; rfl))) then
      let v ← instantiateMVars mVal
      if !v.hasMVar then
        return some { exact? := some (v, prf) }
    return none

/-- Extract the RHS `v` from a proof `p` of `evalInt env M t = some v`. -/
private def rhsSomeVal? (g : MVarId) (p : Expr) : MetaM (Option Expr) := do
  g.withContext do
    let ty ← inferType p
    if let some (_, _, rhs) := ty.eq? then
      match_expr rhs with
      | Option.some _ v => return some v
      | _ => return none
    return none

/-- Main O(|DAG|) memoizing recursive evaluator for `SymTerm` expressions. -/
private partial def evalDag (t : Expr) : DagM DagRes := do
  let st ← get
  if let some r := st.memo.get? t then
    return r
  if let some (v, p) := st.ctxExact.get? t then
    let r : DagRes := { exact? := some (v, p), mod? := st.ctxMod.get? t }
    modify fun s => { s with memo := s.memo.insert t r }
    return r
  if let some (w, v, p) := st.ctxMod.get? t then
    let r : DagRes := { mod? := some (w, v, p) }
    modify fun s => { s with memo := s.memo.insert t r }
    return r
  let ctx ← read
  -- Named DAG node (e.g. `def t0..tN` or local `let t0..tN` from `Summary.lean`): unfold one step and bind local `have`
  if t.isConst then
    let cName := t.constName!
    if let some body ← st.goal.withContext (unfoldDefinition? t) then
      let subRes ← evalDag body
      let mut res : DagRes := {}
      if let some (v, p) := subRes.exact? then
        let pT ← (← get).goal.withContext do
          let lhs ← mkAppM ``Summary.evalInt #[ctx.env, ctx.mem, t]
          let rhs ← mkAppOptM ``Option.some #[some (mkConst ``Int), some v]
          mkExpectedTypeHint p (← mkEq lhs rhs)
        let fv ← noteProof cName.getString! pT
        res := { res with exact? := some (v, fv) }
      if let some (w, v, p) := subRes.mod? then
        let pT ← (← get).goal.withContext do
          let ty ← mkAppM ``EvalMod #[mkNatLit w, ctx.env, ctx.mem, t, v]
          mkExpectedTypeHint p ty
        let fv ← noteProof s!"{cName.getString!}_m{w}" pT
        res := { res with mod? := some (w, v, fv) }
      modify fun s => { s with memo := s.memo.insert t res }
      return res
  if t.isFVar then
    let ldecl? ← st.goal.withContext do
      let lctx ← getLCtx
      return lctx.find? t.fvarId!
    if let some ldecl := ldecl? then
      if let some body := ldecl.value? then
        let subRes ← evalDag body
        let mut res : DagRes := {}
        let nmStr := ldecl.userName.getString!
        if let some (v, p) := subRes.exact? then
          let pT ← (← get).goal.withContext do
            let lhs ← mkAppM ``Summary.evalInt #[ctx.env, ctx.mem, t]
            let rhs ← mkAppOptM ``Option.some #[some (mkConst ``Int), some v]
            mkExpectedTypeHint p (← mkEq lhs rhs)
          let fv ← noteProof nmStr pT
          res := { res with exact? := some (v, fv) }
        if let some (w, v, p) := subRes.mod? then
          let pT ← (← get).goal.withContext do
            let ty ← mkAppM ``EvalMod #[mkNatLit w, ctx.env, ctx.mem, t, v]
            mkExpectedTypeHint p ty
          let fv ← noteProof s!"{nmStr}_m{w}" pT
          res := { res with mod? := some (w, v, fv) }
        modify fun s => { s with memo := s.memo.insert t res }
        return res

  let res ← match_expr t with
  | SymTerm.const z =>
    let p ← (← get).goal.withContext (mkAppM ``evalInt_const #[ctx.env, ctx.mem, z])
    pure { exact? := some (z, p) }

  | SymTerm.var _ =>
    match ← evalVarLeaf t with
    | some r => pure r
    | none => pure {}

  | SymTerm.app1 f a =>
    let ra ← evalDag a
    match_expr f with
    | Fn1.pnot =>
      if let some (va, pa) ← ensureExact a ra then
        let p ← (← get).goal.withContext (mkAppM ``evalInt_pnot #[pa])
        let v ← (← get).goal.withContext (mkAppM ``HSub.hSub #[toExpr (1 : ℤ), va])
        pure { exact? := some (v, p) }
      else pure {}
    | Fn1.iun op ty =>
      match_expr op with
      | IUn.neg =>
        if let some (_, _, bits) ← (← get).goal.withContext (ityParts? ty) then
          if let some (va, pa) ← ensureCong bits a ra then
            let p ← (← get).goal.withContext do
              mkAppOptM ``EvalCong.neg
                #[none, none, none, none, none, none, none, none, some ty, some a, some va, some pa]
            let v ← (← get).goal.withContext (mkAppM ``Neg.neg #[va])
            pure { mod? := some (bits, v, p) }
          else pure {}
        else pure {}
      | _ => pure {}
    | Fn1.initCell wE =>
      if let some (va, pa) ← ensureExact a ra then
        let st' ← get
        let g' := st'.goal
        if let some h0 ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va])) then
          let mut found : DagRes := {}
          for (addrE, lwE, zE, hlPrf) in st'.ctxLoads do
            if found.exact?.isSome then break
            if ← g'.withContext (isDefEq lwE wE) then
              let toNatE ← g'.withContext (mkAppM ``Int.toNat #[va])
              if let some heq ← tryProveOmega g' (← g'.withContext (mkEq addrE toNatE)) then
                let hl' ← g'.withContext do
                  let loadLhs ← mkAppM ``MemRead.load #[ctx.mem, toNatE, wE]
                  let kTy := (← inferType ctx.mem).appArg!
                  let mTy ← mkEq loadLhs (← mkAppM ``Option.some #[← mkAppOptM ``Val.int #[some kTy, some zE]])
                  let m ← mkFreshExprMVar mTy .syntheticOpaque
                  let heqStx ← Term.exprToSyntax heq
                  let hlStx ← Term.exprToSyntax hlPrf
                  let (rem, _) ← Elab.runTactic m.mvarId! (← `(tactic| (rw [← $heqStx]; exact $hlStx)))
                  if rem.isEmpty then pure (some (← instantiateMVars m)) else pure none
                if let some hlFinal := hl' then
                  let p ← (← get).goal.withContext (mkAppM ``evalInt_initCell #[pa, h0, hlFinal])
                  found := { exact? := some (zE, p) }
          pure found
        else pure {}
      else pure {}
    | Fn1.cvt ss sw ds dw rw =>
      let g := (← get).goal
      let (some sb, some db, some rb) ← g.withContext do
        return (← widthBitsOfExpr? sw, ← widthBitsOfExpr? dw, ← widthBitsOfExpr? rw)
        | return {}
      if db == rb then
        if sb == db then
          if let some (va, pa) ← ensureCong sb a ra then
            let p ← (← get).goal.withContext do
              mkAppOptM ``EvalCong.cvt_same
                #[none, none, none, none, none, none, none, none, some ss, some ds, some sw, some a, some va, some pa]
            pure { mod? := some (db, va, p) }
          else pure {}
        else if db < sb then
          if let some (va, pa) ← ensureCong sb a ra then
            let hle? ← tryProveDecide (← get).goal (← (← get).goal.withContext do
              mkAppM ``LE.le #[← mkAppM ``Width.bits #[dw], ← mkAppM ``Width.bits #[sw]])
            if let some hle := hle? then
              let p ← (← get).goal.withContext do
                mkAppOptM ``EvalCong.cvt_narrow
                  #[none, none, none, none, none, none, none, none, some ss, some ds, some sw, some dw,
                    some a, some va, some hle, some pa]
              pure { mod? := some (db, va, p) }
            else pure {}
          else pure {}
        else
          let ssW ← (← get).goal.withContext (whnf ss)
          if ssW.isConstOf ``Bool.true then
            if let some (va, pa) ← ensureMod sb a ra then
              let g' := (← get).goal
              let loB := toExpr (-(2 ^ (sb - 1) : ℤ))
              let hiB := toExpr ((2 : ℤ) ^ (sb - 1))
              let hlo? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[loB, va]))
              let hhi? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, hiB]))
              if let (some hlo, some hhi) := (hlo?, hhi?) then
                let p ← (← get).goal.withContext do
                  mkAppOptM ``EvalMod.cvt_widen_s
                    #[none, none, none, none, none, none, none, none, some ds, some sw, some dw,
                      some a, some va, some pa, some hlo, some hhi]
                pure { mod? := some (db, va, p) }
              else pure {}
            else pure {}
          else
            if let some (va, pa) ← ensureExact a ra then
              let g' := (← get).goal
              let hle? ← tryProveDecide g' (← g'.withContext do
                mkAppM ``LE.le #[← mkAppM ``Width.bits #[sw], ← mkAppM ``Width.bits #[dw]])
              let h0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
              let hlt? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ sb)]))
              if let (some hle, some h0, some hlt) := (hle?, h0?, hlt?) then
                let p ← (← get).goal.withContext do
                  mkAppOptM ``EvalMod.cvt_widen_u
                    #[none, none, none, none, none, none, none, none, some ds, some sw, some dw,
                      some a, some va, some hle, some pa, some h0, some hlt]
                pure { mod? := some (db, va, p) }
              else pure {}
            else pure {}
      else pure {}
    | _ => pure {}

  | SymTerm.app2 f a b =>
    let ra ← evalDag a
    let rb ← evalDag b
    match_expr f with
    | Fn2.ibin op ty =>
      let some (bas, wE, bits) ← (← get).goal.withContext (ityParts? ty) | return {}
      match_expr op with
      | IBin.add =>
        let isS := (← (← get).goal.withContext (whnf bas)).isConstOf ``Basic.s
        if let (some (va, pa), some (vb, pb)) := (← ensureCong bits a ra isS, ← ensureCong bits b rb isS) then
          let p ← (← get).goal.withContext do
            mkAppOptM ``EvalCong.add
              #[none, none, none, none, none, none, none, none, some ty, some a, some b, some va, some vb, some pa, some pb]
          let v ← (← get).goal.withContext (mkAppM ``HAdd.hAdd #[va, vb])
          pure { mod? := some (bits, v, p) }
        else pure {}
      | IBin.sub =>
        let isS := (← (← get).goal.withContext (whnf bas)).isConstOf ``Basic.s
        if let (some (va, pa), some (vb, pb)) := (← ensureCong bits a ra isS, ← ensureCong bits b rb isS) then
          let p ← (← get).goal.withContext do
            mkAppOptM ``EvalCong.sub
              #[none, none, none, none, none, none, none, none, some ty, some a, some b, some va, some vb, some pa, some pb]
          let v ← (← get).goal.withContext (mkAppM ``HSub.hSub #[va, vb])
          pure { mod? := some (bits, v, p) }
        else pure {}
      | IBin.mulLo =>
        let isS := (← (← get).goal.withContext (whnf bas)).isConstOf ``Basic.s
        if let (some (va, pa), some (vb, pb)) := (← ensureCong bits a ra isS, ← ensureCong bits b rb isS) then
          let p ← (← get).goal.withContext do
            mkAppOptM ``EvalCong.mulLo
              #[none, none, none, none, none, none, none, none, some ty, some a, some b, some va, some vb, some pa, some pb]
          let v ← (← get).goal.withContext (mkAppM ``HMul.hMul #[va, vb])
          pure { mod? := some (bits, v, p) }
        else pure {}
      | IBin.and =>
        match_expr b with
        | SymTerm.const mE =>
          if let some mv ← (← get).goal.withContext (isIntLit? mE) then
            if let some k := lowMaskBits? bits mv then
              if let some (va, pa) ← ensureMod bits a ra then
                let hk? ← tryProveDecide (← get).goal (← (← get).goal.withContext do
                  mkAppM ``LE.le #[mkNatLit k, ← mkAppM ``Width.bits #[wE]])
                if let some hk := hk? then
                  let p ← (← get).goal.withContext do
                    mkAppOptM ``evalInt_and_lowMask
                      #[none, none, none, none, none, none, none, none, some bas, some wE,
                        some a, some va, some (mkNatLit k), some hk, some pa]
                  let v ← (← get).goal.withContext (mkAppM ``HMod.hMod #[va, toExpr ((2 : ℤ) ^ k)])
                  pure { exact? := some (v, p) }
                else pure {}
              else pure {}
            else if let some k := highMaskBits? bits mv then
              if let some (va, pa) ← ensureExact a ra then
                let g' := (← get).goal
                let hk? ← tryProveDecide g' (← g'.withContext do
                  mkAppM ``LE.le #[mkNatLit k, ← mkAppM ``Width.bits #[wE]])
                let h0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
                let hlt? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ bits)]))
                if let (some hk, some h0, some hlt) := (hk?, h0?, hlt?) then
                  let p ← (← get).goal.withContext do
                    mkAppOptM ``evalInt_and_highMask
                      #[none, none, none, none, none, none, none, none, some bas, some wE,
                        some a, some va, some (mkNatLit k), some hk, some pa, some h0, some hlt]
                  let v ← (← get).goal.withContext do
                    mkAppM ``HMul.hMul #[← mkAppM ``HDiv.hDiv #[va, toExpr ((2 : ℤ) ^ k)], toExpr ((2 : ℤ) ^ k)]
                  pure { exact? := some (v, p) }
                else pure {}
              else pure {}
            else if let some (s, k) := shiftedMaskBits? bits mv then
              if let some (va, pa) ← ensureMod bits a ra then
                let g' := (← get).goal
                let u? : Option Expr ← g'.withContext do
                  match_expr va with
                  | HMul.hMul _ _ _ _ lhs rhs =>
                    if let some rv ← isIntLit? rhs then
                      if rv == (2 : ℤ) ^ s then return some lhs
                    if let some lv ← isIntLit? lhs then
                      if lv == (2 : ℤ) ^ s then return some rhs
                    return none
                  | _ => return none
                if let some u := u? then
                  let hsk? ← tryProveDecide g' (← g'.withContext do
                    mkAppM ``LE.le #[mkNatLit (s + k), ← mkAppM ``Width.bits #[wE]])
                  if let some hsk := hsk? then
                    let p? ← g'.withContext do
                      let targetA ← mkAppM ``EvalMod #[← mkAppM ``Width.bits #[wE], ctx.env, ctx.mem, a,
                        ← mkAppM ``HMul.hMul #[u, ← mkAppM ``HPow.hPow #[toExpr (2 : ℤ), mkNatLit s]]]
                      let pa' ← if ← isDefEq (← inferType pa) targetA then pure pa
                        else
                          let heq ← mkFreshExprMVar (← mkEq va (← mkAppM ``HMul.hMul #[u, ← mkAppM ``HPow.hPow #[toExpr (2 : ℤ), mkNatLit s]])) .syntheticOpaque
                          if let some prfEq ← runTacticSilent heq (← `(tactic| ring)) then
                            mkAppM ``EvalMod.congr #[pa, prfEq]
                          else pure pa
                      let pRaw ← mkAppOptM ``evalInt_and_shiftedMask
                        #[none, none, none, none, none, none, none, none, some bas, some wE,
                          some a, some u, some (mkNatLit s), some (mkNatLit k), some hsk, some pa']
                      let goalEq ← mkEq (← mkAppM ``Summary.evalInt #[ctx.env, ctx.mem, t])
                        (← mkAppOptM ``Option.some #[some (mkConst ``Int), some (← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[u, toExpr ((2 : ℤ) ^ k)], toExpr ((2 : ℤ) ^ s)])])
                      if ← isDefEq (← inferType pRaw) goalEq then pure (some pRaw) else pure none
                    if let some p := p? then
                      let v ← g'.withContext (mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[u, toExpr ((2 : ℤ) ^ k)], toExpr ((2 : ℤ) ^ s)])
                      pure { exact? := some (v, p) }
                    else pure {}
                  else pure {}
                else pure {}
              else pure {}
            else pure {}
          else pure {}
        | _ => pure {}
      | IBin.div =>
        if bits == 32 || bits == 64 then
          if let (some (va, pa), some (vb, pb)) := (← ensureMod bits a ra, ← ensureMod bits b rb) then
            let basW ← (← get).goal.withContext (whnf bas)
            let g' := (← get).goal
            if basW.isConstOf ``Basic.u then
              let boundB : ℤ := (2 : ℤ) ^ bits
              let h0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
              let hlt? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr boundB]))
              let hd0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[toExpr (0 : ℤ), vb]))
              let hdl? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr boundB]))
              if let (some h0, some hlt, some hd0, some hdl) := (h0?, hlt?, hd0?, hdl?) then
                let nm := if bits == 32 then ``evalInt_div_u32_gen else ``evalInt_div_u64_gen
                let p ← g'.withContext (mkAppM nm #[pa, pb, h0, hlt, hd0, hdl])
                let v ← g'.withContext (mkAppM ``HDiv.hDiv #[va, vb])
                pure { exact? := some (v, p) }
              else pure {}
            else if basW.isConstOf ``Basic.s then
              let halfB : ℤ := (2 : ℤ) ^ (bits - 1)
              let h0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
              let hlt? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr halfB]))
              let hd0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[toExpr (0 : ℤ), vb]))
              let hdl? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr halfB]))
              if let (some h0, some hlt, some hd0, some hdl) := (h0?, hlt?, hd0?, hdl?) then
                let nm := if bits == 32 then ``evalInt_div_s32_gen else ``evalInt_div_s64_gen
                let p ← g'.withContext (mkAppM nm #[pa, pb, h0, hlt, hd0, hdl])
                let v ← g'.withContext (mkAppM ``HDiv.hDiv #[va, vb])
                pure { exact? := some (v, p) }
              else pure {}
            else pure {}
          else pure {}
        else pure {}
      | IBin.rem =>
        if bits == 32 || bits == 64 then
          if let (some (va, pa), some (vb, pb)) := (← ensureMod bits a ra, ← ensureMod bits b rb) then
            let basW ← (← get).goal.withContext (whnf bas)
            let g' := (← get).goal
            if basW.isConstOf ``Basic.u then
              let boundB : ℤ := (2 : ℤ) ^ bits
              let h0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
              let hlt? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr boundB]))
              let hd0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[toExpr (0 : ℤ), vb]))
              let hdl? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr boundB]))
              if let (some h0, some hlt, some hd0, some hdl) := (h0?, hlt?, hd0?, hdl?) then
                let nm := if bits == 32 then ``evalInt_rem_u32_gen else ``evalInt_rem_u64_gen
                let p ← g'.withContext (mkAppM nm #[pa, pb, h0, hlt, hd0, hdl])
                let v ← g'.withContext (mkAppM ``HMod.hMod #[va, vb])
                pure { exact? := some (v, p) }
              else pure {}
            else if basW.isConstOf ``Basic.s then
              let halfB : ℤ := (2 : ℤ) ^ (bits - 1)
              let h0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
              let hlt? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr halfB]))
              let hd0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[toExpr (0 : ℤ), vb]))
              let hdl? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr halfB]))
              if let (some h0, some hlt, some hd0, some hdl) := (h0?, hlt?, hd0?, hdl?) then
                let nm := if bits == 32 then ``evalInt_rem_s32_gen else ``evalInt_rem_s64_gen
                let p ← g'.withContext (mkAppM nm #[pa, pb, h0, hlt, hd0, hdl])
                let v ← g'.withContext (mkAppM ``HMod.hMod #[va, vb])
                pure { exact? := some (v, p) }
              else pure {}
            else pure {}
          else pure {}
        else pure {}
      | IBin.min =>
        let basW ← (← get).goal.withContext (whnf bas)
        if bits == 32 && basW.isConstOf ``Basic.s then
          if let (some (va, pa), some (vb, pb)) := (← ensureMod 32 a ra, ← ensureMod 32 b rb) then
            let g' := (← get).goal
            let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ 31 : ℤ)), va]))
            let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ 31)]))
            let h3? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ 31 : ℤ)), vb]))
            let h4? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr ((2 : ℤ) ^ 31)]))
            if let (some h1, some h2, some h3, some h4) := (h1?, h2?, h3?, h4?) then
              let p ← g'.withContext (mkAppM ``evalInt_min_s32 #[pa, pb, h1, h2, h3, h4])
              let v ← g'.withContext (mkAppM ``Min.min #[va, vb])
              pure { mod? := some (32, v, p) }
            else pure {}
          else pure {}
        else pure {}
      | IBin.max =>
        let basW ← (← get).goal.withContext (whnf bas)
        if bits == 32 && basW.isConstOf ``Basic.s then
          if let (some (va0, pa0), some (vb0, pb0)) := (← ensureMod 32 a ra, ← ensureMod 32 b rb) then
            let g' := (← get).goal
            let normS32 := fun (v p : Expr) => do
              let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ 31 : ℤ)), v]))
              let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[v, toExpr ((2 : ℤ) ^ 31)]))
              if let (some h1, some h2) := (h1?, h2?) then
                return some (v, p, h1, h2)
              let vSub ← g'.withContext (mkAppM ``HSub.hSub #[v, toExpr ((2 : ℤ) ^ 32)])
              let h1s? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ 31 : ℤ)), vSub]))
              let h2s? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vSub, toExpr ((2 : ℤ) ^ 31)]))
              if let (some h1s, some h2s) := (h1s?, h2s?) then
                let eqMod ← g'.withContext (mkEq (← mkAppM ``HMod.hMod #[v, toExpr ((2 : ℤ) ^ 32)])
                  (← mkAppM ``HMod.hMod #[vSub, toExpr ((2 : ℤ) ^ 32)]))
                if let some heq ← tryProveOmega g' eqMod then
                  let ps ← g'.withContext (mkAppM ``EvalMod.congr #[p, heq])
                  return some (vSub, ps, h1s, h2s)
              return none
            if let (some (va, pa, h1, h2), some (vb, pb, h3, h4)) := (← normS32 va0 pa0, ← normS32 vb0 pb0) then
              let p ← g'.withContext (mkAppM ``evalInt_max_s32 #[pa, pb, h1, h2, h3, h4])
              let v ← g'.withContext (mkAppM ``Max.max #[va, vb])
              pure { mod? := some (32, v, p) }
            else pure {}
          else pure {}
        else pure {}
      | IBin.mulHi =>
        let basW ← (← get).goal.withContext (whnf bas)
        if bits == 32 && basW.isConstOf ``Basic.u then
          if let (some (va, pa), some (vb, pb)) := (← ensureExact a ra, ← ensureExact b rb) then
            let g' := (← get).goal
            let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
            let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ 32)]))
            let h3? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), vb]))
            let h4? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr ((2 : ℤ) ^ 32)]))
            if let (some h1, some h2, some h3, some h4) := (h1?, h2?, h3?, h4?) then
              let p ← g'.withContext (mkAppM ``evalInt_mulHi_u32 #[pa, pb, h1, h2, h3, h4])
              let v ← g'.withContext (mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[va, vb], toExpr ((2 : ℤ) ^ 32)])
              pure { exact? := some (v, p) }
            else pure {}
          else pure {}
        else if bits == 32 && basW.isConstOf ``Basic.s then
          if let (some (va, pa), some (vb, pb)) := (← ensureMod 32 a ra, ← ensureMod 32 b rb) then
            let g' := (← get).goal
            let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ 31 : ℤ)), va]))
            let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ 31)]))
            let h3? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ 31 : ℤ)), vb]))
            let h4? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr ((2 : ℤ) ^ 31)]))
            if let (some h1, some h2, some h3, some h4) := (h1?, h2?, h3?, h4?) then
              let p ← g'.withContext (mkAppM ``evalInt_mulHi_s32 #[pa, pb, h1, h2, h3, h4])
              let v ← g'.withContext (mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[va, vb], toExpr ((2 : ℤ) ^ 32)])
              pure { mod? := some (32, v, p) }
            else pure {}
          else pure {}
        else pure {}
      | IBin.or =>
        let basW ← (← get).goal.withContext (whnf bas)
        if let (some (va, pa), some (vb, pb)) := (← ensureExact a ra, ← ensureExact b rb) then
          let g' := (← get).goal
          let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
          let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ bits)]))
          let h3? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), vb]))
          let h4? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr ((2 : ℤ) ^ bits)]))
          if let (some h1, some h2, some h3, some h4) := (h1?, h2?, h3?, h4?) then
            let nm? :=
              if bits == 32 && basW.isConstOf ``Basic.b then some ``evalInt_or32_b
              else if bits == 64 && basW.isConstOf ``Basic.b then some ``evalInt_or64_b
              else if bits == 64 && basW.isConstOf ``Basic.u then some ``evalInt_or64_u
              else none
            if let some nm := nm? then
              let p ← g'.withContext (mkAppM nm #[pa, pb, h1, h2, h3, h4])
              if let some v ← rhsSomeVal? g' p then pure { exact? := some (v, p) } else pure {}
            else pure {}
          else pure {}
        else pure {}
      | _ => pure {}

    | Fn2.shl ty =>
      let some (_, wE, bits) ← (← get).goal.withContext (ityParts? ty) | return {}
      match_expr b with
      | SymTerm.const kE =>
        if let some kv ← (← get).goal.withContext (isIntLit? kE) then
          if 0 ≤ kv && kv ≤ bits then
            let k := kv.toNat
            if let some (va, pa) ← ensureCong bits a ra then
              let hk? ← tryProveDecide (← get).goal (← (← get).goal.withContext do
                mkAppM ``LE.le #[mkNatLit k, ← mkAppM ``Width.bits #[wE]])
              if let some hk := hk? then
                let p ← (← get).goal.withContext do
                  mkAppOptM ``EvalCong.shl_const
                    #[none, none, none, none, none, none, none, none, some ty, some a, some va,
                      some (mkNatLit k), some hk, some pa]
                let v ← (← get).goal.withContext (mkAppM ``HMul.hMul #[va, toExpr ((2 : ℤ) ^ k)])
                pure { mod? := some (bits, v, p) }
              else pure {}
            else pure {}
          else pure {}
        else pure {}
      | _ => pure {}

    | Fn2.shr ty =>
      let some (bas, wE, bits) ← (← get).goal.withContext (ityParts? ty) | return {}
      match_expr b with
      | SymTerm.const kE =>
        if let some kv ← (← get).goal.withContext (isIntLit? kE) then
          if 0 ≤ kv && kv ≤ bits then
            let k := kv.toNat
            let basW ← (← get).goal.withContext (whnf bas)
            let hk? ← tryProveDecide (← get).goal (← (← get).goal.withContext do
              mkAppM ``LE.le #[mkNatLit k, ← mkAppM ``Width.bits #[wE]])
            if let some hk := hk? then
              if basW.isConstOf ``Basic.u then
                if let some (va, pa) ← ensureExact a ra then
                  let g' := (← get).goal
                  let h0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
                  let hlt? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ bits)]))
                  if let (some h0, some hlt) := (h0?, hlt?) then
                    let p ← g'.withContext do
                      mkAppOptM ``evalInt_shr_u_exact
                        #[none, none, none, none, none, none, none, none, some wE, some a, some va,
                          some (mkNatLit k), some hk, some pa, some h0, some hlt]
                    let v ← g'.withContext (mkAppM ``HDiv.hDiv #[va, toExpr ((2 : ℤ) ^ k)])
                    pure { exact? := some (v, p) }
                  else pure {}
                else pure {}
              else if basW.isConstOf ``Basic.s then
                if let some (va, pa) ← ensureMod bits a ra then
                  let g' := (← get).goal
                  let hlo? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ (bits - 1) : ℤ)), va]))
                  let hhi? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ (bits - 1))]))
                  if let (some hlo, some hhi) := (hlo?, hhi?) then
                    let p ← g'.withContext do
                      mkAppOptM ``evalInt_shr_s
                        #[none, none, none, none, none, none, none, none, some wE, some a, some va,
                          some (mkNatLit k), some hk, some pa, some hlo, some hhi]
                    let divV ← g'.withContext (mkAppM ``HDiv.hDiv #[va, toExpr ((2 : ℤ) ^ k)])
                    -- General simplification: `0 ≤ va < 2^k → va / 2^k = 0` (collapses sign-bit extraction `x >> 31`)
                    if let some hz ← tryProveOmega g' (← g'.withContext (mkEq divV (toExpr (0 : ℤ)))) then
                      let p0 ← g'.withContext (mkAppM ``EvalMod.congr #[p, hz])
                      pure { mod? := some (bits, toExpr (0 : ℤ), p0) }
                    else
                      pure { mod? := some (bits, divV, p) }
                  else pure {}
                else pure {}
              else pure {}
            else pure {}
          else pure {}
        else pure {}
      | _ =>
        let basW ← (← get).goal.withContext (whnf bas)
        if basW.isConstOf ``Basic.u then
          if let (some (va, pa), some (vk, pk)) := (← ensureExact a ra, ← ensureExact b rb) then
            let g' := (← get).goal
            let h0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
            let hlt? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ bits)]))
            let hk0? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), vk]))
            let hkl? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[vk, toExpr (bits : ℤ)]))
            if let (some h0, some hlt, some hk0, some hkl) := (h0?, hlt?, hk0?, hkl?) then
              let p ← g'.withContext do
                mkAppOptM ``evalInt_shr_u_var
                  #[none, none, none, none, none, none, none, none, some wE, some a, some b,
                    some va, some vk, some pa, some pk, some h0, some hlt, some hk0, some hkl]
              let v ← g'.withContext do
                mkAppM ``HDiv.hDiv #[va, ← mkAppM ``HPow.hPow #[toExpr (2 : ℤ), ← mkAppM ``Int.toNat #[vk]]]
              pure { exact? := some (v, p) }
            else pure {}
          else pure {}
        else pure {}

    | Fn2.mulWide ty =>
      let some (bas, _, bits) ← (← get).goal.withContext (ityParts? ty) | return {}
      if bits == 32 then
        let basW ← (← get).goal.withContext (whnf bas)
        if basW.isConstOf ``Basic.s then
          if let (some (va, pa), some (vb, pb)) := (← ensureMod 32 a ra, ← ensureMod 32 b rb) then
            let g' := (← get).goal
            let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ 31 : ℤ)), va]))
            let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ 31)]))
            let h3? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (-(2 ^ 31 : ℤ)), vb]))
            let h4? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr ((2 : ℤ) ^ 31)]))
            if let (some h1, some h2, some h3, some h4) := (h1?, h2?, h3?, h4?) then
              let p ← g'.withContext (mkAppM ``EvalMod.mulWide_s32 #[pa, pb, h1, h2, h3, h4])
              let v ← g'.withContext (mkAppM ``HMul.hMul #[va, vb])
              pure { mod? := some (64, v, p) }
            else pure {}
          else pure {}
        else if basW.isConstOf ``Basic.u then
          if let (some (va, pa), some (vb, pb)) := (← ensureMod 32 a ra, ← ensureMod 32 b rb) then
            let g' := (← get).goal
            let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
            let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, toExpr ((2 : ℤ) ^ 32)]))
            let h3? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), vb]))
            let h4? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, toExpr ((2 : ℤ) ^ 32)]))
            if let (some h1, some h2, some h3, some h4) := (h1?, h2?, h3?, h4?) then
              let p ← g'.withContext (mkAppM ``EvalMod.mulWide_u32 #[pa, pb, h1, h2, h3, h4])
              let v ← g'.withContext (mkAppM ``HMul.hMul #[va, vb])
              pure { mod? := some (64, v, p) }
            else pure {}
          else pure {}
        else pure {}
      else pure {}

    | Fn2.zbin op zty =>
      let ztyW ← (← get).goal.withContext (whnf zty)
      if ztyW.isConstOf ``ZTy.int then
        if let (some (va, pa), some (vb, pb)) := (← ensureExact a ra, ← ensureExact b rb) then
          let g' := (← get).goal
          match_expr op with
          | ZBin.add =>
            let p ← g'.withContext (mkAppM ``evalInt_zbin_add #[pa, pb])
            let v ← g'.withContext (mkAppM ``HAdd.hAdd #[va, vb])
            pure { exact? := some (v, p) }
          | ZBin.sub =>
            let p ← g'.withContext (mkAppM ``evalInt_zbin_sub #[pa, pb])
            let v ← g'.withContext (mkAppM ``HSub.hSub #[va, vb])
            pure { exact? := some (v, p) }
          | ZBin.mul =>
            let p ← g'.withContext (mkAppM ``evalInt_zbin_mul #[pa, pb])
            let v ← g'.withContext (mkAppM ``HMul.hMul #[va, vb])
            pure { exact? := some (v, p) }
          | ZBin.ediv =>
            let p ← g'.withContext (mkAppM ``evalInt_zbin_ediv #[pa, pb])
            let v ← g'.withContext (mkAppM ``HDiv.hDiv #[va, vb])
            pure { exact? := some (v, p) }
          | ZBin.emod =>
            let p ← g'.withContext (mkAppM ``evalInt_zbin_emod #[pa, pb])
            let v ← g'.withContext (mkAppM ``HMod.hMod #[va, vb])
            pure { exact? := some (v, p) }
          | ZBin.min =>
            let p ← g'.withContext (mkAppM ``evalInt_zbin_min #[pa, pb])
            let v ← g'.withContext (mkAppM ``Min.min #[va, vb])
            pure { exact? := some (v, p) }
          | ZBin.max =>
            let p ← g'.withContext (mkAppM ``evalInt_zbin_max #[pa, pb])
            let v ← g'.withContext (mkAppM ``Max.max #[va, vb])
            pure { exact? := some (v, p) }
          | _ => pure {}
        else pure {}
      else pure {}

    | Fn2.zcmp c =>
      if let (some (va, pa), some (vb, pb)) := (← ensureExact a ra, ← ensureExact b rb) then
        let g' := (← get).goal
        let p ← g'.withContext do
          mkAppOptM ``evalInt_zcmp
            #[none, none, none, none, none, none, none, none, some c, some a, some b,
              some va, some vb, some pa, some pb]
        if let some v ← rhsSomeVal? g' p then pure { exact? := some (v, p) } else pure {}
      else pure {}

    | Fn2.cutValue s wE =>
      if let (some (va, pa), some (vb, pb)) := (← ensureExact a ra, ← ensureExact b rb) then
        let g' := (← get).goal
        let p? ← g'.withContext do
          try
            some <$> mkAppOptM ``evalInt_cutValue
              #[none, none, none, none, none, none, none, none, none, some s, some wE,
                some a, some b, some va, some vb, some pa, some pb]
          catch _ =>
            try
              some <$> mkAppOptM ``evalInt_withRunVal_cutValue
                #[none, none, none, none, none, none, none, none, none, some s, some wE,
                  some a, some b, some va, some vb, some pa, some pb]
            catch _ => pure none
        if let some p := p? then
          if let some v ← rhsSomeVal? g' p then pure { exact? := some (v, p) } else pure {}
        else pure {}
      else pure {}

    | Fn2.setp c ty =>
      let some (bas, wE, bits) ← (← get).goal.withContext (ityParts? ty) | return {}
      let basW ← (← get).goal.withContext (whnf bas)
      let cW ← (← get).goal.withContext (whnf c)
      let g' := (← get).goal
      let mut setpRes : DagRes := {}
      -- For `eq`/`ne`, equality modulo `2^bits` is sign-independent, handling 64-bit pointers `[0, 2^64)` cleanly
      if cW.isConstOf ``Cmp.eq || cW.isConstOf ``Cmp.ne then
        if let (some (va, pa), some (vb, pb)) := (← ensureMod bits a ra, ← ensureMod bits b rb) then
          let hiU := toExpr ((2 : ℤ) ^ bits)
          let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), va]))
          let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, hiU]))
          let h3? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[toExpr (0 : ℤ), vb]))
          let h4? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, hiU]))
          if let (some h1, some h2, some h3, some h4) := (h1?, h2?, h3?, h4?) then
            let nm := if cW.isConstOf ``Cmp.eq then ``evalInt_setp_eq_mod else ``evalInt_setp_ne_mod
            let p ← g'.withContext do
              mkAppOptM nm
                #[none, none, none, none, none, none, none, none, some bas, some wE, some a, some b,
                  some va, some vb, some pa, some pb, some h1, some h2, some h3, some h4]
            if let some v ← rhsSomeVal? g' p then
              setpRes := { exact? := some (v, p) }
      if setpRes.exact?.isSome then
        pure setpRes
      else if basW.isConstOf ``Basic.s then
        if let (some (va, pa), some (vb, pb)) := (← ensureMod bits a ra true, ← ensureMod bits b rb true) then
          let loB := toExpr (-(2 ^ (bits - 1) : ℤ))
          let hiB := toExpr ((2 : ℤ) ^ (bits - 1))
          let h1? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[loB, va]))
          let h2? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[va, hiB]))
          let h3? ← tryProveOmega g' (← g'.withContext (mkAppM ``LE.le #[loB, vb]))
          let h4? ← tryProveOmega g' (← g'.withContext (mkAppM ``LT.lt #[vb, hiB]))
          if let (some h1, some h2, some h3, some h4) := (h1?, h2?, h3?, h4?) then
            let p ← g'.withContext do
              mkAppOptM ``evalInt_setp_s_range
                #[none, none, none, none, none, none, none, none, some c, some wE, some a, some b,
                  some va, some vb, some pa, some pb, some h1, some h2, some h3, some h4]
            if let some v ← rhsSomeVal? g' p then pure { exact? := some (v, p) } else pure {}
          else pure {}
        else pure {}
      else if basW.isConstOf ``Basic.u then
        if let (some (va, pa), some (vb, pb)) := (← ensureExact a ra, ← ensureExact b rb) then
          let p ← g'.withContext do
            mkAppOptM ``evalInt_setp_u
              #[none, none, none, none, none, none, none, none, some c, some wE, some a, some b,
                some va, some vb, some pa, some pb]
          if let some v ← rhsSomeVal? g' p then pure { exact? := some (v, p) } else pure {}
        else pure {}
      else if basW.isConstOf ``Basic.b then
        if let (some (va, pa), some (vb, pb)) := (← ensureExact a ra, ← ensureExact b rb) then
          let p ← g'.withContext do
            mkAppOptM ``evalInt_setp_b
              #[none, none, none, none, none, none, none, none, some c, some wE, some a, some b,
                some va, some vb, some pa, some pb]
          if let some v ← rhsSomeVal? g' p then pure { exact? := some (v, p) } else pure {}
        else pure {}
      else pure {}

    | Fn2.pbin op =>
      if let (some (_, pa), some (_, pb)) := (← ensureExact a ra, ← ensureExact b rb) then
        let g' := (← get).goal
        match_expr op with
        | PBin.and =>
          let p ← g'.withContext (mkAppM ``evalInt_pbin_and #[pa, pb])
          if let some v ← rhsSomeVal? g' p then pure { exact? := some (v, p) } else pure {}
        | PBin.or =>
          let p ← g'.withContext (mkAppM ``evalInt_pbin_or #[pa, pb])
          if let some v ← rhsSomeVal? g' p then pure { exact? := some (v, p) } else pure {}
        | _ => pure {}
      else pure {}

    | _ => pure {}

  | SymTerm.app3 f a b c =>
    match_expr f with
    | Fn3.madLo ty =>
      let some (bas, _, bits) ← (← get).goal.withContext (ityParts? ty) | return {}
      let isS := (← (← get).goal.withContext (whnf bas)).isConstOf ``Basic.s
      let ra ← evalDag a
      let rb ← evalDag b
      let rc ← evalDag c
      if let (some (va, pa), some (vb, pb), some (vc, pc)) :=
          (← ensureCong bits a ra isS, ← ensureCong bits b rb isS, ← ensureCong bits c rc isS) then
        let p ← (← get).goal.withContext do
          mkAppOptM ``EvalCong.madLo
            #[none, none, none, none, none, none, none, none, some ty, some a, some b, some c,
              some va, some vb, some vc, some pa, some pb, some pc]
        let v ← (← get).goal.withContext do
          mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[va, vb], vc]
        pure { mod? := some (bits, v, p) }
      else pure {}
    | Fn3.selp =>
      let ra ← evalDag a
      if let some (vc, pc) ← ensureExact a ra then
        let g' := (← get).goal
        if let some h1 ← tryProveOmega g' (← g'.withContext (mkEq vc (toExpr (1 : ℤ)))) then
          let pc1 ← g'.withContext (mkEqTrans pc (← mkCongrArg (mkConst ``Option.some [Level.zero] |>.app (mkConst ``Int)) h1))
          let rb ← evalDag b
          let mut out : DagRes := {}
          if let some (vb, pb) := rb.exact? then
            let p ← (← get).goal.withContext do
              mkAppOptM ``evalInt_selp_true
                #[none, none, none, none, none, none, none, none, some a, some b, some c, some vb,
                  some pc1, some pb]
            out := { out with exact? := some (vb, p) }
          if let some (w, vb, pb) := rb.mod? then
            let p ← (← get).goal.withContext do
              mkAppOptM ``EvalMod.selp_true
                #[none, none, none, none, none, none, some (mkNatLit w), none, none, some a, some b,
                  some c, some vb, some pc1, some pb]
            out := { out with mod? := some (w, vb, p) }
          pure out
        else if let some h0 ← tryProveOmega g' (← g'.withContext (mkEq vc (toExpr (0 : ℤ)))) then
          let pc0 ← g'.withContext (mkEqTrans pc (← mkCongrArg (mkConst ``Option.some [Level.zero] |>.app (mkConst ``Int)) h0))
          let rc ← evalDag c
          let mut out : DagRes := {}
          if let some (vb, pb) := rc.exact? then
            let p ← (← get).goal.withContext do
              mkAppOptM ``evalInt_selp_false
                #[none, none, none, none, none, none, none, none, some a, some b, some c, some vb,
                  some pc0, some pb]
            out := { out with exact? := some (vb, p) }
          if let some (w, vb, pb) := rc.mod? then
            let p ← (← get).goal.withContext do
              mkAppOptM ``EvalMod.selp_false
                #[none, none, none, none, none, none, some (mkNatLit w), none, none, some a, some b,
                  some c, some vb, some pc0, some pb]
            out := { out with mod? := some (w, vb, p) }
          pure out
        else
          let rb ← evalDag b
          let rc ← evalDag c
          if let (some (_vb, pb), some (_vcc, pcc)) := (← ensureExact b rb, ← ensureExact c rc) then
            let p ← (← get).goal.withContext (mkAppM ``evalInt_selp #[pc, pb, pcc])
            if let some v ← rhsSomeVal? (← get).goal p then pure { exact? := some (v, p) } else pure {}
          else pure {}
      else pure {}
    | _ => pure {}

  | _ => pure {}

  modify fun s => { s with memo := s.memo.insert t res }
  return res

/-! ## 2. Public User-Facing Replay Tactics -/

private def extractEvalGoal (g : MVarId) : MetaM (Option (DagCtx × Expr)) := do
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    if ty.isAppOf ``EvalMod then
      let args := ty.getAppArgs
      if args.size >= 4 then
        let n := args.size
        return some ({ env := args[n - 4]!, mem := args[n - 3]! }, args[n - 2]!)
    if let some (_, lhs, _) := ty.eq? then
      let lhs := lhs.consumeMData
      if lhs.isAppOf ``Summary.evalInt then
        let args := lhs.getAppArgs
        if args.size >= 3 then
          let n := args.size
          return some ({ env := args[n - 3]!, mem := args[n - 2]! }, args[n - 1]!)
    return none

private def extractHoldsIn (ty : Expr) : Option (DagCtx × Expr) :=
  if ty.isAppOf ``Summary.HoldsIn then
    let args := ty.getAppArgs
    if args.size >= 3 then
      let n := args.size
      some ({ env := args[n - 3]!, mem := args[n - 2]! }, args[n - 1]!)
    else none
  else none

/-- Recursively split `h : HoldsIn env M g` over `pbin .and` (unfolding DAG constants) and evaluate
each leaf predicate via O(|DAG|) replay, asserting its simplified `ℤ`/`Prop` fact in context. -/
private partial def destructGuard (hPrf termE : Expr) : DagM Unit := do
  let g := (← get).goal
  let tUnf ← g.withContext do
    if termE.isConst then
      return (← unfoldDefinition? termE).getD termE
    else if termE.isFVar then
      if let some ldecl := (← getLCtx).find? termE.fvarId! then
        return ldecl.value?.getD termE
      else return termE
    else return termE
  match_expr tUnf with
  | SymTerm.app2 f a b =>
    match_expr f with
    | Fn2.pbin op =>
      match_expr op with
      | PBin.and =>
        let hPair ← g.withContext (mkAppM ``holdsIn_pbin_and_elim #[hPrf])
        let h1 ← g.withContext (mkAppM ``And.left #[hPair])
        let h2 ← g.withContext (mkAppM ``And.right #[hPair])
        destructGuard h1 a
        destructGuard h2 b
        return
      | _ => pure ()
    | _ => pure ()
  | _ => pure ()
  -- Leaf conjunct: evaluate via `evalDag` and turn `HoldsIn` into `v = 1`, then simplify `Cmp.eval` / `if`
  let r ← evalDag termE
  if let some (_, pEval) ← ensureExact termE r then
    let hEq1 ← (← get).goal.withContext do
      let hIff ← mkAppM ``holdsIn_iff_evalInt #[pEval]
      mkAppM ``Iff.mp #[hIff, hPrf]
    let fv ← noteProof "guard" hEq1
    -- Simplify `Cmp.eval` / `decide_eq_true_eq` / `if ... then 1 else 0 = 1` on that local fact
    let g' := (← get).goal
    let fvId := mkIdent (← g'.withContext (fv.fvarId!.getUserName))
    let saved ← Meta.saveState
    try
      let (rem, _) ← Elab.runTactic g' (← `(tactic| (
        try simp only [Cmp.eval, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one,
          ite_eq_left_iff, ite_eq_right_iff, zero_ne_one, one_ne_zero, imp_false, not_not] at $fvId:ident)))
      if let [g''] := rem then
        modify fun s => { s with goal := g'' }
    catch _ =>
      saved.restore

private def extractHoldsInRV (ty : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if ty.isAppOf ``StructuralCert.HoldsInRV then
    let args := ty.getAppArgs
    if args.size >= 4 then
      let n := args.size
      some (args[n - 4]!, args[n - 3]!, args[n - 2]!, args[n - 1]!)
    else none
  else none

/-- Recursively split `h : HoldsInRV rv env M g` over `pbin .and` (unfolding DAG constants) and
evaluate leaf predicates via O(|DAG|) replay + `holdsInRV_iff_of_evalInt_noRunLeaf`. -/
private partial def destructGuardRV (rvE envE memE hPrf termE : Expr) : DagM Unit := do
  let g := (← get).goal
  let tUnf ← g.withContext do
    if termE.isConst then
      return (← unfoldDefinition? termE).getD termE
    else if termE.isFVar then
      if let some ldecl := (← getLCtx).find? termE.fvarId! then
        return ldecl.value?.getD termE
      else return termE
    else return termE
  match_expr tUnf with
  | SymTerm.app2 f a b =>
    match_expr f with
    | Fn2.pbin op =>
      match_expr op with
      | PBin.and =>
        let hPair ← g.withContext (mkAppM ``holdsInRV_pbin_and_elim #[hPrf])
        let h1 ← g.withContext (mkAppM ``And.left #[hPair])
        let h2 ← g.withContext (mkAppM ``And.right #[hPair])
        destructGuardRV rvE envE memE h1 a
        destructGuardRV rvE envE memE h2 b
        return
      | _ => pure ()
    | _ => pure ()
  | _ => pure ()
  let r ← evalDag termE
  if let some (_, pEval) ← ensureExact termE r then
    let gCur := (← get).goal
    let hNoLeaf? ← tryProveDecide gCur (← gCur.withContext do
      mkEq (← mkAppM ``hasRunLeaf #[termE]) (mkConst ``Bool.false))
    if let some hNoLeaf := hNoLeaf? then
      let hEq1 ← gCur.withContext do
        let hIff ← mkAppOptM ``holdsInRV_iff_of_evalInt_noRunLeaf
          #[none, none, none, none, none, none, some rvE, some envE, some memE, some termE, none,
            some hNoLeaf, some pEval]
        mkAppM ``Iff.mp #[hIff, hPrf]
      let fv ← noteProof "guard" hEq1
      let g' := (← get).goal
      let fvId := mkIdent (← g'.withContext (fv.fvarId!.getUserName))
      let saved ← Meta.saveState
      try
        let (rem, _) ← Elab.runTactic g' (← `(tactic| (
          try simp only [Cmp.eval, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one,
            ite_eq_left_iff, ite_eq_right_iff, zero_ne_one, one_ne_zero, imp_false, not_not] at $fvId:ident)))
        if let [g''] := rem then
          modify fun s => { s with goal := g'' }
      catch _ =>
        saved.restore

/-- Evaluate the `SymTerm` on the LHS of an `evalInt env M t = some _`, `EvalMod w env M t _`,
`evalIntRV rv env M t = some _`, or `EvalModRV w rv env M t _` goal in O(|DAG|) time and close
or reduce to pure `ℤ` arithmetic. -/
elab "structural_eval_dag" : tactic => withMainContext do
  let g0 ← getMainGoal
  let ty0 := (← g0.withContext (instantiateMVars (← g0.getType))).consumeMData
  if ty0.isAppOf ``EvalModRV then
    let args := ty0.getAppArgs
    if args.size >= 6 then
      let n := args.size
      let termE := args[n - 2]!
      if let some hNoLeaf ← tryProveDecide g0 (← g0.withContext do
          mkEq (← mkAppM ``hasRunLeaf #[termE]) (mkConst ``Bool.false)) then
        let hNoStx ← g0.withContext (Term.exprToSyntax hNoLeaf)
        evalTactic (← `(tactic| refine EvalModRV.of_evalMod_noRunLeaf $hNoStx ?_))
  let g1 ← getMainGoal
  let ty1 := (← g1.withContext (instantiateMVars (← g1.getType))).consumeMData
  if let some (_, lhs1, _) := ty1.eq? then
    let lhs1 := lhs1.consumeMData
    if lhs1.isAppOf ``StructuralCert.evalIntRV then
      let args := lhs1.getAppArgs
      if args.size >= 4 then
        let n := args.size
        let termE := args[n - 1]!
        if let some hNoLeaf ← tryProveDecide g1 (← g1.withContext do
            mkEq (← mkAppM ``hasRunLeaf #[termE]) (mkConst ``Bool.false)) then
          let hNoStx ← g1.withContext (Term.exprToSyntax hNoLeaf)
          evalTactic (← `(tactic| refine evalIntRV_of_evalInt_noRunLeaf $hNoStx ?_))
  let g ← getMainGoal
  let some (ctx, termE) ← extractEvalGoal g
    | throwError "structural_eval_dag: goal must be of shape `evalInt env M t = some v` or `EvalMod w env M t v`"
  let st0 ← harvestContext ctx g
  let (res, st1) ← ((evalDag termE).run ctx).run st0
  replaceMainGoal [st1.goal]
  let g' ← getMainGoal
  let targetTy := (← g'.withContext (instantiateMVars (← g'.getType))).consumeMData
  if targetTy.isAppOf ``EvalMod then
    let args := targetTy.getAppArgs
    if args.size >= 5 then
      let n := args.size
      if let some w ← g'.withContext (isIntLit? args[n - 5]!) then
        if let some (_, prf) ← ((ensureMod w.toNat termE res).run ctx).run' st1 then
          let prfStx ← g'.withContext (Term.exprToSyntax prf)
          evalTactic (← `(tactic| (
            refine EvalMod.congr_eq $prfStx ?_
            try (first | rfl | omega | ring))))
          return
  if let some (_, prf) ← ((ensureExact termE res).run ctx).run' st1 then
    let prfStx ← g'.withContext (Term.exprToSyntax prf)
    evalTactic (← `(tactic| (
      try unfold EvalMod
      rw [$prfStx:term]
      try (congr 1; try (first | rfl | omega | ring | (congr 1; ring))))))
    return
  throwError "structural_eval_dag: failed to evaluate term `{termE}`"

/-- Split and replay `h : HoldsIn env M g` or `h : HoldsInRV rv env M g` via O(|DAG|) memoization,
installing pure `ℤ` guard facts. -/
elab "structural_eval_guard" h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let some decl := (← getLCtx).findFromUserName? h.getId
    | throwError "structural_eval_guard: unknown hypothesis `{h}`"
  let ty ← instantiateMVars decl.type
  if let some (ctx, termE) := extractHoldsIn ty then
    let st0 ← harvestContext ctx g
    let (_, st1) ← ((destructGuard decl.toExpr termE).run ctx).run st0
    replaceMainGoal [st1.goal]
    return
  if let some (rvE, envE, memE, termE) := extractHoldsInRV ty then
    let wEnv ← g.withContext (mkAppM ``StructuralCert.withRunVal #[rvE, envE])
    let ctx : DagCtx := { env := wEnv, mem := memE }
    let st0 ← harvestContext ctx g
    let (_, st1) ← ((destructGuardRV rvE envE memE decl.toExpr termE).run ctx).run st0
    replaceMainGoal [st1.goal]
    return
  throwError "structural_eval_guard: `{h}` must have type `HoldsIn env M g` or `HoldsInRV rv env M g`"

private partial def extractSymList (e : Expr) : MetaM (Array Expr) := do
  let ew ← whnf e
  match_expr ew with
  | List.nil _ => return #[]
  | List.cons _ hd tl => return #[hd] ++ (← extractSymList tl)
  | _ => return #[]

/-- Evaluate `ViewElem.indicesAt elem env M = some _` or `ViewElem.indicesAtRV elem rv env M = some _`
via O(|DAG|) memoized replay. -/
elab "structural_eval_indices" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := ty.eq?
    | throwError "structural_eval_indices: goal must be `ViewElem.indicesAt[RV] ... = some _`"
  let isRV := lhs.isAppOf ``Summary.ViewElem.indicesAtRV
  unless isRV || lhs.isAppOf ``Summary.ViewElem.indicesAt do
    throwError "structural_eval_indices: LHS must be `ViewElem.indicesAt` or `ViewElem.indicesAtRV`"
  let args := lhs.getAppArgs
  let needArgs := if isRV then 4 else 3
  if args.size < needArgs then
    throwError "structural_eval_indices: unexpected argument count"
  let n := args.size
  let (rvE?, envRaw, memE, elemRaw) :=
    if isRV then (some args[n - 3]!, args[n - 2]!, args[n - 1]!, args[n - 4]!)
    else (none, args[n - 2]!, args[n - 1]!, args[n - 3]!)
  let envForDag ← match rvE? with
    | some rvE => g.withContext (mkAppM ``StructuralCert.withRunVal #[rvE, envRaw])
    | none => pure envRaw
  let ctx : DagCtx := { env := envForDag, mem := memE }
  let elemE ← whnf elemRaw
  let_expr Summary.ViewElem.mk viewE idxsE := elemE
    | throwError "structural_eval_indices: cannot unfold ViewElem `{elemE}`"
  let idxTerms ← extractSymList idxsE
  if idxTerms.isEmpty || idxTerms.size > 5 then
    throwError "structural_eval_indices: unsupported arity {idxTerms.size}"
  let st0 ← harvestContext ctx g
  let (prfs, st1) ← (do
    let mut ps : Array Expr := #[]
    for idxT in idxTerms do
      let r ← evalDag idxT
      let some (_, p) ← ensureExact idxT r
        | throwError "structural_eval_indices: failed to evaluate index `{idxT}`"
      match rvE? with
      | some rvE =>
        let gCur := (← get).goal
        let some hNoLeaf ← tryProveDecide gCur (← gCur.withContext do
            mkEq (← mkAppM ``hasRunLeaf #[idxT]) (mkConst ``Bool.false))
          | throwError "structural_eval_indices: RV index `{idxT}` has RunLeaf"
        let pRV ← gCur.withContext do
          mkAppOptM ``evalIntRV_of_evalInt_noRunLeaf
            #[none, none, none, none, none, none, some rvE, some envRaw, some memE, some idxT, none,
              some hNoLeaf, some p]
        ps := ps.push pRV
      | none =>
        ps := ps.push p
    return ps).run ctx |>.run st0
  replaceMainGoal [st1.goal]
  let g' ← getMainGoal
  let helperName :=
    if isRV then
      match prfs.size with
      | 1 => ``indicesAtRV_1
      | 2 => ``indicesAtRV_2
      | 3 => ``indicesAtRV_3
      | 4 => ``indicesAtRV_4
      | _ => ``indicesAtRV_5
    else
      match prfs.size with
      | 1 => ``indicesAt_1
      | 2 => ``indicesAt_2
      | 3 => ``indicesAt_3
      | 4 => ``indicesAt_4
      | _ => ``indicesAt_5
  let mut optArgs : Array (Option Expr) :=
    if isRV then #[none, none, none, none, none, none, none, none, none, some viewE]
    else #[none, none, none, none, none, none, none, none, some viewE]
  for _ in [0:prfs.size] do
    optArgs := optArgs.push none
  for _ in [0:prfs.size] do
    optArgs := optArgs.push none
  for p in prfs do
    optArgs := optArgs.push (some p)
  let prf ← g'.withContext (mkAppOptM helperName optArgs)
  let prfStx ← g'.withContext (Term.exprToSyntax prf)
  evalTactic (← `(tactic| (
    rw [$prfStx:term]
    try (congr 1; simp only [List.cons.injEq, and_true]; try and_intros; all_goals (try first | rfl | omega | ring)))))

/-- Automatically prove `HasViewForms` for any lowered spec whose `Layout` is `some layout` with
concrete input/output view lists (`rfl` for inputs, `rfl` + `norm_num` for outputs). -/
macro "structural_view_forms" : tactic =>
  `(tactic| (
    refine ⟨_, rfl, ?_, ?_⟩
    · try dsimp only [Spec.Layout.inputs]
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, and_true]
      repeat first | exact trivial | exact rfl | (refine ⟨rfl, ?_⟩) | (refine ⟨trivial, ?_⟩)
    · try dsimp only [Spec.Layout.outputs]
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, and_true]
      repeat first
        | exact trivial
        | exact ⟨rfl, by
            first
            | rfl
            | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox,
                Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all,
                Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]; try norm_num)⟩
        | (refine ⟨⟨rfl, by
            first
            | rfl
            | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox,
                Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all,
                Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]; try norm_num)⟩, ?_⟩)))

/-- Automatically discharge a single `output_places` view goal whose address expression reads
zero memory cells (`cellsRead ... = []`). -/
macro "structural_close_no_cellsRead" : tactic =>
  `(tactic| (
    apply PtxSem.Symbolic.Reconstruct.StructuralReplay.eval_eq_of_no_cellsRead
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
    simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
      Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.mod_eq,
      Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.ofNat_eq_natCast,
      PtxSem.Symbolic.Reconstruct.StructuralReplay.expr_get_lit0,
      PtxSem.Symbolic.Reconstruct.StructuralReplay.expr_get_lit1,
      PtxSem.Symbolic.Reconstruct.StructuralReplay.expr_get_lit2,
      PtxSem.Symbolic.Reconstruct.StructuralReplay.expr_get_lit3,
      String.reduceAppend,
      ↓PtxSem.Symbolic.Reconstruct.StructuralReplay.cellsRead_ite_of_nil,
      ↓PtxSem.Symbolic.Reconstruct.StructuralReplay.cellsRead_and_of_nil,
      ↓PtxSem.Symbolic.Reconstruct.StructuralReplay.cellsRead_or_of_nil,
      Spec.Lowering.cellsRead, Spec.Lowering.eval, reduceBindingIsSome, reduceSrcVarFast,
      PtxSem.Symbolic.Reconstruct.StructuralCert.srcVarFromOpt,
      Option.bind_eq_bind, Option.bind_some, Option.bind_none,
      Spec.Lowering.SrcValue.toInt, Spec.Lowering.intOp,
      Int.reduceNeg, Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceToNat,
      ne_eq, one_ne_zero, not_false_eq_true, decide_eq_true_eq, Bool.false_eq_true,
      ite_true, ite_false, ite_self, List.append_nil, List.nil_append]))

/-- Automatically prove `OutputPlaces` / `BoxOutputPlaces` for any spec whose output view
address expressions read zero memory cells (`cellsRead = []`), using fast `Option.some.inj`
and `List.forall_mem_cons` splitting so each view discharges in milliseconds. -/
macro "structural_output_places" : tactic =>
  `(tactic| (
    intro L M₀ M₁ sz s_st i_in cuts hL hT hM hSp hpre hcuts hplaced hcells hpres layout hlay
    try dsimp only [Spec.Lowering.MemSpec.of] at hlay
    have hlay_eq := Option.some.inj hlay
    subst layout
    try dsimp only [Spec.Layout.outputs]
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, and_true]
    repeat first
      | (refine ⟨?_, ?_⟩
         · intro f_layout hf_layout idx
           try dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox,
             Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.map_some, HasShape.shape] at hf_layout idx ⊢
           have hf_eq := Option.some.inj hf_layout
           subst f_layout
           repeat first | (rcases idx with ⟨_, idx⟩) | (rcases idx with ⟨⟩)
           structural_close_no_cellsRead)
      | (intro f_layout hf_layout idx
         try dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox,
           Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.map_some, HasShape.shape] at hf_layout idx ⊢
         have hf_eq := Option.some.inj hf_layout
         subst f_layout
         repeat first | (rcases idx with ⟨_, idx⟩) | (rcases idx with ⟨⟩)
         structural_close_no_cellsRead)))

/-- Close a goal of the form `binding "key" = rhs` in O(|binding|) kernel steps via
`buildBindingEqProof`, avoiding slow kernel `rfl` / `List.lookup` reduction. -/
elab "structural_binding_eq" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let_expr Eq _ lhs rhs := tgt | throwError "structural_binding_eq: expected equality goal, got {tgt}"
  let .app bExpr arg := lhs | throwError "structural_binding_eq: expected `binding key = rhs`, got {lhs}"
  let some (foundRhs, prf) ← buildBindingEqProof bExpr arg
    | throwError "structural_binding_eq: could not extract `List.lookup` binding from {lhs}"
  if ← isDefEq foundRhs rhs then
    goal.assign prf
  else
    throwError "structural_binding_eq: binding value {foundRhs} does not match expected {rhs}"

declare_syntax_cat splitAndArg
syntax ident : splitAndArg
syntax "_" : splitAndArg

/-- Split a right-nested `LoweredHolds` / `LoweredEvalNz` conjunction chain `h` into named
hypotheses `[h1, h2, ..., hk]` and automatically `clear` every intermediate tail link so the
local context never bloats. Use `_` to drop unused conjuncts. -/
elab "structural_split_ands " h:ident " => " "[" ids:splitAndArg,* "]" : tactic => do
  let args := ids.getElems
  if args.size < 2 then return
  let parseArg (stx : TSyntax `splitAndArg) : Bool × Option Ident :=
    match stx with
    | `(splitAndArg| $id:ident) => (false, some id)
    | _ => (true, none)
  let mut cur : Ident := h
  for i in [0 : args.size - 1] do
    let (isWild, id?) := parseArg args[i]!
    let isFirst := i == 0
    let isLast := i == args.size - 2
    let (tailWild, tailId?) := if isLast then parseArg args[args.size - 1]! else (false, none)
    let lem ←
      if isFirst then `(PtxSem.Symbolic.Reconstruct.StructuralReplay.loweredHolds_and_nz)
      else `(PtxSem.Symbolic.Reconstruct.StructuralReplay.loweredEvalNz_and)
    let lhsIdent := id?.getD (mkIdent (Name.mkSimple s!"__sa_drop_{i}"))
    let rhsIdent := tailId?.getD (mkIdent (Name.mkSimple s!"__sa_tail_{i}"))
    evalTactic (← `(tactic| obtain ⟨$lhsIdent, $rhsIdent⟩ := $lem $cur))
    evalTactic (← `(tactic| try clear $cur))
    if isWild then
      evalTactic (← `(tactic| try clear $lhsIdent))
    if tailWild then
      evalTactic (← `(tactic| try clear $rhsIdent))
    cur := rhsIdent

end PtxSem.Symbolic.Reconstruct.StructuralTactic
