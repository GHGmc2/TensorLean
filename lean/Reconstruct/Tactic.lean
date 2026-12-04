import Reconstruct.Replay
import Lean

/-! Automated proof reconstruction tactics over `SymTerm.denote`.

`reconstruct_denote` / `reconstruct_lift` recursively synthesizes certified
`SymTerm.denote I s t = some v` proof terms bottom-up using the soundness lemmas in
`Reconstruct.Rules` and `Reconstruct.Replay`, with:
- DAG memoization over `(s, t)` plus O(|DAG|) `let`-sharing (`shareProofDag`) on proof terms,
- lockstep `(tL, tR)` witness extraction for arbitrary-dimensional `CellDecodesTo` memory views
  (verified by Lean's kernel — zero affine address reverse-engineering),
- general `BitVec` / 2-adic disjointness for `ibin.or`, `ibin.and`, `ibin.xor`,
- general structural congruence on `Finset.sum` / `Finset.sup'` (`recon_norm_sums`) and tensor
  index expressions (`recon_norm_idx`),
- dynamic square-base SOS nonnegativity (`recon_sos_nonneg`) and direct local precondition lookup
  (`recon_fact_pos` / `recon_fact_nonneg`). -/

namespace PtxSem.Symbolic.Reconstruct
open Lean Meta Elab Tactic
open PtxSem.Semantics PtxSem.Symbolic SymValue

/-! ## 1. Core side-condition & normalization tactics -/

/-- Expose `(x.toNat : ℤ) < 2 ^ w` for every `BitVec.toNat x` subterm in the goal, then run `omega`. -/
elab "recon_bv_omega" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let rec collectBv (e : Expr) : StateT (Array Expr) MetaM Unit := do
    match_expr e with
    | BitVec.toNat _ x =>
      if !x.hasLooseBVars then
        modify fun arr => if arr.contains x then arr else arr.push x
    | _ => pure ()
    match e with
    | .app f a => collectBv f; collectBv a
    | .mdata _ a => collectBv a
    | _ => pure ()
  let (_, bvs) ← (collectBv ty).run #[]
  if bvs.isEmpty then throwError "recon_bv_omega: no BitVec.toNat terms"
  let mut curGoal := g
  for x in bvs do
    let prf ← curGoal.withContext (mkAppM ``bitvec_toNat_int_lt #[x])
    let prfTy ← curGoal.withContext (inferType prf)
    let (_, g') ← (← curGoal.assert `h_bv_lt prfTy prf).intro1P
    curGoal := g'
  replaceMainGoal [curGoal]
  evalTactic (← `(tactic| ((try simp only [Int.ofNat_eq_natCast, Width.bits, ITy.width] at *); omega)))

/-- Instantiate 1-variable universal integer bound hypotheses `∀ x : ℤ, P x` (whose body
contains arithmetic triggers like `f (base + x * stride)` that `grind` E-matching skips)
at every `ℤ`-typed free variable occurring in the goal, then close with `grind`. -/
elab "recon_inst_int_forall" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let rec collectGoalIntFVars (e : Expr) : StateT (Array Expr) MetaM Unit := do
    match e with
    | .fvar id =>
      if let some decl := (← getLCtx).find? id then
        if (← inferType decl.toExpr).isConstOf ``Int then
          modify fun arr => if arr.contains decl.toExpr then arr else arr.push decl.toExpr
    | .app f x => collectGoalIntFVars f; collectGoalIntFVars x
    | .lam _ t b _ => collectGoalIntFVars t; collectGoalIntFVars b
    | .forallE _ t b _ => collectGoalIntFVars t; collectGoalIntFVars b
    | .letE _ t v b _ => collectGoalIntFVars t; collectGoalIntFVars v; collectGoalIntFVars b
    | .mdata _ x => collectGoalIntFVars x
    | _ => pure ()
  let (_, goalInts) ← (collectGoalIntFVars ty).run #[]
  if goalInts.isEmpty then throwError "recon_inst_int_forall: no integer fvars in goal"
  let lctx ← getLCtx
  let mut curGoal := g
  let mut added := false
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if !(← isProp dty) then continue
    match dty with
    | .forallE _ dom body _ =>
      if dom.isConstOf ``Int && !body.isForall then
        let isInterp :=
          (body.find? fun sub =>
            sub.isConstOf ``SymInterp.var || sub.isConstOf ``SymInterp.elem ||
            sub.isConstOf ``SymInterp.app2 || sub.isConstOf ``CellDecodesTo).isSome
        if !isInterp then
          for v in goalInts do
            let instPrf := mkApp decl.toExpr v
            let (_, g') ← curGoal.note `_hinst instPrf
            curGoal := g'
            added := true
    | _ => pure ()
  if !added then throwError "recon_inst_int_forall: no applicable universal integer hypotheses"
  replaceMainGoal [curGoal]
  evalTactic (← `(tactic| ((try simp only [Nat.reduceSub, Int.reducePow, Nat.reducePow] at *); grind)))

/-- Discharge integer/bitwidth/index side conditions (`exactOperation`, `lowBitsBelow`, `cvt`,
`setp`, Euclidean `div`/`rem` address identities, `BitVec` bounds, list index equalities). -/
macro "recon_side_int" : tactic =>
  `(tactic| (
    try simp only [Width.bits, Width.dbl, ITy.width, ITy.basic, PackTy.part, FTy.width, FTy.fmt]
    first
      | decide
      | rfl
      | omega
      | positivity
      | ring1
      | (push_cast; omega)
      | (simp only [int_ediv_mul_add_emod, Int.mul_ediv_add_emod]; first | rfl | ring1 | omega)
      | (simp only [List.cons.injEq, eq_self, and_true, true_and]; try (repeat constructor) <;> omega)
      | recon_bv_omega
      | ((try simp only [Nat.reduceSub, Int.reducePow, Nat.reducePow] at *); grind)
      | recon_inst_int_forall
      | ((try norm_num only at *); nlinarith)))

/-- Discharge `BitVec` bitwise identities (disjoint masks, swizzles, bounded widths). -/
macro "recon_side_bv" : tactic =>
  `(tactic| (
    try simp only [Width.bits, ITy.width]
    first
      | decide
      | bv_decide
      | grind
      | omega))

private def runSide (ty : Expr) (tac : TSyntax `tactic) : TermElabM (Option Expr) := do
  let savedMsgs ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let mvar ← mkFreshExprMVar ty
    let goals ← Tactic.run mvar.mvarId! (evalTactic tac)
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog savedMsgs
    if goals.isEmpty && !hasErr then
      let val ← instantiateMVars mvar
      if !val.hasSorry && !val.hasExprMVar then
        return some val
    return none
  catch _ =>
    Core.setMessageLog savedMsgs
    return none

/-- Normalize any `min a b` subexpressions on `ℤ` whose equality to `a` or `b` follows from `omega`. -/
elab "recon_norm_min" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let rec visit (e : Expr) : StateT (Array (Expr × Expr × Expr)) MetaM Unit := do
    match_expr e with
    | Min.min tyM _ a b =>
      if tyM.isConstOf ``Int && !e.hasLooseBVars then
        modify fun arr => arr.push (e, a, b)
    | _ => pure ()
    match e with
    | .app f x => visit f; visit x
    | .lam _ _ b _ => visit b
    | .forallE _ t b _ => visit t; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ x => visit x
    | _ => pure ()
  let (_, mins) ← (visit ty).run #[]
  for (mExpr, a, b) in mins do
    let g ← getMainGoal
    let gTy ← instantiateMVars (← g.getType)
    if let some hB ← runSide (← mkEq mExpr b) (← `(tactic| first | omega | exact min_eq_right (by first | omega | grind))) then
      try
        let r ← g.rewrite gTy hB
        let g' ← g.replaceTargetEq r.eNew r.eqProof
        replaceMainGoal [g']
      catch _ => pure ()
    else if let some hA ← runSide (← mkEq mExpr a) (← `(tactic| first | omega | exact min_eq_left (by first | omega | grind))) then
      try
        let r ← g.rewrite gTy hA
        let g' ← g.replaceTargetEq r.eNew r.eqProof
        replaceMainGoal [g']
      catch _ => pure ()

/-- Normalize integer index arguments of matching tensor/function applications `f a₁ ... aₖ` on
LHS to `f b₁ ... bₖ` on RHS whenever each `aᵢ = bᵢ` follows from `recon_side_int` (handles `div`/`rem`
simplification in `dyt` and arbitrary 4D/varlen/swizzled tensor indexing in FA2–FA4). -/
elab "recon_norm_idx" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := ty.eq? | return
  let collectApps (root : Expr) : MetaM (Array (Expr × Expr × Array Expr)) := do
    let rec go (e : Expr) : StateT (Array (Expr × Expr × Array Expr)) MetaM Unit := do
      if !e.hasLooseBVars && e.isApp then
        let fn := e.getAppFn
        let args := e.getAppArgs
        if fn.isFVar && !args.isEmpty then
          let allInt ← args.allM fun a => do
            try return (← inferType a).isConstOf ``Int catch _ => return false
          if allInt then
            modify fun arr => arr.push (e, fn, args)
      match e with
      | .app f x => go f; go x
      | .mdata _ x => go x
      | _ => pure ()
    let (_, arr) ← (go root).run #[]
    return arr
  let lhsApps ← collectApps lhs
  let rhsApps ← collectApps rhs
  for (eL, fnL, argsL) in lhsApps do
    let mut done := false
    for (eR, fnR, argsR) in rhsApps do
      if done then break
      if fnL != fnR || argsL.size != argsR.size then continue
      if ← isDefEq eL eR then done := true; break
      let mut eqs : Array Expr := #[]
      let mut ok := true
      for i in [0:argsL.size] do
        let a := argsL[i]!
        let b := argsR[i]!
        if ← isDefEq a b then
          eqs := eqs.push (← mkEqRefl a)
        else if let some h ← runSide (← mkEq a b) (← `(tactic| recon_side_int)) then
          eqs := eqs.push h
        else
          ok := false
          break
      if ok then
        let mut hCur ← mkEqRefl fnL
        for hArg in eqs do
          hCur ← mkCongr hCur hArg
        let g ← getMainGoal
        let gTy ← instantiateMVars (← g.getType)
        try
          let r ← g.rewrite gTy hCur
          let g' ← g.replaceTargetEq r.eNew r.eqProof
          replaceMainGoal [g']
          done := true
        catch _ => pure ()

/-- General structural congruence on `Finset.sum (Finset.Ico l h) f` and
`Finset.sup' (Finset.Ico l h) hne f`: matches LHS and RHS reductions bottom-up (innermost first),
proves endpoint equality via `omega` and pointwise body equality via `ring1`/`field_simp`/`exp` laws,
and rewrites LHS reductions to RHS reductions using `finset_sum_Ico_congr_eq` / `finset_sup'_Ico_congr_eq`. -/
elab "recon_norm_sums" : tactic => withMainContext do
  let collectSums (root : Expr) : MetaM (Array (Expr × Expr × Expr × Expr)) := do
    let rec go (e : Expr) : StateT (Array (Expr × Expr × Expr × Expr)) MetaM Unit := do
      match e with
      | .app f x => go f; go x
      | .mdata _ x => go x
      | _ => pure ()
      if !e.hasLooseBVars then
        match_expr e with
        | Finset.sum _ _ _ dom f =>
          match_expr dom with
          | Finset.Ico _ _ _ l h =>
            modify fun arr => arr.push (e, l, h, f)
          | _ => pure ()
        | _ => pure ()
    let (_, arr) ← (go root).run #[]
    return arr
  let collectSups (root : Expr) : MetaM (Array (Expr × Expr × Expr × Expr × Expr)) := do
    let rec goSup (e : Expr) : StateT (Array (Expr × Expr × Expr × Expr × Expr)) MetaM Unit := do
      match e with
      | .app f x => goSup f; goSup x
      | .mdata _ x => goSup x
      | _ => pure ()
      if !e.hasLooseBVars then
        match_expr e with
        | Finset.sup' _ _ _ dom hne f =>
          match_expr dom with
          | Finset.Ico _ _ _ l h =>
            modify fun arr => arr.push (e, l, h, hne, f)
          | _ => pure ()
        | _ => pure ()
    let (_, arr) ← (goSup root).run #[]
    return arr
  let bodyTac ← `(tactic| (
    intro j hj
    have ⟨_hj_lo, _hj_hi⟩ := Finset.mem_Ico.mp hj
    try recon_norm_min
    try recon_norm_idx
    first
      | rfl
      | ring1
      | (simp only [div_eq_mul_inv, mul_inv]; ring1)
      | (simp only [neg_mul, Real.exp_neg, Real.exp_sub, one_div]; first | rfl | ring1 | (field_simp; ring1))
      | (field_simp; ring1)
      | grind))
  for _pass in [0:3] do
    let mut changed := false
    let g ← getMainGoal
    let gTy ← instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := gTy.eq? | break
    let lhsSums ← collectSums lhs
    let rhsSums ← collectSums rhs
    for (sL, l1, h1, f) in lhsSums do
      -- Empty-range collapse (`h1 ≤ l1 ⟹ ∑ j ∈ Ico l1 h1, f j = 0`)
      if let some _ ← runSide (← mkAppM ``LE.le #[h1, l1]) (← `(tactic| first | omega | grind)) then
        let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
        if let some heq0 ← runSide (← mkEq sL zeroR)
            (← `(tactic| (rw [Finset.Ico_eq_empty_of_le (by first | omega | grind), Finset.sum_empty]))) then
          let gCur ← getMainGoal
          let gCurTy ← instantiateMVars (← gCur.getType)
          try
            let r ← gCur.rewrite gCurTy heq0
            let g' ← gCur.replaceTargetEq r.eNew r.eqProof
            replaceMainGoal [g']
            changed := true
            continue
          catch _ => pure ()
      let mut matched := false
      for (sR, l2, h2, gFn) in rhsSums do
        if matched then break
        if ← isDefEq sL sR then matched := true; break
        let some hl ← runSide (← mkEq l1 l2) (← `(tactic| first | rfl | omega | grind)) | continue
        let ico1 ← mkAppM ``Finset.Ico #[l1, h1]
        let hfgTy ← withLocalDeclD `j (mkConst ``Int) fun j => do
          let memTy ← mkAppM ``Membership.mem #[ico1, j]
          withLocalDeclD `hj memTy fun hj => do
            let fj := (mkApp f j).headBeta
            let gj := (mkApp gFn j).headBeta
            mkForallFVars #[j, hj] (← mkEq fj gj)
        if let some hh ← runSide (← mkEq h1 h2) (← `(tactic| first | rfl | omega | grind)) then
          let some hfg ← runSide hfgTy bodyTac | continue
          let heq ← mkAppM ``finset_sum_Ico_congr_eq #[hl, hh, hfg]
          let gCur ← getMainGoal
          let gCurTy ← instantiateMVars (← gCur.getType)
          try
            let r ← gCur.rewrite gCurTy heq
            let g' ← gCur.replaceTargetEq r.eNew r.eqProof
            replaceMainGoal [g']
            matched := true
            changed := true
          catch _ => pure ()
        else
          -- General tail-zero truncation (`l1 = l2`, `l1 ≤ h1 ≤ h2`, `f = g` on `[l1, h1)`, `g = 0` on `[h1, h2)`)
          let some hlm ← runSide (← mkAppM ``LE.le #[l2, h1]) (← `(tactic| first | omega | grind)) | continue
          let some hmh ← runSide (← mkAppM ``LE.le #[h1, h2]) (← `(tactic| first | omega | grind)) | continue
          let some hfg ← runSide hfgTy bodyTac | continue
          let icoTail ← mkAppM ``Finset.Ico #[h1, h2]
          let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
          let hzeroTy ← withLocalDeclD `j (mkConst ``Int) fun j => do
            let memTy ← mkAppM ``Membership.mem #[icoTail, j]
            withLocalDeclD `hj memTy fun hj => do
              let gj := (mkApp gFn j).headBeta
              mkForallFVars #[j, hj] (← mkEq gj zeroR)
          let tailZeroTac ← `(tactic| (
            intro j hj
            have ⟨_hj_lo, _hj_hi⟩ := Finset.mem_Ico.mp hj
            try simp only [Int.reducePow] at *
            first
              | (simp only [expExt_bot, mul_zero, zero_mul])
              | (grind [expExt_bot, mul_zero, zero_mul])))
          let some hzero ← runSide hzeroTy tailZeroTac | continue
          let hCong ← mkAppM ``finset_sum_Ico_congr_eq #[hl, ← mkEqRefl h1, hfg]
          let hTrunc ← mkAppM ``finset_sum_Ico_trunc_right #[hlm, hmh, hzero]
          let heq ← mkEqTrans hCong hTrunc
          let gCur ← getMainGoal
          let gCurTy ← instantiateMVars (← gCur.getType)
          try
            let r ← gCur.rewrite gCurTy heq
            let g' ← gCur.replaceTargetEq r.eNew r.eqProof
            replaceMainGoal [g']
            matched := true
            changed := true
          catch _ => pure ()
      if !matched then
        -- Pointwise-zero sum collapse (`∀ j ∈ Ico l1 h1, f j = 0 ⟹ ∑ j ∈ Ico l1 h1, f j = 0`)
        let zeroR0 ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
        if let some heq0 ← runSide (← mkEq sL zeroR0)
            (← `(tactic| (
              apply Finset.sum_eq_zero
              intro j hj
              have ⟨_hj_lo, _hj_hi⟩ := Finset.mem_Ico.mp hj
              try simp only [Int.reducePow] at *
              grind [expExt_bot, mul_zero, zero_mul]))) then
          let gCur ← getMainGoal
          let gCurTy ← instantiateMVars (← gCur.getType)
          try
            let r ← gCur.rewrite gCurTy heq0
            let g' ← gCur.replaceTargetEq r.eNew r.eqProof
            replaceMainGoal [g']
            changed := true
          catch _ => pure ()
    let g2 ← getMainGoal
    let g2Ty ← instantiateMVars (← g2.getType)
    let some (_, lhs2, rhs2) := g2Ty.eq? | break
    let lhsSups ← collectSups lhs2
    let rhsSups ← collectSups rhs2
    for (sL, l1, h1, hne1, f) in lhsSups do
      let mut matched := false
      for (sR, l2, h2, hne2, gFn) in rhsSups do
        if matched then break
        if ← isDefEq sL sR then matched := true; break
        let some hl ← runSide (← mkEq l1 l2) (← `(tactic| first | rfl | omega)) | continue
        let some hh ← runSide (← mkEq h1 h2) (← `(tactic| first | rfl | omega)) | continue
        let ico1 ← mkAppM ``Finset.Ico #[l1, h1]
        let hfgTy ← withLocalDeclD `j (mkConst ``Int) fun j => do
          let memTy ← mkAppM ``Membership.mem #[ico1, j]
          withLocalDeclD `hj memTy fun hj => do
            let fj := (mkApp f j).headBeta
            let gj := (mkApp gFn j).headBeta
            mkForallFVars #[j, hj] (← mkEq fj gj)
        let some hfg ← runSide hfgTy bodyTac | continue
        let heq ← mkAppM ``finset_sup'_Ico_congr_eq #[hne1, hne2, hl, hh, hfg]
        let gCur ← getMainGoal
        let gCurTy ← instantiateMVars (← gCur.getType)
        try
          let r ← gCur.rewrite gCurTy heq
          let g' ← gCur.replaceTargetEq r.eNew r.eqProof
          replaceMainGoal [g']
          matched := true
          changed := true
        catch _ => pure ()
    if !changed then break

/-- Collect distinct `ℤ` index atoms occurring inside `e` (used to instantiate `∀ i : ℤ, 0 < ...`
precondition facts parsed from `norm.lift.*.element.json`). -/
private partial def collectIntIndices (e : Expr) : MetaM (Array Expr) := do
  let rec go (x : Expr) : StateT (Array Expr) MetaM Unit := do
    if !x.hasLooseBVars && x.isApp then
      let fn := x.getAppFn
      let args := x.getAppArgs
      if fn.isFVar then
        for a in args do
          let isInt : Bool ← try pure ((← inferType a).isConstOf ``Int) catch _ => pure false
          if isInt && !a.hasLooseBVars then
            modify fun arr => if arr.contains a then arr else arr.push a
    match x with
    | .app f a => go f; go a
    | .lam _ _ b _ => go b
    | .mdata _ a => go a
    | _ => pure ()
  let (_, arr) ← (go e).run #[]
  return arr

/-- Match a goal `0 < e` (or `0 ≤ e` when `allowStrict = true`) against any local precondition
hypothesis `h : ∀ (i₀ ... iₖ : ℤ), 0 < r` or `0 ≤ r` (e.g., extracted directly from `"facts"`),
proving `r = e` via `recon_norm_min`, `recon_norm_idx`, `recon_norm_sums`, and `ring1`. -/
private def tryLocalRealBound (goal : MVarId) (targetExpr : Expr) (wantStrict : Bool) : TermElabM Bool := do
  let lctx ← getLCtx
  let idxCands ← collectIntIndices targetExpr
  let eqTac ← `(tactic| (
    try recon_norm_min
    try recon_norm_idx
    try recon_norm_sums
    first | rfl | ring1 | (simp only [div_eq_mul_inv, mul_inv]; ring1) | (field_simp; ring1)))
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let hit? ← forallTelescope dty fun fvars body => do
      let allInt ← fvars.allM fun fv => do return (← inferType fv).isConstOf ``Int
      if !allInt || fvars.size > 4 then return none
      let (isStrict, lhs, rhs) ← match_expr body with
        | LT.lt ty _ l r =>
          if ty.isConstOf ``Real then pure (true, l, r) else return none
        | LE.le ty _ l r =>
          if ty.isConstOf ``Real && !wantStrict then pure (false, l, r) else return none
        | _ => return none
      -- Check `lhs = 0`
      let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
      if !(← isDefEq lhs zeroR) then return none
      -- Cartesian product of candidate integer indices up to a small search cap (arbitrary arity 0..4)
      let rec buildTuples : Nat → Array (Array Expr)
        | 0 => #[#[]]
        | n + 1 => Id.run do
          let prev := buildTuples n
          let mut out : Array (Array Expr) := #[]
          for t in prev do
            for c in idxCands do
              if out.size < 64 then
                out := out.push (t.push c)
          out
      let argLists : Array (Array Expr) := buildTuples fvars.size
      for args in argLists do
        let rhsInst := rhs.replaceFVars fvars args
        if let some heq ← runSide (← mkEq rhsInst targetExpr) eqTac then
          let hInst := mkAppN decl.toExpr args
          let hGoal ←
            if !wantStrict && isStrict then
              mkAppM ``le_of_lt #[hInst]
            else
              pure hInst
          let pred ← withLocalDeclD `x (mkConst ``Real) fun x => do
            let rel ← if wantStrict then mkAppM ``LT.lt #[zeroR, x] else mkAppM ``LE.le #[zeroR, x]
            mkLambdaFVars #[x] rel
          let hRew ← mkEqMP (← mkCongrArg pred heq) hGoal
          return some hRew
      return none
    if let some prf := hit? then
      goal.assign prf
      return true
  return false

/-- Extract candidate square-root bases from additive terms of a real expression `e`
(`x * x ↦ x`, `x ^ 2 ↦ x`, `(x * x) / (y * y) ↦ x / y`, etc.) so any expanded quadratic
`(u ± v)^2` is proved nonnegative via `ring1` + `sq_nonneg` without hardcoding any shape. -/
private partial def extractSquareBases (e : Expr) : MetaM (Array Expr) := do
  let pushNew (arr : Array Expr) (x : Expr) : MetaM (Array Expr) := do
    for y in arr do
      if ← isDefEq x y then return arr
    return arr.push x
  let asSquareRoot? (m : Expr) : MetaM (Option Expr) := do
    match_expr m with
    | HMul.hMul _ _ _ _ a b =>
      if ← isDefEq a b then return some a
      return none
    | HPow.hPow _ _ _ _ a p =>
      let pw ← whnf p
      if pw.rawNatLit? == some 2 then return some a
      return none
    | HDiv.hDiv _ _ _ _ num den =>
      let numRoot? ← match_expr num with
        | HMul.hMul _ _ _ _ a b => if ← isDefEq a b then pure (some a) else pure none
        | HPow.hPow _ _ _ _ a p => if (← whnf p).rawNatLit? == some 2 then pure (some a) else pure none
        | _ => pure none
      let denRoot? ← match_expr den with
        | HMul.hMul _ _ _ _ a b => if ← isDefEq a b then pure (some a) else pure none
        | HPow.hPow _ _ _ _ a p => if (← whnf p).rawNatLit? == some 2 then pure (some a) else pure none
        | _ => pure none
      match numRoot?, denRoot? with
      | some nr, some dr => return some (← mkAppM ``HDiv.hDiv #[nr, dr])
      | _, _ => return none
    | _ => return none
  let rec visit (x : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    match_expr x with
    | HAdd.hAdd _ _ _ _ a b => visit b (← visit a acc)
    | HSub.hSub _ _ _ _ a b => visit b (← visit a acc)
    | Neg.neg _ _ a => visit a acc
    | _ =>
      if let some r ← asSquareRoot? x then
        pushNew acc r
      else
        return acc
  visit e #[]

/-- General real nonnegativity solver (`0 ≤ e`): combines fast atoms, structural sum/div/add
recursion, dynamic square-base SOS (`ring1` + `sq_nonneg`), and local precondition lookup. -/
private partial def solveNonnegGoal (g : MVarId) : TermElabM Bool := g.withContext do
  -- 1. Fast decision procedures
  let ty ← instantiateMVars (← g.getType)
  if let some prf ← runSide ty (← `(tactic| first
      | assumption | exact mul_self_nonneg _ | exact sq_nonneg _ | positivity | linarith)) then
    g.assign prf
    return true
  match_expr ty with
  | LE.le tyR _ lhs rhs =>
    if !tyR.isConstOf ``Real then return false
    let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
    if !(← isDefEq lhs zeroR) then return false
    -- 2. Direct precondition fact lookup (e.g. `0 < (∑ X^2)/N + eps` from `facts`)
    if ← tryLocalRealBound g rhs false then
      return true
    -- 3. Structural recursion (`Finset.sum`, `a / b`, `a + b`)
    match_expr rhs with
    | Finset.sum _ _ _ _ _ =>
      let subGoals ← Tactic.run g (evalTactic (← `(tactic| (apply Finset.sum_nonneg; intro _ _))))
      if subGoals.length == 1 then
        if ← solveNonnegGoal subGoals[0]! then return true
    | HDiv.hDiv _ _ _ _ _ _ =>
      let subGoals ← Tactic.run g (evalTactic (← `(tactic| apply div_nonneg)))
      if subGoals.length == 2 then
        let ok0 ← solveNonnegGoal subGoals[0]!
        let ok1 ← do
          if ← solveNonnegGoal subGoals[1]! then pure true
          else
            let ty1 ← instantiateMVars (← subGoals[1]!.getType)
            if let some p1 ← runSide ty1 (← `(tactic| exact_mod_cast (by omega : (0 : ℤ) ≤ _))) then
              subGoals[1]!.assign p1; pure true
            else pure false
        if ok0 && ok1 then return true
    | HAdd.hAdd _ _ _ _ _ _ =>
      let subGoals ← Tactic.run g (evalTactic (← `(tactic| apply add_nonneg)))
      if subGoals.length == 2 then
        if (← solveNonnegGoal subGoals[0]!) && (← solveNonnegGoal subGoals[1]!) then return true
    | _ => pure ()
    -- 4. Dynamic square-base SOS (`e = b^2` or `e = (b₁ ± b₂)^2` by `ring1`)
    let bases ← extractSquareBases rhs
    let trySq (cand : Expr) : TermElabM Bool := do
      let sq ← mkAppM ``HPow.hPow #[cand, mkNatLit 2]
      if let some hEq ← runSide (← mkEq rhs sq) (← `(tactic| ring1)) then
        let hSq ← mkAppM ``sq_nonneg #[cand]
        let pred ← withLocalDeclD `x (mkConst ``Real) fun x => do
          mkLambdaFVars #[x] (← mkAppM ``LE.le #[zeroR, x])
        let hRes ← mkEqMPR (← mkCongrArg pred hEq) hSq
        g.assign hRes
        return true
      return false
    for b in bases do
      if ← trySq b then return true
    for i in [0:bases.size] do
      for j in [i+1:bases.size] do
        if ← trySq (← mkAppM ``HAdd.hAdd #[bases[i]!, bases[j]!]) then return true
        if ← trySq (← mkAppM ``HSub.hSub #[bases[i]!, bases[j]!]) then return true
    return false
  | _ => return false

/-- General real nonnegativity tactic (`0 ≤ e`). -/
elab "recon_sos_nonneg" : tactic => withMainContext do
  let g ← getMainGoal
  if !(← solveNonnegGoal g) then
    throwError "recon_sos_nonneg: could not prove {← g.getType}"
  replaceMainGoal []

/-- Discharge `0 < e` on `ℝ` via atoms, structural positivity, `Finset.sum_pos`, or local facts. -/
elab "recon_fact_pos" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  match_expr ty with
  | LT.lt tyR _ lhs rhs =>
    if tyR.isConstOf ``Real then
      let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
      if ← isDefEq lhs zeroR then
        if ← tryLocalRealBound g rhs true then
          replaceMainGoal []
          return
  | _ => pure ()
  throwError "recon_fact_pos: no matching local positivity fact"

/-- Discharge `0 ≤ r` for `Real.sqrt`. -/
macro "recon_side_real_nonneg" : tactic =>
  `(tactic| recon_sos_nonneg)

/-- Close a bounded existential goal `∃ j ∈ S', P j` (or `∃ j, j ∈ S' ∧ P j`) from any matching
local existential hypothesis `h : ∃ j ∈ S, P j` (or `∃ j, j ∈ S ∧ P j`), proving `j ∈ S'` via
`exact hj` or `grind`. Never logs errors or produces `sorry` on mismatch. -/
elab "recon_from_exists_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  let gTy ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if !dty.isAppOf ``Exists then continue
    let savedMsgs ← Core.getMessageLog
    Core.setMessageLog {}
    let hit? ← try
      let mvar ← mkFreshExprMVar gTy
      let sg1 ← mvar.mvarId!.cases decl.fvarId
      if h1 : sg1.size = 1 then
        let f1 := sg1[0].fields
        if hf1 : f1.size = 2 then
          let sg2 ← sg1[0].mvarId.cases f1[1].fvarId!
          if h2 : sg2.size = 1 then
            let f2 := sg2[0].fields
            if hf2 : f2.size = 2 then
              let jF := f1[0]
              let hpF := f2[1]
              let gFinal := sg2[0].mvarId
              let ok ← gFinal.withContext do
                let rem ← Tactic.run gFinal (evalTactic (← `(tactic| refine ⟨?_, ?_, ?_⟩)))
                if hr : rem.length = 3 then
                  if ← isDefEq (mkMVar rem[0]) jF then
                    if ← isDefEq (mkMVar rem[2]) hpF then
                      let rem1 ← Tactic.run rem[1] (evalTactic (← `(tactic| first | assumption | grind)))
                      if rem1.isEmpty then
                        pure true
                      else pure false
                    else pure false
                  else pure false
                else pure false
              if ok && !(← Core.getMessageLog).hasErrors then
                let val ← instantiateMVars mvar
                if !val.hasSorry && !val.hasExprMVar then
                  pure (some val)
                else pure none
              else pure none
            else pure none
          else pure none
        else pure none
      else pure none
    catch _ => pure none
    Core.setMessageLog savedMsgs
    if let some prf := hit? then
      g.assign prf
      replaceMainGoal []
      return
  throwError "recon_from_exists_hyp: no matching existential hypothesis"

/-- Close `f j = ⊥` or `¬ ∃ j ∈ S', f j ≠ ⊥` (or `¬ ∃ j, j ∈ S' ∧ f j ≠ ⊥`) from any matching
local universal `∀ j ∈ S, f j = ⊥` hypothesis. Never logs errors or produces `sorry` on mismatch. -/
elab "recon_from_all_bot_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  let gTy ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if !dty.isForall then continue
    if !(← isProp dty) then continue
    let isNegGoal := gTy.isAppOf ``Not
    let savedMsgs ← Core.getMessageLog
    Core.setMessageLog {}
    let hit? ← try
      let mvar ← mkFreshExprMVar gTy
      if isNegGoal then
        let (hEx, g1) ← mvar.mvarId!.intro1
        let sg1 ← g1.cases hEx
        if h1 : sg1.size = 1 then
          let f1 := sg1[0].fields
          if hf1 : f1.size = 2 then
            let sg2 ← sg1[0].mvarId.cases f1[1].fvarId!
            if h2 : sg2.size = 1 then
              let f2 := sg2[0].fields
              if hf2 : f2.size = 2 then
                let jF := f1[0]
                let hneF := f2[1]
                let gFinal := sg2[0].mvarId
                let ok ← gFinal.withContext do
                  let hApp ← mkAppM' decl.toExpr #[jF]
                  let hAppTy ← inferType hApp
                  match hAppTy with
                  | .forallE _ dom _ _ =>
                    if let some hMem ← runSide dom (← `(tactic| first | assumption | grind)) then
                      let hBot := mkApp hApp hMem
                      let hFalse ← mkAppM' hneF #[hBot]
                      if ← isDefEq (← inferType hFalse) (← gFinal.getType) then
                        gFinal.assign hFalse
                        pure true
                      else pure false
                    else pure false
                  | _ => pure false
                if ok && !(← Core.getMessageLog).hasErrors then
                  let val ← instantiateMVars mvar
                  if !val.hasSorry && !val.hasExprMVar then pure (some val) else pure none
                else pure none
              else pure none
            else pure none
          else pure none
        else pure none
      else
        let ok ← mvar.mvarId!.withContext do
          let (mvars, _, _) ← forallMetaTelescope dty
          if mvars.isEmpty then
            pure false
          else
            let hApp := mkAppN decl.toExpr mvars
            if ← isDefEq (← inferType hApp) gTy then
              let mut allOk := true
              for mv in mvars do
                if !(← mv.mvarId!.isAssigned) then
                  let mTy ← instantiateMVars (← inferType mv)
                  if ← isProp mTy then
                    if let some hSide ← runSide mTy (← `(tactic| first | assumption | grind)) then
                      mv.mvarId!.assign hSide
                    else
                      allOk := false
                  else
                    allOk := false
              if allOk then
                mvar.mvarId!.assign hApp
              pure allOk
            else pure false
        if ok && !(← Core.getMessageLog).hasErrors then
          let val ← instantiateMVars mvar
          if !val.hasSorry && !val.hasExprMVar then pure (some val) else pure none
        else pure none
    catch _ => pure none
    Core.setMessageLog savedMsgs
    if let some prf := hit? then
      g.assign prf
      replaceMainGoal []
      return
  throwError "recon_from_all_bot_hyp: no matching all-bot hypothesis"

/-- Discharge `0 < r` (for `Real.log`, denominators, `realCmp .lt`). -/
macro "recon_side_real_pos" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply Int.cast_pos.mpr; omega)
    | recon_fact_pos
    | (try recon_norm_min
       apply finset_sum_expExt_pos_of_exists
       · intro _ _; first | assumption | grind
       · first
           | assumption
           | recon_from_exists_hyp)
    | (apply div_pos <;> first
        | assumption | positivity | (apply Int.cast_pos.mpr; omega) | recon_fact_pos
        | (try recon_norm_min
           apply finset_sum_expExt_pos_of_exists
           · intro _ _; first | assumption | grind
           · first
               | assumption
               | recon_from_exists_hyp)
        | (apply Finset.sum_pos
           · intro _ _; exact Real.exp_pos _
           · exact Finset.nonempty_Ico.mpr (by omega)))
    | (apply add_pos_of_pos_of_nonneg <;> first | assumption | positivity | (apply Int.cast_pos.mpr; omega) | recon_fact_pos | recon_side_real_nonneg)
    | (apply add_pos_of_nonneg_of_pos <;> first | assumption | positivity | (apply Int.cast_pos.mpr; omega) | recon_fact_pos | recon_side_real_nonneg)
    | (apply Finset.sum_pos
       · intro _ _; exact Real.exp_pos _
       · exact Finset.nonempty_Ico.mpr (by omega))
    | linarith)

/-- Discharge `r = 0` on `ℝ` (e.g., `∑ j, expExt (f j) = 0` when all `f j = ⊥`). -/
macro "recon_side_real_zero" : tactic =>
  `(tactic| first
    | rfl
    | ring1
    | (try recon_norm_min
       apply finset_sum_expExt_eq_zero_of_all_bot
       intro j hj
       first
         | recon_from_all_bot_hyp
         | grind))

/-- Discharge `x ≠ ⊤` on `ExtReal ℝ`. -/
macro "recon_side_extreal_ne_top" : tactic =>
  `(tactic| first
    | assumption
    | exact ofReal_ne_top _
    | (exact (by decide : (⊥ : ExtReal ℝ) ≠ ⊤))
    | grind)

/-- Discharge `vc = 1` or `vc ≠ 1` for `selp` conditions (including `∃` / `ExtReal` predicates). -/
macro "recon_side_cond" : tactic =>
  `(tactic| first
    | recon_side_int
    | (simp only [ite_one_zero_eq_one_iff, ite_one_zero_ne_one_iff]
       try simp only [one_sub_ite_one_zero_eq_one_iff]
       try recon_norm_min
       first
         | assumption
         | omega
         | recon_from_exists_hyp
         | recon_from_all_bot_hyp
         | grind))

/-- Discharge `ra ≠ rb` (for `realCmp .eq` / nonzero denominators). -/
macro "recon_side_real_ne" : tactic =>
  `(tactic| first
    | positivity
    | (apply Int.cast_ne_zero.mpr; omega)
    | (apply ne_of_gt; recon_side_real_pos)
    | linarith)

/-! ## 2. Certified `SymTerm.denote` synthesizer (DAG memoization + O(|DAG|) `let`-sharing) -/

private theorem denote_bound_nth (I : SymInterp) (s : List ℤ) (n : Nat) (v : ℤ)
    (h : s[n]? = some v) : (SymTerm.var (.bound n)).denote I s = some (.int v) := by
  simp only [SymTerm.denote]
  have hlt : n < s.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  simp only [hlt, ↓reduceDIte]
  rw [List.getElem?_eq_getElem hlt] at h
  cases h; rfl

private inductive DenoteRes where
  | int (z : Expr) (proof : Expr)
  | real (r : Expr) (proof : Expr)
  | extReal (x : Expr) (proof : Expr)
  | idx (is : Expr) (proof : Expr)
  | negInf (proof : Expr)

/-- Witness hint extracted by lockstep traversal of `(raw, lifted)` for `CellDecodesTo` lifting.
Purely untrusted advice: Lean's kernel verifies `addr = patAddr[coords]` for every instantiation. -/
private structure ViewHint where
  name : Expr
  ty : Expr
  idxTerm : Expr

private structure ReconState where
  I : Expr
  exactI? : Option Expr
  memo : Std.HashMap (Expr × Expr) DenoteRes := {}
  viewHints : Std.HashMap Expr (Array ViewHint) := {}
  allSpecElems : Array (Nat × ViewHint) := #[]

private abbrev ReconM := StateRefT ReconState TermElabM

private def runSide! (msg : String) (ty : Expr) (tac : TSyntax `tactic) : ReconM Expr := do
  let some prf ← runSide ty tac
    | throwError "reconstruct_denote: failed to discharge side condition ({msg}):\n  {ty}"
  return prf

private theorem mem_Ico_lo {l u j : ℤ} (h : j ∈ Finset.Ico l u) : l ≤ j :=
  (Finset.mem_Ico.mp h).1

private theorem mem_Ico_hi {l u j : ℤ} (h : j ∈ Finset.Ico l u) : j < u :=
  (Finset.mem_Ico.mp h).2

private theorem mem_Ico_hi_min_left {l u₁ u₂ j : ℤ} (h : j ∈ Finset.Ico l (min u₁ u₂)) : j < u₁ :=
  (lt_min_iff.mp (Finset.mem_Ico.mp h).2).1

private theorem mem_Ico_hi_min_right {l u₁ u₂ j : ℤ} (h : j ∈ Finset.Ico l (min u₁ u₂)) : j < u₂ :=
  (lt_min_iff.mp (Finset.mem_Ico.mp h).2).2

private theorem nonempty_Ico_of_lt {l u : ℤ} (h : l < u) : (Finset.Ico l u).Nonempty :=
  Finset.nonempty_Ico.mpr h

private partial def getIntLit? (e : Expr) : MetaM (Option Int) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then
    return some (Int.ofNat n)
  match_expr e with
  | Int.ofNat n =>
    let n ← whnf n
    return n.rawNatLit?.map Int.ofNat
  | Int.negSucc n =>
    let n ← whnf n
    return n.rawNatLit?.map Int.negSucc
  | OfNat.ofNat _ n _ =>
    let n ← whnf n
    return n.rawNatLit?.map Int.ofNat
  | Neg.neg _ _ a =>
    return (← getIntLit? a).map (- ·)
  | _ => return none

private def pow2MinusOne? (z : Int) : Option Nat :=
  if z <= 0 then none
  else
    let n : Nat := (z + 1).toNat
    if n > 0 && (n &&& (n - 1)) == 0 then some (Nat.log2 n) else none

/-- Compute exact 2-adic valuation (guaranteed power-of-2 divisibility exponent `k` with `2^k ∣ e`)
directly from the syntactic structure of an integer expression `e` (zero hardcoded constant tables). -/
private partial def inferPow2Factor (e : Expr) : MetaM (Option Nat) := do
  let rec tzNat (n : Nat) : Nat :=
    if n == 0 || n % 2 != 0 then 0 else 1 + tzNat (n / 2)
  if let some z ← getIntLit? e then
    let n := z.natAbs
    if n > 0 && n % 2 == 0 then return some (tzNat n) else return none
  match_expr e with
  | HPow.hPow _ _ _ _ b p =>
    if (← getIntLit? b) == some 2 then
      if let some pv ← getIntLit? p then
        if pv > 0 then return some pv.toNat
    return none
  | HMul.hMul _ _ _ _ a b =>
    let ka := (← inferPow2Factor a).getD 0
    let kb := (← inferPow2Factor b).getD 0
    if ka + kb > 0 then return some (ka + kb) else return none
  | HAdd.hAdd _ _ _ _ a b =>
    match ← inferPow2Factor a, ← inferPow2Factor b with
    | some ka, some kb => return some (min ka kb)
    | _, _ => return none
  | _ => return none

private def findExactFloatInterp (I : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let target ← mkAppM ``ExactFloatInterp #[I]
  for decl in lctx do
    if !decl.isImplementationDetail then
      if ← isDefEq decl.type target then
        return some decl.toExpr
  return none

/-- Find a local hypothesis `h : I.var v = some (.int z)` or `some (.real (ofReal r))`. -/
private def findVarHyp (I s v : Expr) : ReconM (Option DenoteRes) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (_, lhs, rhs) := ty.eq? | continue
    match_expr lhs with
    | SymInterp.var I' v' =>
      if !(← isDefEq I I') then continue
      if !(← isDefEq v v') then continue
      match_expr rhs with
      | Option.some _ val =>
        match_expr val with
        | SymValue.int z =>
          let hnbTy := mkForall `k .default (mkConst ``Nat)
            (mkApp3 (mkConst ``Ne [1]) (mkConst ``Var) v (mkApp (mkConst ``Var.bound) (mkBVar 0)))
          let hnb ← runSide! "non-bound var" hnbTy (← `(tactic| (intro _ h; cases h)))
          let prf ← mkAppM ``denote_var_of_interp #[I, s, hnb, decl.toExpr]
          return some (.int z prf)
        | SymValue.real xr =>
          match_expr xr with
          | SymValue.ofReal r =>
            let hnbTy := mkForall `k .default (mkConst ``Nat)
              (mkApp3 (mkConst ``Ne [1]) (mkConst ``Var) v (mkApp (mkConst ``Var.bound) (mkBVar 0)))
            let hnb ← runSide! "non-bound var" hnbTy (← `(tactic| (intro _ h; cases h)))
            let prf ← mkAppM ``denote_var_of_interp #[I, s, hnb, decl.toExpr]
            return some (.real r prf)
          | _ => continue
        | _ => continue
      | _ => continue
    | _ => continue
  return none

/-- Find a local hypothesis (ground or universally quantified) matching
`I.var (.initCell addr' w) = some (.int z)` with `addr = addr'`. -/
private def findInitCellHyp (I w addr : Expr) : ReconM (Option (Expr × Expr × Expr × Option Expr)) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let (mvars, _, body) ← forallMetaTelescopeReducing dty
    let some (_, lhs, rhs) := body.eq? | continue
    match_expr lhs with
    | SymInterp.var I' v' =>
      if !(← isDefEq I I') then continue
      match_expr v' with
      | Var.initCell addr' w' =>
        if !(← isDefEq w w') then continue
        let mut heq? : Option Expr := none
        let matched ← isDefEq addr addr'
        if !matched then
          let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
          if !allAssigned then continue
          let addr'' ← instantiateMVars addr'
          let eqTy ← mkEq addr addr''
          let some heq ← runSide eqTy (← `(tactic| recon_side_int)) | continue
          heq? := some heq
        let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
        if !allAssigned then continue
        let rhs' ← instantiateMVars rhs
        let addr'' ← instantiateMVars addr'
        match_expr rhs' with
        | Option.some _ val =>
          match_expr val with
          | SymValue.int z =>
            let prf := mkAppN decl.toExpr (← mvars.mapM instantiateMVars)
            return some (addr'', z, prf, heq?)
          | _ => continue
        | _ => continue
      | _ => continue
    | _ => continue
  return none

/-- Find a local hypothesis `h : FP.ofBits fmt z = some (ofReal r)`, or decode a concrete
IEEE bit-pattern integer literal `z` in a concrete scalar format (`fp32`, `fp16`, `bf16`, `fp64`)
directly via kernel-checked `norm_num`. -/
private def findDecodeHyp (fmt z : Expr) : ReconM (Option (Expr × Expr)) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (_, lhs, rhs) := ty.eq? | continue
    if !lhs.isAppOf ``FP.ofBits then continue
    let args := lhs.getAppArgs
    if args.size < 2 then continue
    let fmt' := args[args.size - 2]!
    let z' := args[args.size - 1]!
    if !(← isDefEq fmt fmt') then continue
    if !(← isDefEq z z') then continue
    match_expr rhs with
    | Option.some _ xr =>
      match_expr xr with
      | SymValue.ofReal r => return some (r, decl.toExpr)
      | _ => continue
    | _ => continue
  -- Concrete IEEE bit-pattern literal fallback (handles any scalar float format and bit pattern)
  let some zVal ← getIntLit? z | return none
  let fmtW ← whnf fmt
  let concreteFmt? : Option Spec.Numerics.FloatFormat :=
    if fmtW.isConstOf ``Spec.Numerics.FloatFormat.fp32 then some .fp32
    else if fmtW.isConstOf ``Spec.Numerics.FloatFormat.fp16 then some .fp16
    else if fmtW.isConstOf ``Spec.Numerics.FloatFormat.bf16 then some .bf16
    else if fmtW.isConstOf ``Spec.Numerics.FloatFormat.fp64 then some .fp64
    else none
  let some concreteFmt := concreteFmt? | return none
  let some (some (some q)) := (FP.ofBits (𝕜 := ℚ) concreteFmt zVal : Option (Option (Option ℚ)))
    | return none
  let realTy := mkConst ``Real
  let nE ← mkNumeral realTy q.num.natAbs
  let nE ← if q.num < 0 then mkAppM ``Neg.neg #[nE] else pure nE
  let rExpr ← if q.den == 1 then pure nE else mkAppM ``HDiv.hDiv #[nE, ← mkNumeral realTy q.den]
  let lhsE ← mkAppOptM ``FP.ofBits #[realTy, none, none, none, fmt, z]
  let rhsE ← mkAppM ``Option.some #[← mkAppM ``SymValue.ofReal #[rExpr]]
  let eqTy ← mkEq lhsE rhsE
  if let some prf ← runSide eqTy (← `(tactic| (
      simp only [FP.ofBits, FTy.fmt, FloatBits.decode, FloatBits.width,
        Spec.Numerics.FloatFormat.fp32, Spec.Numerics.FloatFormat.fp16,
        Spec.Numerics.FloatFormat.bf16, Spec.Numerics.FloatFormat.fp64,
        BitVec.toNat_ofInt, SymValue.ofReal]
      norm_num))) then
    return some (rExpr, prf)
  return none

/-- Find a local hypothesis `zWide % 2 ^ bits = zLo` (for `lo`) or `zWide / 2 ^ bits % 2 ^ bits = zHi` (for `hi`). -/
private def findHalfCompatHyp (isHi : Bool) (p zWide : Expr) : ReconM (Option (Expr × Expr)) := do
  let bitsExpr ← mkAppM ``Width.bits #[← mkAppM ``PackTy.part #[p]]
  let twoPow ← mkAppM ``HPow.hPow #[mkIntLit 2, bitsExpr]
  let wantLhs ←
    if isHi then
      mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[zWide, twoPow], twoPow]
    else
      mkAppM ``HMod.hMod #[zWide, twoPow]
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (_, lhs, rhs) := ty.eq? | continue
    let eqTy ← mkEq wantLhs lhs
    if ← isDefEq wantLhs lhs then
      return some (rhs, decl.toExpr)
    else if let some hEq ← runSide eqTy (← `(tactic| recon_side_int)) then
      let prf ← mkEqTrans hEq decl.toExpr
      return some (rhs, prf)
  return none

/-- Find a local hypothesis (possibly universally quantified for any arity `0D..kD`) matching
`I.elem name ty is` for a finite real value. Returns `(r, is', helem, heq?)`. -/
private def findSpecElemHyp (I name ty is : Expr) : ReconM (Option (Expr × Expr × Expr × Option Expr)) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let (mvars, _, body) ← forallMetaTelescopeReducing dty
    let some (_, lhs, rhs) := body.eq? | continue
    match_expr lhs with
    | SymInterp.elem I' name' ty' is' =>
      if !(← isDefEq I I') then continue
      if !(← isDefEq name name') then continue
      if !(← isDefEq ty ty') then continue
      let mut heq? : Option Expr := none
      let matched ← isDefEq is is'
      if !matched then
        let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
        if !allAssigned then continue
        let is'' ← instantiateMVars is'
        let eqTy ← mkEq is is''
        let some heq ← runSide eqTy (← `(tactic| recon_side_int)) | continue
        heq? := some heq
      let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
      if !allAssigned then continue
      let rhs' ← instantiateMVars rhs
      let is'' ← instantiateMVars is'
      match_expr rhs' with
      | SymValue.real xr =>
        match_expr xr with
        | SymValue.ofReal r =>
          let prf := mkAppN decl.toExpr (← mvars.mapM instantiateMVars)
          return some (r, is'', prf, heq?)
        | _ => continue
      | _ => continue
    | _ => continue
  return none

/-- Find a local hypothesis matching `I.elem name ty is = .int z` (for `.nat` / `.int` spec sizes
such as `sz.numSplits[ctaid.z]` in FA3 `FlashAttnFwdCombine`). -/
private def findSpecElemIntHyp (I name ty is : Expr) : ReconM (Option (Expr × Expr × Expr × Option Expr)) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let (mvars, _, body) ← forallMetaTelescopeReducing dty
    let some (_, lhs, rhs) := body.eq? | continue
    match_expr lhs with
    | SymInterp.elem I' name' ty' is' =>
      if !(← isDefEq I I') then continue
      if !(← isDefEq name name') then continue
      if !(← isDefEq ty ty') then continue
      let mut heq? : Option Expr := none
      let matched ← isDefEq is is'
      if !matched then
        let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
        if !allAssigned then continue
        let is'' ← instantiateMVars is'
        let eqTy ← mkEq is is''
        let some heq ← runSide eqTy (← `(tactic| recon_side_int)) | continue
        heq? := some heq
      let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
      if !allAssigned then continue
      let rhs' ← instantiateMVars rhs
      let is'' ← instantiateMVars is'
      match_expr rhs' with
      | SymValue.int z =>
        let prf := mkAppN decl.toExpr (← mvars.mapM instantiateMVars)
        return some (z, is'', prf, heq?)
      | _ => continue
    | _ => continue
  return none

/-- Find a local hypothesis matching `I.elem name ty is = .real x` (for `.extReal` tensors such as
`input.softmax_lseaccum` in FA2/FA3/FA4 whose entries may be `-∞` or finite reals). -/
private def findSpecElemExtRealHyp (I name ty is : Expr) : ReconM (Option (Expr × Expr × Expr × Option Expr)) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let (mvars, _, body) ← forallMetaTelescopeReducing dty
    let some (_, lhs, rhs) := body.eq? | continue
    match_expr lhs with
    | SymInterp.elem I' name' ty' is' =>
      if !(← isDefEq I I') then continue
      if !(← isDefEq name name') then continue
      if !(← isDefEq ty ty') then continue
      let mut heq? : Option Expr := none
      let matched ← isDefEq is is'
      if !matched then
        let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
        if !allAssigned then continue
        let is'' ← instantiateMVars is'
        let eqTy ← mkEq is is''
        let some heq ← runSide eqTy (← `(tactic| recon_side_int)) | continue
        heq? := some heq
      let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
      if !allAssigned then continue
      let rhs' ← instantiateMVars rhs
      let is'' ← instantiateMVars is'
      match_expr rhs' with
      | SymValue.real x =>
        let prf := mkAppN decl.toExpr (← mvars.mapM instantiateMVars)
        return some (x, is'', prf, heq?)
      | _ => continue
    | _ => continue
  return none

/-- Find a local hypothesis matching `I.app2 (.cutValue site w) (.int va) (.int vb) = some (.int vc)`
(for asserted cut values such as `cut@337` in FA3 `FlashAttnFwdCombine`). -/
private def findCutValueHyp (I site w va vb : Expr) :
    ReconM (Option (Expr × Expr × Option Expr × Option Expr)) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let (mvars, _, body) ← forallMetaTelescopeReducing dty
    let some (_, lhs, rhs) := body.eq? | continue
    match_expr lhs with
    | SymInterp.app2 I' fn argA argB =>
      if !(← isDefEq I I') then continue
      match_expr fn with
      | Fn2.cutValue site' w' =>
        if !(← isDefEq site site') then continue
        if !(← isDefEq w w') then continue
        match_expr argA with
        | SymValue.int va' =>
          match_expr argB with
          | SymValue.int vb' =>
            let mut heqA? : Option Expr := none
            let mut heqB? : Option Expr := none
            let mA ← isDefEq va va'
            let mB ← isDefEq vb vb'
            let allAssigned ← mvars.allM fun m => m.mvarId!.isAssigned
            if !allAssigned then continue
            let va'' ← instantiateMVars va'
            let vb'' ← instantiateMVars vb'
            if !mA then
              let some hA ← runSide (← mkEq va va'') (← `(tactic| recon_side_int)) | continue
              heqA? := some hA
            if !mB then
              let some hB ← runSide (← mkEq vb vb'') (← `(tactic| recon_side_int)) | continue
              heqB? := some hB
            let rhs' ← instantiateMVars rhs
            match_expr rhs' with
            | Option.some _ val =>
              match_expr val with
              | SymValue.int vc =>
                let prf := mkAppN decl.toExpr (← mvars.mapM instantiateMVars)
                return some (vc, prf, heqA?, heqB?)
              | _ => continue
            | _ => continue
          | _ => continue
        | _ => continue
      | _ => continue
    | _ => continue
  return none

/-- Upgrade an `ExtReal ℝ` denotation when local context establishes `x = ⊥` or `x = ofReal m`. -/
private def refineExtReal (x prf : Expr) : ReconM DenoteRes := do
  match_expr x with
  | SymValue.ofReal r => return .real r prf
  | Bot.bot _ _ => return .negInf prf
  | _ => pure ()
  let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let some (_, lhs, rhs) := dty.eq? | continue
    if ← isDefEq lhs x then
      if ← isDefEq rhs botE then
        return .negInf (← mkAppM ``denote_extReal_cast #[prf, decl.toExpr])
      match_expr rhs with
      | SymValue.ofReal m =>
        return .real m (← mkAppM ``denote_extReal_cast #[prf, decl.toExpr])
      | _ => pure ()
  return .extReal x prf

/-! ### General lockstep witness extraction for `CellDecodesTo` (arbitrary 0D..kD views) -/

/-- Unfold head definitions and `let` bindings until a `SymTerm` constructor is exposed. -/
private partial def whnfSymTerm (t : Expr) : MetaM Expr :=
  whnf t

/-- Walk `(tL, tR)` in lockstep (with DAG memoization) to record untrusted `(name, ty, idxTerm)`
witness hints mapping each `decodeFloat fmt (initCell w addr)` in `tL` to its corresponding
`specElem name ty idxTerm` in `tR`. Also gathers all `(depth, ViewHint)` occurrences in `tR` as a
commutativity/restructuring fallback. Works for arbitrary dimensions, varlen, `div`/`rem`, and swizzles. -/
private partial def collectViewHints (tL tR : Expr) : MetaM (Std.HashMap Expr (Array ViewHint) × Array (Nat × ViewHint)) := do
  let rec visitR (depth : Nat) (e : Expr) :
      StateT (Std.HashSet (Nat × Expr) × Array (Nat × ViewHint)) MetaM Unit := do
    if (← get).1.contains (depth, e) then return
    modify fun (vis, acc) => (vis.insert (depth, e), acc)
    let ew ← whnfSymTerm e
    match_expr ew with
    | SymTerm.app1 f a =>
      let fw ← whnf f
      match_expr fw with
      | Fn1.specElem name ty =>
        modify fun (vis, acc) => (vis, acc.push (depth, { name, ty, idxTerm := a }))
      | _ => visitR depth a
    | SymTerm.app2 _ a b =>
      visitR depth a; visitR depth b
    | SymTerm.app3 f a b c =>
      let fw ← whnf f
      visitR depth a; visitR depth b
      match_expr fw with
      | Fn3.reduce _ _ => visitR (depth + 1) c
      | _ => visitR depth c
    | _ => pure ()
  let rec visitPair (eL eR : Expr) :
      StateT (Std.HashSet (Expr × Expr) × Std.HashMap Expr (Array ViewHint)) MetaM Unit := do
    if (← get).1.contains (eL, eR) then return
    modify fun (vis, m) => (vis.insert (eL, eR), m)
    let wL ← whnfSymTerm eL
    let wR ← whnfSymTerm eR
    let recordHint (key : Expr) (h : ViewHint) :
        StateT (Std.HashSet (Expr × Expr) × Std.HashMap Expr (Array ViewHint)) MetaM Unit :=
      modify fun (vis, m) =>
        let cur := m[key]?.getD #[]
        (vis, m.insert key (cur.push h))
    -- Check direct `decodeFloat (initCell addr)` ↔ `specElem name ty idx`
    match_expr wL with
    | SymTerm.app1 fL aL =>
      let fwL ← whnf fL
      match_expr fwL with
      | Fn1.decodeFloat _ =>
        match_expr wR with
        | SymTerm.app1 fR aR =>
          let fwR ← whnf fR
          match_expr fwR with
          | Fn1.specElem name ty =>
            let h : ViewHint := { name, ty, idxTerm := aR }
            recordHint eL h
            recordHint wL h
            return
          | Fn1.cvtData _ _ _ _ _ _ =>
            visitPair wL aR; return
          | _ => pure ()
        | _ => pure ()
      | Fn1.cvtData _ _ _ _ _ _ =>
        match_expr wR with
        | SymTerm.app1 fR _ =>
          let fwR ← whnf fR
          match_expr fwR with
          | Fn1.specElem _ _ =>
            visitPair aL wR; return
          | _ => pure ()
        | _ => pure ()
      | _ => pure ()
    | _ => pure ()
    -- Structural lockstep recursion
    match_expr wL with
    | SymTerm.app1 _ aL =>
      match_expr wR with
      | SymTerm.app1 _ aR => visitPair aL aR
      | _ => pure ()
    | SymTerm.app2 _ aL bL =>
      match_expr wR with
      | SymTerm.app2 _ aR bR => visitPair aL aR; visitPair bL bR
      | _ => pure ()
    | SymTerm.app3 _ aL bL cL =>
      match_expr wR with
      | SymTerm.app3 _ aR bR cR => visitPair aL aR; visitPair bL bR; visitPair cL cR
      | _ => pure ()
    | _ => pure ()
  let (_, (_, hints)) ← (visitPair tL tR).run ({}, {})
  let (_, (_, allElems)) ← (visitR 0 tR).run ({}, #[])
  return (hints, allElems)

/-- Extract elements `#[w₀, ..., w_{d-1}]` from a concrete `List ℤ` expression. -/
private partial def extractListElems (e : Expr) : MetaM (Option (Array Expr)) := do
  let ew ← whnf e
  match_expr ew with
  | List.nil _ => return some #[]
  | List.cons _ hd tl =>
    let some rest ← extractListElems tl | return none
    return some (#[hd] ++ rest)
  | _ => return none

/-- Given concrete witness coordinates `coords : Array Expr` (of any dimension `0..k`), instantiate
any matching `CellDecodesTo` local hypothesis of arity `coords.size` and verify `addr = patAddr[coords]`
via Lean's kernel (`recon_side_int`). -/
private def tryInstantiateCellView (I w fmt addr : Expr) (coords : Array Expr) :
    ReconM (Option (Expr × Expr × Option Expr)) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    let res? ← forallTelescope dty fun fvars body => do
      if fvars.size != coords.size then return none
      match_expr body with
      | CellDecodesTo I' w' fmt' patAddr rBody =>
        if !(← isDefEq I I') then return none
        if !(← isDefEq w w') then return none
        if !(← isDefEq fmt fmt') then return none
        let patInst := patAddr.replaceFVars fvars coords
        let rInst := rBody.replaceFVars fvars coords
        let prf := mkAppN decl.toExpr coords
        if ← isDefEq addr patInst then
          return some (rInst, prf, none)
        if let some heq ← runSide (← mkEq addr patInst) (← `(tactic| recon_side_int)) then
          return some (rInst, prf, some heq)
        return none
      | _ => return none
    if let some hit := res? then
      return some hit
  return none

/-- Extract the bound stack head `j` and tail `rest` if `s = j :: rest`. -/
private def matchListCons (s : Expr) : MetaM (Option (Expr × Expr)) := do
  let s ← whnf s
  match_expr s with
  | List.cons _ hd tl => return some (hd, tl)
  | _ => return none

/-- Compute the static length of a concrete `List ℤ` bound stack `s`. -/
private partial def listStackLen (s : Expr) : MetaM Nat := do
  match ← matchListCons s with
  | some (_, tl) => return 1 + (← listStackLen tl)
  | none => return 0

/-- Extract the `n`-th element of a concrete `List ℤ` bound stack `s`. -/
private partial def getListStackNth (s : Expr) (n : Nat) : MetaM (Option Expr) := do
  match ← matchListCons s with
  | some (hd, tl) =>
    if n == 0 then return some hd else getListStackNth tl (n - 1)
  | none => return none

/-- O(|DAG|) proof-term `let`-sharing pass: lifts every closed-bvar equality proof subterm used ≥ 2
times into a `let h_dag_i : ... := ...` binding in topological order, guaranteeing linear proof-term
size on deeply shared FA2–FA4 DAGs without polluting `LCtx` during side-condition solving. -/
private partial def shareProofDag (prf : Expr) : MetaM Expr := do
  let rec visit (e : Expr) : StateT (Std.HashMap Expr Nat × Array Expr) MetaM Unit := do
    let (m, ord) ← get
    if let some c := m[e]? then
      set (m.insert e (c + 1), ord)
      return
    set (m.insert e 1, ord)
    match e with
    | .app f x => visit f; visit x
    | .mdata _ x => visit x
    | _ => pure ()
    modify fun (m, ord) => (m, ord.push e)
  let (_, (counts, postOrder)) ← (visit prf).run ({}, #[])
  let mut shared : Array Expr := #[]
  for e in postOrder do
    if (counts[e]?.getD 0) >= 2 && e.isApp && !e.hasLooseBVars then
      let ty ← inferType e
      if ty.isEq && (← isProp ty) then
        shared := shared.push e
  if shared.isEmpty then
    return prf
  let rewriteOne (subst : Std.HashMap Expr Expr) (root : Expr) : MetaM Expr := do
    let rec go (e : Expr) : StateT (Std.HashMap Expr Expr) MetaM Expr := do
      if let some r := (← get)[e]? then return r
      if let some r := subst[e]? then
        modify fun m => m.insert e r
        return r
      let res ← match e with
        | .app f x =>
          let f' ← go f
          let x' ← go x
          pure (if f' == f && x' == x then e else .app f' x')
        | .mdata d x =>
          let x' ← go x
          pure (if x' == x then e else .mdata d x')
        | _ => pure e
      modify fun m => m.insert e res
      return res
    let (res, _) ← (go root).run {}
    return res
  let rec bindAll (idx : Nat) (fvars : Array Expr) (subst : Std.HashMap Expr Expr) : MetaM Expr := do
    if idx >= shared.size then
      let body ← rewriteOne subst prf
      mkLetFVars (usedLetOnly := true) fvars body
    else
      let orig := shared[idx]!
      let ty ← inferType orig
      let val ← match orig with
        | .app f x =>
          let f' ← rewriteOne subst f
          let x' ← rewriteOne subst x
          pure (.app f' x')
        | _ => rewriteOne subst orig
      withLetDecl (Name.mkSimple s!"h_dag_{idx}") ty val fun fv =>
        bindAll (idx + 1) (fvars.push fv) (subst.insert orig fv)
  bindAll 0 #[] {}

/-- Main DAG-memoized recursive synthesizer for `SymTerm.denote I s t = some v`. -/
private partial def synth (s t : Expr) : ReconM DenoteRes := do
  let st ← get
  if let some res := st.memo[(s, t)]? then
    return res
  let tw ← whnfSymTerm t
  if let some res := st.memo[(s, tw)]? then
    return res
  let res ← synthWhnf s t tw
  modify fun st => { st with memo := st.memo.insert (s, t) res |>.insert (s, tw) res }
  return res
where
  synthInt (s t : Expr) : ReconM (Expr × Expr) := do
    match ← synth s t with
    | .int z p => return (z, p)
    | _ => throwError "reconstruct_denote: expected integer denotation for {t}"

  synthReal (s t : Expr) : ReconM (Expr × Expr) := do
    match ← synth s t with
    | .real r p => return (r, p)
    | _ => throwError "reconstruct_denote: expected finite real denotation for {t}"

  synthIdx (s t : Expr) : ReconM (Expr × Expr) := do
    match ← synth s t with
    | .idx is p => return (is, p)
    | _ => throwError "reconstruct_denote: expected index list denotation for {t}"

  /-- Synthesize a scalar float operand in format `fmt`: handles both exact-real `.real (ofReal r)`
  and IEEE bit-pattern `.int z` uniformly via `SymValue.decodesAs fmt`. Returns `(r, hdenote, hdec)`. -/
  synthDecodesAs (s fmt t : Expr) : ReconM (Expr × Expr × Expr) := do
    match ← synth s t with
    | .real r hr =>
      let hdec ← mkAppM ``SymValue.decodesAs_real #[fmt, r]
      return (r, hr, hdec)
    | .int z hz =>
      let some (r, hbits) ← findDecodeHyp fmt z
        | throwError "reconstruct_denote: no FP.ofBits decoding for {fmt} at {z}"
      let hdec ← mkAppM ``SymValue.decodesAs_int #[hbits]
      return (r, hz, hdec)
    | _ => throwError "reconstruct_denote: expected real or float-bits denotation for {t}"

  /-- Evaluate an untrusted `ViewHint.idxTerm` under bound stack `s` to produce concrete `ℤ` coords. -/
  evalHintCoords (s idxTerm : Expr) : ReconM (Option (Array Expr)) := do
    try
      let iw ← whnfSymTerm idxTerm
      match_expr iw with
      | SymTerm.const z =>
        if (← getIntLit? z) == some 0 then return some #[]
        else return none
      | _ =>
        let (isExpr, _) ← synthIdx s iw
        extractListElems isExpr
    catch _ =>
      return none

  /-- Lift `decodeFloat fmt (initCell w addr)` via `CellDecodesTo` using lockstep witness hints
  (with 0D and `tR`-pool fallbacks), verifying `addr = patAddr[coords]` in Lean's kernel. -/
  findCellViewByHints (I s w fmt addr origDecode whnfDecode : Expr) :
      ReconM (Option (Expr × Expr × Option Expr)) := do
    let st ← get
    -- 1. Direct lockstep witness hints (O(1) fast path for arbitrary 0D..kD views)
    let directHints := (st.viewHints[origDecode]?.getD #[]) ++ (st.viewHints[whnfDecode]?.getD #[])
    for h in directHints do
      if let some coords ← evalHintCoords s h.idxTerm then
        if let some hit ← tryInstantiateCellView I w fmt addr coords then
          return some hit
    -- 2. 0D scalar view fallback (no index witness needed)
    if let some hit ← tryInstantiateCellView I w fmt addr #[] then
      return some hit
    -- 3. `tR` specElem pool fallback (handles commutativity / restructuring between `raw` and `lifted`)
    let depth ← listStackLen s
    for (d, h) in st.allSpecElems do
      if d <= depth then
        if let some coords ← evalHintCoords s h.idxTerm then
          if let some hit ← tryInstantiateCellView I w fmt addr coords then
            return some hit
    return none

  synthWhnf (s origT t : Expr) : ReconM DenoteRes := do
    let I := (← get).I
    match_expr t with
    | SymTerm.const z =>
      let prf ← mkAppM ``denote_const #[I, s, z]
      return .int z prf
    | SymTerm.var v =>
      let vw ← whnf v
      match_expr vw with
      | Var.bound idx =>
        let some n := (← whnf idx).rawNatLit?
          | throwError "reconstruct_denote: non-literal bound index {idx}"
        let some val ← getListStackNth s n
          | throwError "reconstruct_denote: bound {n} out of range for stack {s}"
        let lhsGet ← mkAppM ``GetElem?.getElem? #[s, mkNatLit n]
        let rhsSome ← mkAppOptM ``Option.some #[mkConst ``Int, val]
        let hget ← runSide! "bound nth" (← mkEq lhsGet rhsSome) (← `(tactic| rfl))
        return .int val (← mkAppM ``denote_bound_nth #[I, s, mkNatLit n, val, hget])
      | _ =>
        let some res ← findVarHyp I s vw
          | throwError "reconstruct_denote: no hypothesis for variable {vw}"
        return res
    | SymTerm.app1 f a => synthApp1 s origT t f a
    | SymTerm.app2 f a b => synthApp2 s f a b
    | SymTerm.app3 f a b c => synthApp3 s f a b c
    | _ => throwError "reconstruct_denote: unsupported SymTerm {t}"

  synthApp1 (s origT whnfT f a : Expr) : ReconM DenoteRes := do
    let I := (← get).I
    let fw ← whnf f
    match_expr fw with
    | Fn1.real op =>
      let opw ← whnf op
      match_expr opw with
      | RUn.ofInt =>
        let aw ← whnfSymTerm a
        match_expr aw with
        | SymTerm.const z =>
          let zLit? ← getIntLit? z
          if zLit? == some 1 then
            let oneR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
            return .real oneR (← mkAppM ``denote_real_one #[I, s])
          else if zLit? == some 0 then
            let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
            return .real zeroR (← mkAppM ``denote_real_zero #[I, s])
          else
            let (vz, hz) ← synthInt s aw
            let rz ← mkAppOptM ``Int.cast #[mkConst ``Real, none, vz]
            return .real rz (← mkAppM ``denote_real_ofInt #[I, s, hz])
        | _ =>
          let (vz, hz) ← synthInt s aw
          let rz ← mkAppOptM ``Int.cast #[mkConst ``Real, none, vz]
          return .real rz (← mkAppM ``denote_real_ofInt #[I, s, hz])
      | RUn.neg =>
        let (r, hr) ← synthReal s a
        return .real (← mkAppM ``Neg.neg #[r]) (← mkAppM ``denote_real_neg #[I, s, hr])
      | RUn.abs =>
        let (r, hr) ← synthReal s a
        return .real (← mkAppM ``abs #[r]) (← mkAppM ``denote_real_abs #[I, s, hr])
      | RUn.exp =>
        match ← synth s a with
        | .real r hr =>
          return .real (← mkAppM ``Real.exp #[r]) (← mkAppM ``denote_real_exp #[I, s, hr])
        | .extReal x hx =>
          -- Compositional masked-exp: `exp (if P then ofReal r else ⊥) = if P then exp r else 0`
          let iteHit? : Option DenoteRes ← do
            match_expr x with
            | ite _ prop decInst tB fB =>
              match_expr tB with
              | SymValue.ofReal r =>
                let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
                if ← isDefEq fB botE then
                  let expR ← mkAppM ``Real.exp #[r]
                  let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
                  let resR ← mkAppOptM ``ite #[mkConst ``Real, prop, decInst, expR, zeroR]
                  let prf ← mkAppOptM ``denote_real_exp_ite_ofReal_bot #[I, s, a, prop, decInst, r, hx]
                  pure (some (.real resR prf))
                else pure none
              | _ => pure none
            | _ => pure none
          if let some res := iteHit? then return res
          let topE ← mkAppOptM ``Top.top #[← mkAppM ``ExtReal #[mkConst ``Real], none]
          let htop ← runSide! "exp extReal ≠ ⊤" (← mkAppM ``Ne #[x, topE]) (← `(tactic| recon_side_extreal_ne_top))
          return .real (← mkAppM ``expExt #[x]) (← mkAppM ``denote_real_exp_extReal #[I, s, hx, htop])
        | .negInf hbot =>
          let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
          let topE ← mkAppOptM ``Top.top #[← mkAppM ``ExtReal #[mkConst ``Real], none]
          let htop ← runSide! "bot ≠ top" (← mkAppM ``Ne #[botE, topE]) (← `(tactic| decide))
          return .real (← mkAppM ``expExt #[botE]) (← mkAppM ``denote_real_exp_extReal #[I, s, hbot, htop])
        | _ => throwError "reconstruct_denote: unexpected exp operand {a}"
      | RUn.tanh =>
        let (r, hr) ← synthReal s a
        return .real (← mkAppM ``Real.tanh #[r]) (← mkAppM ``denote_real_tanh #[I, s, hr])
      | RUn.sqrt =>
        let (r, hr) ← synthReal s a
        let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
        let hnn ← runSide! "sqrt nonneg" (← mkAppM ``LE.le #[zeroR, r]) (← `(tactic| recon_side_real_nonneg))
        return .real (← mkAppM ``Real.sqrt #[r]) (← mkAppM ``denote_real_sqrt #[I, s, hr, hnn])
      | RUn.log =>
        let (r, hr) ← synthReal s a
        let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
        if let some hpos ← runSide (← mkAppM ``LT.lt #[zeroR, r]) (← `(tactic| recon_side_real_pos)) then
          return .real (← mkAppM ``Real.log #[r]) (← mkAppM ``denote_real_log #[I, s, hr, hpos])
        if let some hzero ← runSide (← mkEq r zeroR) (← `(tactic| recon_side_real_zero)) then
          return .negInf (← mkAppM ``denote_real_log_zero #[I, s, hr, hzero])
        throwError "reconstruct_denote: failed to discharge log side condition (0 < {r} or {r} = 0)"
      | RUn.pow n =>
        let (r, hr) ← synthReal s a
        return .real (← mkAppM ``HPow.hPow #[r, n]) (← mkAppM ``denote_real_pow #[I, s, n, hr])
      | RUn.pi =>
        return .real (mkConst ``Real.pi) (← mkAppM ``denote_real_pi #[I, s, a])
      | RUn.negInf =>
        return .negInf (← mkAppM ``denote_real_negInf #[I, s, a])
      | _ => throwError "reconstruct_denote: unsupported RUn {opw}"
    | Fn1.cvt ss st sd dt dw =>
      let ssw ← whnf ss; let sdw ← whnf sd
      let (va, ha) ← synthInt s a
      -- Signed wrap-preserving conversion (`v % 2^st ↦ v % 2^dt` for `-2^(st-1) ≤ v < 2^(st-1)`)
      if ssw.isConstOf ``Bool.true && (← isDefEq dt dw) then
        let modHit? : Option DenoteRes ← do
          match_expr va with
          | HMod.hMod _ _ _ _ v modulus =>
            let twoPowSt ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[st]]
            if ← isDefEq modulus twoPowSt then
              let limS ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[st], mkNatLit 1]]
              let negLimS ← mkAppM ``Neg.neg #[limS]
              let hlo? ← runSide (← mkAppM ``LE.le #[negLimS, v]) (← `(tactic| recon_side_int))
              let hhi? ← runSide (← mkAppM ``LT.lt #[v, limS]) (← `(tactic| recon_side_int))
              match hlo?, hhi? with
              | some hlo, some hhi =>
                let hdw ← mkEqRefl dt
                let resZ ← mkAppM ``HMod.hMod #[v, ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[dt]]]
                let prf ← mkAppOptM ``rule_cvt_s_mod #[I, s, st, dt, dw, sd, a, v, hdw, ha, hlo, hhi]
                pure (some (.int resZ prf))
              | _, _ => pure none
            else pure none
          | _ => pure none
        if let some res := modHit? then return res
      let hle ← runSide! "cvt width" (← mkAppM ``LE.le #[← mkAppM ``Width.bits #[st], ← mkAppM ``Width.bits #[dt]])
        (← `(tactic| recon_side_int))
      let h0 ← runSide! "cvt nonneg" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
      if ssw.isConstOf ``Bool.true && (← isDefEq dt dw) then
        let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[st], mkNatLit 1]]
        let hlt ← runSide! "cvt sext upper" (← mkAppM ``LT.lt #[va, lim]) (← `(tactic| recon_side_int))
        return .int va (← mkAppOptM ``rule_cvt_sext_nonneg_any #[I, s, st, dt, sd, a, va, hle, ha, h0, hlt])
      else if ssw.isConstOf ``Bool.false && sdw.isConstOf ``Bool.false && (← isDefEq dt dw) then
        let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[st]]
        let hlt ← runSide! "cvt zext upper" (← mkAppM ``LT.lt #[va, lim]) (← `(tactic| recon_side_int))
        return .int va (← mkAppM ``rule_cvt_zext #[I, s, hle, ha, h0, hlt])
      else
        throwError "reconstruct_denote: unsupported cvt {fw}"
    | Fn1.pnot =>
      let (va, ha) ← synthInt s a
      return .int (← mkAppM ``HSub.hSub #[mkIntLit 1, va]) (← mkAppM ``denote_pnot #[I, s, ha])
    | Fn1.initCell w =>
      let (addr, haddr) ← synthInt s a
      let some (_, z, hcell, heq?) ← findInitCellHyp I w addr
        | throwError "reconstruct_denote: no initCell hyp for width {w} at {addr}"
      let haddr' ← match heq? with
        | none => pure haddr
        | some heq => mkAppM ``denote_int_cast #[haddr, heq]
      return .int z (← mkAppM ``denote_initCell #[I, s, w, haddr', hcell])
    | Fn1.lo p =>
      -- Fast path: `lo (initCell wWide addr)` with a compatibility hypothesis in context
      let aw ← whnfSymTerm a
      let initHit? : Option DenoteRes ← do
        match_expr aw with
        | SymTerm.app1 fInner addrTerm =>
          let fInnerW ← whnf fInner
          match_expr fInnerW with
          | Fn1.initCell wWide =>
            let (addr, haddr) ← synthInt s addrTerm
            match ← findInitCellHyp I wWide addr with
            | none => pure none
            | some (_, zWide, hWide, heq?) =>
              match ← findHalfCompatHyp false p zWide with
              | none => pure none
              | some (zLo, hcompat) =>
                let haddr' ← match heq? with
                  | none => pure haddr
                  | some heq => mkAppM ``denote_int_cast #[haddr, heq]
                pure (some (DenoteRes.int zLo (← mkAppM ``denote_lo_initCell_val #[I, s, p, wWide, haddr', hWide, hcompat])))
          | _ => pure none
        | _ => pure none
      if let some res := initHit? then return res
      -- General integer fallback: `lo p a = a % 2 ^ p.part.bits`
      let (z, hz) ← synthInt s a
      let prf ← mkAppM ``denote_lo_int #[I, s, p, hz]
      if let some (zLo, hcompat) ← findHalfCompatHyp false p z then
        return .int zLo (← mkAppM ``denote_int_cast #[prf, hcompat])
      let bitsExpr ← mkAppM ``Width.bits #[← mkAppM ``PackTy.part #[p]]
      let resZ ← mkAppM ``HMod.hMod #[z, ← mkAppM ``HPow.hPow #[mkIntLit 2, bitsExpr]]
      return .int resZ prf
    | Fn1.hi p =>
      -- Fast path: `hi (initCell wWide addr)` with a compatibility hypothesis in context
      let aw ← whnfSymTerm a
      let initHit? : Option DenoteRes ← do
        match_expr aw with
        | SymTerm.app1 fInner addrTerm =>
          let fInnerW ← whnf fInner
          match_expr fInnerW with
          | Fn1.initCell wWide =>
            let (addr, haddr) ← synthInt s addrTerm
            match ← findInitCellHyp I wWide addr with
            | none => pure none
            | some (_, zWide, hWide, heq?) =>
              match ← findHalfCompatHyp true p zWide with
              | none => pure none
              | some (zHi, hcompat) =>
                let haddr' ← match heq? with
                  | none => pure haddr
                  | some heq => mkAppM ``denote_int_cast #[haddr, heq]
                pure (some (DenoteRes.int zHi (← mkAppM ``denote_hi_initCell_val #[I, s, p, wWide, haddr', hWide, hcompat])))
          | _ => pure none
        | _ => pure none
      if let some res := initHit? then return res
      -- General integer fallback: `hi p a = a / 2 ^ p.part.bits % 2 ^ p.part.bits`
      let (z, hz) ← synthInt s a
      let prf ← mkAppM ``denote_hi_int #[I, s, p, hz]
      if let some (zHi, hcompat) ← findHalfCompatHyp true p z then
        return .int zHi (← mkAppM ``denote_int_cast #[prf, hcompat])
      let bitsExpr ← mkAppM ``Width.bits #[← mkAppM ``PackTy.part #[p]]
      let twoPow ← mkAppM ``HPow.hPow #[mkIntLit 2, bitsExpr]
      let resZ ← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[z, twoPow], twoPow]
      return .int resZ prf
    | Fn1.decodeFloat fmt =>
      -- Fast path: memory-view lifting (`decodeFloat fmt (initCell w addr)` via `CellDecodesTo`)
      let aw ← whnfSymTerm a
      let viewHit? : Option DenoteRes ← do
        match_expr aw with
        | SymTerm.app1 fInner addrTerm =>
          let fInnerW ← whnf fInner
          match_expr fInnerW with
          | Fn1.initCell w =>
            let (addr, haddr) ← synthInt s addrTerm
            if let some (r, hview, heq?) ← findCellViewByHints I s w fmt addr origT whnfT then
              let haddr' ← match heq? with
                | none => pure haddr
                | some heq => mkAppM ``denote_int_cast #[haddr, heq]
              let prf ← mkAppM ``denote_decodeFloat_initCell_view #[I, s, fmt, w, haddr', hview]
              pure (some (DenoteRes.real r prf))
            else
              pure none
          | _ => pure none
        | _ => pure none
      if let some res := viewHit? then
        return res
      -- Fallback: point-wise `initCell` or scalar parameter + `FP.ofBits` hypothesis
      let (z, hz) ← synthInt s a
      let some (r, hdec) ← findDecodeHyp fmt z
        | throwError "reconstruct_denote: no FP.ofBits hyp for {fmt} {z}"
      return .real r (← mkAppM ``denote_decodeFloat_val #[I, s, fmt, hz, hdec])
    | Fn1.specElem name ty =>
      let aw ← whnfSymTerm a
      let isNil ← do
        match_expr aw with
        | SymTerm.const z => pure ((← getIntLit? z) == some 0)
        | _ => pure false
      if isNil then
        let nilIs := mkApp (mkConst ``List.nil [0]) (mkConst ``Int)
        if let some (r, _, helem, _) ← findSpecElemHyp I name ty nilIs then
          return .real r (← mkAppM ``denote_specElem_nil_real #[I, s, name, ty, helem])
        if let some (z, _, helem, _) ← findSpecElemIntHyp I name ty nilIs then
          return .int z (← mkAppM ``denote_specElem_nil_int #[I, s, name, ty, helem])
        if let some (x, _, helem, _) ← findSpecElemExtRealHyp I name ty nilIs then
          return ← refineExtReal x (← mkAppM ``denote_specElem_nil_extReal #[I, s, name, ty, helem])
        throwError "reconstruct_denote: no specElem hyp for {name} []"
      else
        let (is, his) ← synthIdx s aw
        if let some (r, _, helem, heq?) ← findSpecElemHyp I name ty is then
          let his' ← match heq? with
            | none => pure his
            | some heq => mkAppM ``denote_idx_cast #[his, heq]
          return .real r (← mkAppM ``denote_specElem_real #[I, s, name, ty, his', helem])
        if let some (z, _, helem, heq?) ← findSpecElemIntHyp I name ty is then
          let his' ← match heq? with
            | none => pure his
            | some heq => mkAppM ``denote_idx_cast #[his, heq]
          return .int z (← mkAppM ``denote_specElem_int #[I, s, name, ty, his', helem])
        if let some (x, _, helem, heq?) ← findSpecElemExtRealHyp I name ty is then
          let his' ← match heq? with
            | none => pure his
            | some heq => mkAppM ``denote_idx_cast #[his, heq]
          return ← refineExtReal x (← mkAppM ``denote_specElem_extReal #[I, s, name, ty, his', helem])
        throwError "reconstruct_denote: no specElem hyp for {name} {is}"
    | Fn1.cvtData ir m dt st dw sw =>
      let some hExact := (← get).exactI?
        | throwError "reconstruct_denote: cvtData requires ExactFloatInterp hypothesis"
      let irw ← whnf ir
      match_expr irw with
      | Option.none _ =>
        let dtw ← whnf dt; let stw ← whnf st
        match_expr dtw with
        | CTy.flt dft =>
          match_expr stw with
          | CTy.flt sft =>
            let hm ← runSide! "cvtData sat = false" (← mkEq (← mkAppM ``FMods.sat #[m]) (mkConst ``Bool.false))
              (← `(tactic| first | rfl | decide | assumption))
            let hdt ← runSide! "cvtData dt.packed = false" (← mkEq (← mkAppM ``FTy.packed #[dft]) (mkConst ``Bool.false))
              (← `(tactic| first | rfl | decide | assumption))
            let hst ← runSide! "cvtData st.packed = false" (← mkEq (← mkAppM ``FTy.packed #[sft]) (mkConst ``Bool.false))
              (← `(tactic| first | rfl | decide | assumption))
            let hdw ← runSide! "cvtData dw = dt.width" (← mkEq dw (← mkAppM ``FTy.width #[dft]))
              (← `(tactic| first | rfl | decide | assumption))
            let hsw ← runSide! "cvtData sw = st.width" (← mkEq sw (← mkAppM ``FTy.width #[sft]))
              (← `(tactic| first | rfl | decide | assumption))
            let stFmt ← mkAppM ``FTy.fmt #[sft]
            let (r, ha, hdec) ← synthDecodesAs s stFmt a
            return .real r (← mkAppM ``denote_cvtData_flt #[hExact, s, m, dft, sft, dw, sw, hm, hdt, hst, hdw, hsw, ha, hdec])
          | _ => throwError "reconstruct_denote: non-float cvtData source {stw}"
        | _ => throwError "reconstruct_denote: non-float cvtData dest {dtw}"
      | _ => throwError "reconstruct_denote: float-to-float cvtData requires irnd = none, got {irw}"
    | Fn1.fun1 op m t =>
      let some hExact := (← get).exactI?
        | throwError "reconstruct_denote: fun1 requires ExactFloatInterp hypothesis"
      let hm ← runSide! "fun1 sat = false" (← mkEq (← mkAppM ``FMods.sat #[m]) (mkConst ``Bool.false))
        (← `(tactic| first | rfl | decide | assumption))
      let ht ← runSide! "fun1 packed = false" (← mkEq (← mkAppM ``FTy.packed #[t]) (mkConst ``Bool.false))
        (← `(tactic| first | rfl | decide | assumption))
      let fmt ← mkAppM ``FTy.fmt #[t]
      let (r, ha, hdec) ← synthDecodesAs s fmt a
      let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
      let twoR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 2, none]
      let opw ← whnf op
      let (resR, hres) ← match_expr opw with
        | FUn.neg => pure (← mkAppM ``Neg.neg #[r], ← mkAppM ``fp_un_neg_ofReal #[r])
        | FUn.abs => pure (← mkAppM ``abs #[r], ← mkAppM ``fp_un_abs_ofReal #[r])
        | FUn.tanh => pure (← mkAppM ``Real.tanh #[r], ← mkAppM ``fp_un_tanh_ofReal #[r])
        | FUn.exp => pure (← mkAppM ``Real.exp #[r], ← mkAppM ``fp_un_exp_ofReal #[r])
        | FUn.ex2 =>
          let log2 ← mkAppM ``Real.log #[twoR]
          pure (← mkAppM ``Real.exp #[← mkAppM ``HMul.hMul #[r, log2]], ← mkAppM ``fp_un_ex2_ofReal #[r])
        | FUn.rcp =>
          let hne ← runSide! "fun1 rcp nonzero" (← mkAppM ``Ne #[r, zeroR]) (← `(tactic| recon_side_real_ne))
          pure (← mkAppM ``Inv.inv #[r], ← mkAppM ``fp_un_rcp_ofReal #[hne])
        | FUn.sqrt =>
          let hnn ← runSide! "fun1 sqrt nonneg" (← mkAppM ``LE.le #[zeroR, r]) (← `(tactic| recon_side_real_nonneg))
          pure (← mkAppM ``Real.sqrt #[r], ← mkAppM ``fp_un_sqrt_ofReal #[hnn])
        | FUn.rsqrt =>
          let hpos ← runSide! "fun1 rsqrt pos" (← mkAppM ``LT.lt #[zeroR, r]) (← `(tactic| recon_side_real_pos))
          pure (← mkAppM ``Inv.inv #[← mkAppM ``Real.sqrt #[r]], ← mkAppM ``fp_un_rsqrt_ofReal #[hpos])
        | FUn.log =>
          let hpos ← runSide! "fun1 log pos" (← mkAppM ``LT.lt #[zeroR, r]) (← `(tactic| recon_side_real_pos))
          pure (← mkAppM ``Real.log #[r], ← mkAppM ``fp_un_log_ofReal #[hpos])
        | FUn.lg2 =>
          let hpos ← runSide! "fun1 lg2 pos" (← mkAppM ``LT.lt #[zeroR, r]) (← `(tactic| recon_side_real_pos))
          let log2 ← mkAppM ``Real.log #[twoR]
          pure (← mkAppM ``HDiv.hDiv #[← mkAppM ``Real.log #[r], log2], ← mkAppM ``fp_un_lg2_ofReal #[hpos])
        | _ => throwError "reconstruct_denote: unsupported fun1 {opw}"
      return .real resR (← mkAppM ``denote_fun1 #[hExact, s, op, m, t, hm, ht, ha, hdec, hres])
    | _ => throwError "reconstruct_denote: unsupported Fn1 {fw}"

  synthApp2 (s f a b : Expr) : ReconM DenoteRes := do
    let I := (← get).I
    let fw ← whnf f
    match_expr fw with
    | Fn2.idxCons =>
      let (i, hi) ← synthInt s a
      let bw ← whnfSymTerm b
      let isNil ← do
        match_expr bw with
        | SymTerm.const z => pure ((← getIntLit? z) == some 0)
        | _ => pure false
      if isNil then
        let nilIs := mkApp (mkConst ``List.nil [0]) (mkConst ``Int)
        let is := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Int) i nilIs
        return .idx is (← mkAppM ``denote_idxCons_nil #[I, s, hi])
      else
        let (tl, htl) ← synthIdx s bw
        let is := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Int) i tl
        return .idx is (← mkAppM ``denote_idxCons_cons #[I, s, hi, htl])
    | Fn2.ibin op t =>
      let opw ← whnf op
      match_expr opw with
      | IBin.and =>
        -- Fast paths for bitmask `2^k - 1`:
        -- 1. `a & (2^k - 1) = a` when `0 ≤ a < 2^k` (`rule_lowBitsBelow`)
        -- 2. `a & (2^k - 1) = a % 2^k` when `0 ≤ a < 2^w` (`rule_ibin_and_mask_eq_emod`)
        let bw ← whnfSymTerm b
        let maskHit? : Option DenoteRes ← do
          match_expr bw with
          | SymTerm.const mask =>
            if let some mLit ← getIntLit? mask then
              if let some k := pow2MinusOne? mLit then
                let (va, ha) ← synthInt s a
                let wBits ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]
                let ht? ← runSide (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
                let hk? ← runSide (← mkAppM ``LE.le #[mkNatLit k, wBits]) (← `(tactic| recon_side_int))
                let h0? ← runSide (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
                let limK ← mkAppM ``HPow.hPow #[mkIntLit 2, mkNatLit k]
                let hltK? ← runSide (← mkAppM ``LT.lt #[va, limK]) (← `(tactic| recon_side_int))
                match ht?, hk?, h0?, hltK? with
                | some ht, some hk, some h0, some hltK =>
                  pure (some (.int va (← mkAppOptM ``rule_lowBitsBelow #[I, s, t, a, va, mkNatLit k, ht, hk, ha, h0, hltK])))
                | some ht, some hk, some h0, none =>
                  let limW ← mkAppM ``HPow.hPow #[mkIntLit 2, wBits]
                  if let some hltW ← runSide (← mkAppM ``LT.lt #[va, limW]) (← `(tactic| recon_side_int)) then
                    let resZ ← mkAppM ``HMod.hMod #[va, limK]
                    pure (some (.int resZ (← mkAppOptM ``rule_ibin_and_mask_eq_emod #[I, s, t, a, va, mkNatLit k, ht, hk, ha, h0, hltW])))
                  else
                    pure none
                | _, _, _, _ => pure none
              else pure none
            else pure none
          | _ => pure none
        if let some res := maskHit? then return res
        -- General BitVec fallback (arbitrary bitmasks, FA2–FA4 lane arithmetic)
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let wBits ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]
        let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, wBits]
        let ht ← runSide! "and non-signed" (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s])
          (← `(tactic| recon_side_int))
        let ha0 ← runSide! "and a ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
        let halt ← runSide! "and a < 2^w" (← mkAppM ``LT.lt #[va, lim]) (← `(tactic| recon_side_int))
        let hb0 ← runSide! "and b ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, vb]) (← `(tactic| recon_side_int))
        let hblt ← runSide! "and b < 2^w" (← mkAppM ``LT.lt #[vb, lim]) (← `(tactic| recon_side_int))
        let bvA ← mkAppM ``BitVec.ofNat #[wBits, ← mkAppM ``Int.toNat #[va]]
        let bvB ← mkAppM ``BitVec.ofNat #[wBits, ← mkAppM ``Int.toNat #[vb]]
        let resZ ← mkAppOptM ``Int.ofNat #[← mkAppM ``BitVec.toNat #[← mkAppM ``HAnd.hAnd #[bvA, bvB]]]
        return .int resZ (← mkAppOptM ``rule_ibin_and_bv #[I, s, t, a, b, va, vb, ht, ha, hb, ha0, halt, hb0, hblt])
      | IBin.xor =>
        -- General BitVec XOR (FA2–FA4 smem bank-conflict swizzles & warp-shuffle lane XOR)
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let wBits ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]
        let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, wBits]
        let ht ← runSide! "xor non-signed" (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s])
          (← `(tactic| recon_side_int))
        let ha0 ← runSide! "xor a ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
        let halt ← runSide! "xor a < 2^w" (← mkAppM ``LT.lt #[va, lim]) (← `(tactic| recon_side_int))
        let hb0 ← runSide! "xor b ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, vb]) (← `(tactic| recon_side_int))
        let hblt ← runSide! "xor b < 2^w" (← mkAppM ``LT.lt #[vb, lim]) (← `(tactic| recon_side_int))
        let bvA ← mkAppM ``BitVec.ofNat #[wBits, ← mkAppM ``Int.toNat #[va]]
        let bvB ← mkAppM ``BitVec.ofNat #[wBits, ← mkAppM ``Int.toNat #[vb]]
        let resZ ← mkAppOptM ``Int.ofNat #[← mkAppM ``BitVec.toNat #[← mkAppM ``HXor.hXor #[bvA, bvB]]]
        return .int resZ (← mkAppOptM ``rule_ibin_xor_bv #[I, s, t, a, b, va, vb, ht, ha, hb, ha0, halt, hb0, hblt])
      | IBin.add =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let sum ← mkAppM ``HAdd.hAdd #[va, vb]
        let tw ← whnf t
        let isSigned ← match_expr tw with
          | ITy.mk bas _ => pure ((← whnf bas).isConstOf ``Basic.s)
          | _ => pure false
        if isSigned then
          let w ← mkAppM ``ITy.width #[tw]
          let limS ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[w], mkNatLit 1]]
          let limW ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[w]]
          -- Signed wrap-canceling add (`(v % 2^w) +_s vb = v + vb` when `0 ≤ v + vb < 2^w`, e.g., `(-1) + 1 = 0`)
          let modHit? : Option DenoteRes ← do
            match_expr va with
            | HMod.hMod _ _ _ _ v modulus =>
              if ← isDefEq modulus limW then
                let negLimS ← mkAppM ``Neg.neg #[limS]
                let sumV ← mkAppM ``HAdd.hAdd #[v, vb]
                let hvLo? ← runSide (← mkAppM ``LE.le #[negLimS, v]) (← `(tactic| recon_side_int))
                let hvHi? ← runSide (← mkAppM ``LT.lt #[v, limS]) (← `(tactic| recon_side_int))
                let hb0? ← runSide (← mkAppM ``LE.le #[mkIntLit 0, vb]) (← `(tactic| recon_side_int))
                let hbHi? ← runSide (← mkAppM ``LT.lt #[vb, limS]) (← `(tactic| recon_side_int))
                let hsum0? ← runSide (← mkAppM ``LE.le #[mkIntLit 0, sumV]) (← `(tactic| recon_side_int))
                let hsumHi? ← runSide (← mkAppM ``LT.lt #[sumV, limW]) (← `(tactic| recon_side_int))
                match hvLo?, hvHi?, hb0?, hbHi?, hsum0?, hsumHi? with
                | some hvLo, some hvHi, some hb0, some hbHi, some hsum0, some hsumHi =>
                  let prf ← mkAppOptM ``rule_ibin_add_s_mod
                    #[I, s, w, a, b, v, vb, ha, hb, hvLo, hvHi, hb0, hbHi, hsum0, hsumHi]
                  pure (some (.int sumV prf))
                | _, _, _, _, _, _ => pure none
              else pure none
            | _ => pure none
          if let some res := modHit? then return res
          let ha0 ← runSide! "add.s a ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
          let haLt ← runSide! "add.s a < 2^(w-1)" (← mkAppM ``LT.lt #[va, limS]) (← `(tactic| recon_side_int))
          let hb0 ← runSide! "add.s b ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, vb]) (← `(tactic| recon_side_int))
          let hbLt ← runSide! "add.s b < 2^(w-1)" (← mkAppM ``LT.lt #[vb, limS]) (← `(tactic| recon_side_int))
          let hsum ← runSide! "add.s sum < 2^w" (← mkAppM ``LT.lt #[sum, limW]) (← `(tactic| recon_side_int))
          return .int sum (← mkAppOptM ``rule_ibin_add_s_exact #[I, s, w, a, b, va, vb, ha, hb, ha0, haLt, hb0, hbLt, hsum])
        else
          let ht ← runSide! "add non-signed"
            (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
          let h0 ← runSide! "add ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, sum]) (← `(tactic| recon_side_int))
          let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]]
          let hlt ← runSide! "add < 2^w" (← mkAppM ``LT.lt #[sum, lim]) (← `(tactic| recon_side_int))
          return .int sum (← mkAppOptM ``rule_ibin_add_exact #[I, s, t, a, b, va, vb, ht, ha, hb, h0, hlt])
      | IBin.sub =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let diff ← mkAppM ``HSub.hSub #[va, vb]
        let tw ← whnf t
        let isSigned ← match_expr tw with
          | ITy.mk bas _ => pure ((← whnf bas).isConstOf ``Basic.s)
          | _ => pure false
        if isSigned then
          let w ← mkAppM ``ITy.width #[tw]
          let limS ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[w], mkNatLit 1]]
          let limW ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[w]]
          let haLt ← runSide! "sub.s a < 2^(w-1)" (← mkAppM ``LT.lt #[va, limS]) (← `(tactic| recon_side_int))
          let hbLt ← runSide! "sub.s b < 2^(w-1)" (← mkAppM ``LT.lt #[vb, limS]) (← `(tactic| recon_side_int))
          let h0 ← runSide! "sub.s ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, diff]) (← `(tactic| recon_side_int))
          let hdiff ← runSide! "sub.s < 2^w" (← mkAppM ``LT.lt #[diff, limW]) (← `(tactic| recon_side_int))
          return .int diff (← mkAppOptM ``rule_ibin_sub_s_exact #[I, s, w, a, b, va, vb, ha, hb, haLt, hbLt, h0, hdiff])
        else
          let ht ← runSide! "sub non-signed"
            (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
          let h0 ← runSide! "sub ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, diff]) (← `(tactic| recon_side_int))
          let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]]
          let hlt ← runSide! "sub < 2^w" (← mkAppM ``LT.lt #[diff, lim]) (← `(tactic| recon_side_int))
          return .int diff (← mkAppOptM ``rule_ibin_sub_exact #[I, s, t, a, b, va, vb, ht, ha, hb, h0, hlt])
      | IBin.mulLo =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let prod ← mkAppM ``HMul.hMul #[va, vb]
        let tw ← whnf t
        let isSigned ← match_expr tw with
          | ITy.mk bas _ => pure ((← whnf bas).isConstOf ``Basic.s)
          | _ => pure false
        if isSigned then
          let w ← mkAppM ``ITy.width #[tw]
          let limS ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[w], mkNatLit 1]]
          let limW ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[w]]
          let ha0 ← runSide! "mulLo.s a ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
          let haLt ← runSide! "mulLo.s a < 2^(w-1)" (← mkAppM ``LT.lt #[va, limS]) (← `(tactic| recon_side_int))
          let hb0 ← runSide! "mulLo.s b ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, vb]) (← `(tactic| recon_side_int))
          let hbLt ← runSide! "mulLo.s b < 2^(w-1)" (← mkAppM ``LT.lt #[vb, limS]) (← `(tactic| recon_side_int))
          let hprod ← runSide! "mulLo.s < 2^w" (← mkAppM ``LT.lt #[prod, limW]) (← `(tactic| recon_side_int))
          return .int prod (← mkAppOptM ``rule_ibin_mulLo_s_exact #[I, s, w, a, b, va, vb, ha, hb, ha0, haLt, hb0, hbLt, hprod])
        else
          let ht ← runSide! "mulLo non-signed"
            (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
          let h0 ← runSide! "mulLo ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, prod]) (← `(tactic| recon_side_int))
          let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]]
          let hlt ← runSide! "mulLo < 2^w" (← mkAppM ``LT.lt #[prod, lim]) (← `(tactic| recon_side_int))
          return .int prod (← mkAppOptM ``rule_ibin_mulLo_exact #[I, s, t, a, b, va, vb, ht, ha, hb, h0, hlt])
      | IBin.div =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let quot ← mkAppM ``HDiv.hDiv #[va, vb]
        let w ← mkAppM ``ITy.width #[← whnf t]
        let limS ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[w], mkNatLit 1]]
        let ha0 ← runSide! "div.s a ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
        let haLt ← runSide! "div.s a < 2^(w-1)" (← mkAppM ``LT.lt #[va, limS]) (← `(tactic| recon_side_int))
        let hbPos ← runSide! "div.s b > 0" (← mkAppM ``LT.lt #[mkIntLit 0, vb]) (← `(tactic| recon_side_int))
        let hbLt ← runSide! "div.s b < 2^(w-1)" (← mkAppM ``LT.lt #[vb, limS]) (← `(tactic| recon_side_int))
        return .int quot (← mkAppOptM ``rule_ibin_div_s_exact #[I, s, w, a, b, va, vb, ha, hb, ha0, haLt, hbPos, hbLt])
      | IBin.rem =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let rem ← mkAppM ``HMod.hMod #[va, vb]
        let w ← mkAppM ``ITy.width #[← whnf t]
        let limS ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[w], mkNatLit 1]]
        let ha0 ← runSide! "rem.s a ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
        let haLt ← runSide! "rem.s a < 2^(w-1)" (← mkAppM ``LT.lt #[va, limS]) (← `(tactic| recon_side_int))
        let hbPos ← runSide! "rem.s b > 0" (← mkAppM ``LT.lt #[mkIntLit 0, vb]) (← `(tactic| recon_side_int))
        let hbLt ← runSide! "rem.s b < 2^(w-1)" (← mkAppM ``LT.lt #[vb, limS]) (← `(tactic| recon_side_int))
        return .int rem (← mkAppOptM ``rule_ibin_rem_s_exact #[I, s, w, a, b, va, vb, ha, hb, ha0, haLt, hbPos, hbLt])
      | IBin.or =>
        -- Unified `rule_ibin_or_eq_add_of_and_zero` (exact 2-adic split or general `BitVec` disjointness)
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let sum ← mkAppM ``HAdd.hAdd #[va, vb]
        let wBits ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]
        let ht ← runSide! "or non-signed"
          (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
        let ha0 ← runSide! "or a ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
        let hb0 ← runSide! "or b ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, vb]) (← `(tactic| recon_side_int))
        let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, wBits]
        let hsum ← runSide! "or sum < 2^w" (← mkAppM ``LT.lt #[sum, lim]) (← `(tactic| recon_side_int))
        let mut hdisj? : Option Expr := none
        -- 1. Syntactic 2-adic split on LHS (`2^k ∣ va` and `vb < 2^k`)
        if let some k ← inferPow2Factor va then
          let pow2k ← mkAppM ``HPow.hPow #[mkIntLit 2, mkNatLit k]
          if let some hblt ← runSide (← mkAppM ``LT.lt #[vb, pow2k]) (← `(tactic| recon_side_int)) then
            if let some hdiv ← runSide (← mkEq (← mkAppM ``HMod.hMod #[va, pow2k]) (mkIntLit 0))
                (← `(tactic| recon_side_int)) then
              hdisj? := some (← mkAppOptM ``bitvec_and_eq_zero_of_pow2_dvd
                #[wBits, va, vb, mkNatLit k, ha0, hb0, hblt, hdiv])
        -- 2. Symmetric 2-adic split on RHS (`2^k ∣ vb` and `va < 2^k`)
        if hdisj?.isNone then
          if let some k ← inferPow2Factor vb then
            let pow2k ← mkAppM ``HPow.hPow #[mkIntLit 2, mkNatLit k]
            if let some halt ← runSide (← mkAppM ``LT.lt #[va, pow2k]) (← `(tactic| recon_side_int)) then
              if let some hdiv ← runSide (← mkEq (← mkAppM ``HMod.hMod #[vb, pow2k]) (mkIntLit 0))
                  (← `(tactic| recon_side_int)) then
                hdisj? := some (← mkAppOptM ``bitvec_and_eq_zero_of_pow2_dvd_symm
                  #[wBits, va, vb, mkNatLit k, ha0, hb0, halt, hdiv])
        -- 3. General BitVec disjointness fallback (arbitrary bitfields / masks via `bv_decide` / `grind`)
        if hdisj?.isNone then
          let bvA ← mkAppM ``BitVec.ofNat #[wBits, ← mkAppM ``Int.toNat #[va]]
          let bvB ← mkAppM ``BitVec.ofNat #[wBits, ← mkAppM ``Int.toNat #[vb]]
          let bvZero ← mkAppOptM ``OfNat.ofNat #[← mkAppM ``BitVec #[wBits], mkRawNatLit 0, none]
          let disjTy ← mkEq (← mkAppM ``HAnd.hAnd #[bvA, bvB]) bvZero
          hdisj? ← runSide disjTy (← `(tactic| recon_side_bv))
        let some hdisj := hdisj?
          | throwError "reconstruct_denote: could not prove disjoint bit-OR for {va} | {vb}"
        return .int sum
          (← mkAppOptM ``rule_ibin_or_eq_add_of_and_zero #[I, s, t, a, b, va, vb, ht, ha, hb, ha0, hb0, hsum, hdisj])
      | _ => throwError "reconstruct_denote: unsupported IBin {opw}"
    | Fn2.shl t =>
      let bw ← whnfSymTerm b
      match_expr bw with
      | SymTerm.const kExpr =>
        let some kInt ← getIntLit? kExpr
          | throwError "reconstruct_denote: shl shift not literal {kExpr}"
        let k := kInt.toNat
        let (va, ha) ← synthInt s a
        let pow2k ← mkAppM ``HPow.hPow #[mkIntLit 2, mkNatLit k]
        let prod ← mkAppM ``HMul.hMul #[va, pow2k]
        let hk ← runSide! "shl k ≤ w"
          (← mkAppM ``LE.le #[mkNatLit k, ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]])
          (← `(tactic| recon_side_int))
        let h0 ← runSide! "shl ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, prod]) (← `(tactic| recon_side_int))
        let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]]
        let hlt ← runSide! "shl < 2^w" (← mkAppM ``LT.lt #[prod, lim]) (← `(tactic| recon_side_int))
        return .int prod (← mkAppOptM ``rule_shl_exact #[I, s, t, a, va, mkNatLit k, hk, ha, h0, hlt])
      | _ => throwError "reconstruct_denote: shl RHS not const {bw}"
    | Fn2.shr t =>
      let bw ← whnfSymTerm b
      match_expr bw with
      | SymTerm.const kExpr =>
        let some kInt ← getIntLit? kExpr
          | throwError "reconstruct_denote: shr shift not literal {kExpr}"
        let k := kInt.toNat
        let (va, ha) ← synthInt s a
        let pow2k ← mkAppM ``HPow.hPow #[mkIntLit 2, mkNatLit k]
        let quot ← mkAppM ``HDiv.hDiv #[va, pow2k]
        let ht ← runSide! "shr non-signed"
          (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
        let hk ← runSide! "shr k ≤ w"
          (← mkAppM ``LE.le #[mkNatLit k, ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]])
          (← `(tactic| recon_side_int))
        let h0 ← runSide! "shr ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, va]) (← `(tactic| recon_side_int))
        let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[← mkAppM ``ITy.width #[t]]]
        let hlt ← runSide! "shr < 2^w" (← mkAppM ``LT.lt #[va, lim]) (← `(tactic| recon_side_int))
        return .int quot (← mkAppOptM ``rule_shr_exact #[I, s, t, a, va, mkNatLit k, ht, hk, ha, h0, hlt])
      | _ => throwError "reconstruct_denote: shr RHS not const {bw}"
    | Fn2.mulWide t =>
      let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
      let prod ← mkAppM ``HMul.hMul #[va, vb]
      let ht ← runSide! "mulWide non-signed"
        (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
      let hw ← runSide! "mulWide ≠ w64"
        (← mkAppM ``Ne #[← mkAppM ``ITy.width #[t], mkConst ``Width.w64]) (← `(tactic| recon_side_int))
      let h0 ← runSide! "mulWide ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, prod]) (← `(tactic| recon_side_int))
      let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[← mkAppM ``Width.dbl #[← mkAppM ``ITy.width #[t]]]]
      let hlt ← runSide! "mulWide < 2^(2w)" (← mkAppM ``LT.lt #[prod, lim]) (← `(tactic| recon_side_int))
      return .int prod (← mkAppOptM ``rule_mulWide_exact #[I, s, t, a, b, va, vb, ht, hw, ha, hb, h0, hlt])
    | Fn2.setp cmp t =>
      let cmpw ← whnf cmp; let tw ← whnf t
      match_expr cmpw with
      | Cmp.lt =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        match_expr tw with
        | ITy.mk bas w =>
          let basw ← whnf bas
          let condProp ← mkAppM ``LT.lt #[va, vb]
          let resZ ← mkAppM ``ite #[condProp, mkIntLit 1, mkIntLit 0]
          if basw.isConstOf ``Basic.s then
            let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[w], mkNatLit 1]]
            let haLt ← runSide! "setp.lt.s a < 2^(w-1)" (← mkAppM ``LT.lt #[va, lim]) (← `(tactic| recon_side_int))
            let hbLt ← runSide! "setp.lt.s b < 2^(w-1)" (← mkAppM ``LT.lt #[vb, lim]) (← `(tactic| recon_side_int))
            return .int resZ (← mkAppOptM ``rule_setp_lt_s_nonneg #[I, s, w, a, b, va, vb, ha, hb, haLt, hbLt])
          else if basw.isConstOf ``Basic.u then
            return .int resZ (← mkAppOptM ``rule_setp_lt_u_exact #[I, s, w, a, b, va, vb, ha, hb])
          else
            throwError "reconstruct_denote: unsupported setp.lt type {tw}"
        | _ => throwError "reconstruct_denote: non-ITy setp {tw}"
      | Cmp.eq =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        match_expr tw with
        | ITy.mk bas w =>
          let basw ← whnf bas
          let condProp ← mkEq va vb
          let resZ ← mkAppM ``ite #[condProp, mkIntLit 1, mkIntLit 0]
          if basw.isConstOf ``Basic.s then
            let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``HSub.hSub #[← mkAppM ``Width.bits #[w], mkNatLit 1]]
            let haLt ← runSide! "setp.eq.s a < 2^(w-1)" (← mkAppM ``LT.lt #[va, lim]) (← `(tactic| recon_side_int))
            let hbLt ← runSide! "setp.eq.s b < 2^(w-1)" (← mkAppM ``LT.lt #[vb, lim]) (← `(tactic| recon_side_int))
            return .int resZ (← mkAppOptM ``rule_setp_eq_s_exact #[I, s, w, a, b, va, vb, ha, hb, haLt, hbLt])
          else
            let ht ← runSide! "setp.eq non-signed"
              (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[tw], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
            return .int resZ (← mkAppOptM ``rule_setp_eq_u_exact #[I, s, tw, a, b, va, vb, ht, ha, hb])
        | _ => throwError "reconstruct_denote: non-ITy setp {tw}"
      | _ => throwError "reconstruct_denote: unsupported setp cmp {cmpw}"
    | Fn2.cutValue site w =>
      let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
      let some (vc, hcut, heqA?, heqB?) ← findCutValueHyp I site w va vb
        | throwError "reconstruct_denote: no cutValue hyp for site {site} at ({va}, {vb})"
      let ha' ← match heqA? with
        | none => pure ha
        | some heq => mkAppM ``denote_int_cast #[ha, heq]
      let hb' ← match heqB? with
        | none => pure hb
        | some heq => mkAppM ``denote_int_cast #[hb, heq]
      return .int vc (← mkAppM ``denote_cutValue #[I, s, site, w, ha', hb', hcut])
    | Fn2.zbin op _ =>
      let opw ← whnf op
      let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
      match_expr opw with
      | ZBin.add => return .int (← mkAppM ``HAdd.hAdd #[va, vb]) (← mkAppM ``denote_zbin_add #[I, s, ha, hb])
      | ZBin.sub => return .int (← mkAppM ``HSub.hSub #[va, vb]) (← mkAppM ``denote_zbin_sub #[I, s, ha, hb])
      | ZBin.mul => return .int (← mkAppM ``HMul.hMul #[va, vb]) (← mkAppM ``denote_zbin_mul #[I, s, ha, hb])
      | ZBin.min => return .int (← mkAppM ``Min.min #[va, vb]) (← mkAppM ``denote_zbin_min #[I, s, ha, hb])
      | ZBin.max => return .int (← mkAppM ``Max.max #[va, vb]) (← mkAppM ``denote_zbin_max #[I, s, ha, hb])
      | ZBin.ediv => return .int (← mkAppM ``HDiv.hDiv #[va, vb]) (← mkAppM ``denote_zbin_ediv #[I, s, ha, hb])
      | ZBin.emod => return .int (← mkAppM ``HMod.hMod #[va, vb]) (← mkAppM ``denote_zbin_emod #[I, s, ha, hb])
      | _ => throwError "reconstruct_denote: unsupported ZBin {opw}"
    | Fn2.zcmp cmp =>
      let cmpw ← whnf cmp
      match_expr cmpw with
      | Cmp.lt =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let condProp ← mkAppM ``LT.lt #[va, vb]
        let resZ ← mkAppM ``ite #[condProp, mkIntLit 1, mkIntLit 0]
        return .int resZ (← mkAppM ``denote_zcmp_lt #[I, s, ha, hb])
      | Cmp.eq =>
        let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b
        let condProp ← mkEq va vb
        let resZ ← mkAppM ``ite #[condProp, mkIntLit 1, mkIntLit 0]
        return .int resZ (← mkAppM ``denote_zcmp_eq #[I, s, ha, hb])
      | _ => throwError "reconstruct_denote: unsupported zcmp {cmpw}"
    | Fn2.real op =>
      let opw ← whnf op
      match_expr opw with
      | RBin.add =>
        match ← synth s a, ← synth s b with
        | .real ra ha, .real rb hb =>
          return .real (← mkAppM ``HAdd.hAdd #[ra, rb]) (← mkAppM ``denote_real_add #[I, s, ha, hb])
        | .negInf ha, .negInf hb =>
          return .negInf (← mkAppM ``denote_real_add_bot_bot #[I, s, ha, hb])
        | _, _ => throwError "reconstruct_denote: unsupported RBin.add operands"
      | RBin.sub =>
        match ← synth s a, ← synth s b with
        | .real ra ha, .real rb hb =>
          return .real (← mkAppM ``HSub.hSub #[ra, rb]) (← mkAppM ``denote_real_sub #[I, s, ha, hb])
        | .negInf ha, .real _ hb =>
          return .negInf (← mkAppM ``denote_real_sub_negInf_ofReal #[I, s, ha, hb])
        | .extReal xa ha, .real rb hb =>
          let iteHit? : Option DenoteRes ← do
            match_expr xa with
            | ite _ prop decInst tB fB =>
              match_expr tB with
              | SymValue.ofReal ra =>
                let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
                if ← isDefEq fB botE then
                  let diffR ← mkAppM ``SymValue.ofReal #[← mkAppM ``HSub.hSub #[ra, rb]]
                  let resX ← mkAppOptM ``ite #[← mkAppM ``ExtReal #[mkConst ``Real], prop, decInst, diffR, botE]
                  let prf ← mkAppOptM ``denote_real_sub_ite_ofReal_bot #[I, s, a, b, prop, decInst, ra, rb, ha, hb]
                  pure (some (.extReal resX prf))
                else pure none
              | _ => pure none
            | _ => pure none
          if let some res := iteHit? then return res
          return .extReal (← mkAppM ``subExt #[xa, rb])
            (← mkAppM ``denote_real_sub_extReal_ofReal #[I, s, ha, hb])
        | _, _ => throwError "reconstruct_denote: unsupported RBin.sub operands"
      | RBin.mul =>
        let (ra, ha) ← synthReal s a; let (rb, hb) ← synthReal s b
        return .real (← mkAppM ``HMul.hMul #[ra, rb]) (← mkAppM ``denote_real_mul #[I, s, ha, hb])
      | RBin.div =>
        let (ra, ha) ← synthReal s a; let (rb, hb) ← synthReal s b
        return .real (← mkAppM ``HDiv.hDiv #[ra, rb]) (← mkAppM ``denote_real_div #[I, s, ha, hb])
      | RBin.max =>
        let (ra, ha) ← synthReal s a; let (rb, hb) ← synthReal s b
        return .real (← mkAppM ``Max.max #[ra, rb]) (← mkAppM ``denote_real_max #[I, s, ha, hb])
      | RBin.min =>
        let (ra, ha) ← synthReal s a; let (rb, hb) ← synthReal s b
        return .real (← mkAppM ``Min.min #[ra, rb]) (← mkAppM ``denote_real_min #[I, s, ha, hb])
      | _ => throwError "reconstruct_denote: unsupported RBin {opw}"
    | Fn2.realCmp cmp =>
      let cmpw ← whnf cmp
      match_expr cmpw with
      | Cmp.eq =>
        match ← synth s a, ← synth s b with
        | .real ra ha, .real rb hb =>
          let hne ← runSide! "realCmp.eq false" (← mkAppM ``Ne #[ra, rb]) (← `(tactic| recon_side_real_ne))
          return .int (mkIntLit 0) (← mkAppM ``denote_realCmp_eq_false #[I, s, ha, hb, hne])
        | .extReal xa ha, .negInf hb =>
          let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
          let condProp ← mkEq xa botE
          let resZ ← mkAppM ``ite #[condProp, mkIntLit 1, mkIntLit 0]
          return .int resZ (← mkAppM ``denote_realCmp_eq_extReal_bot #[I, s, ha, hb])
        | .negInf ha, .negInf hb =>
          let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
          let condProp ← mkEq botE botE
          let resZ ← mkAppM ``ite #[condProp, mkIntLit 1, mkIntLit 0]
          return .int resZ (← mkAppM ``denote_realCmp_eq_extReal_bot #[I, s, ha, hb])
        | .real ra ha, .negInf hb =>
          let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
          let ofRa ← mkAppM ``SymValue.ofReal #[ra]
          let condProp ← mkEq ofRa botE
          let resZ ← mkAppM ``ite #[condProp, mkIntLit 1, mkIntLit 0]
          return .int resZ (← mkAppM ``denote_realCmp_eq_extReal_bot #[I, s, ha, hb])
        | _, _ => throwError "reconstruct_denote: unsupported realCmp.eq operands"
      | Cmp.lt =>
        let (ra, ha) ← synthReal s a; let (rb, hb) ← synthReal s b
        let hlt ← runSide! "realCmp.lt true" (← mkAppM ``LT.lt #[ra, rb]) (← `(tactic| recon_side_real_pos))
        return .int (mkIntLit 1) (← mkAppM ``denote_realCmp_lt_true #[I, s, ha, hb, hlt])
      | _ => throwError "reconstruct_denote: unsupported realCmp {cmpw}"
    | Fn2.fbin op m t =>
      let some hExact := (← get).exactI?
        | throwError "reconstruct_denote: fbin requires ExactFloatInterp hypothesis"
      let hm ← runSide! "fbin sat = false" (← mkEq (← mkAppM ``FMods.sat #[m]) (mkConst ``Bool.false))
        (← `(tactic| first | rfl | decide | assumption))
      let ht ← runSide! "fbin packed = false" (← mkEq (← mkAppM ``FTy.packed #[t]) (mkConst ``Bool.false))
        (← `(tactic| first | rfl | decide | assumption))
      let fmt ← mkAppM ``FTy.fmt #[t]
      let (ra, ha, hdecA) ← synthDecodesAs s fmt a
      let (rb, hb, hdecB) ← synthDecodesAs s fmt b
      let opw ← whnf op
      let (resR, hres) ← match_expr opw with
        | FBin.mul => pure (← mkAppM ``HMul.hMul #[ra, rb], ← mkAppM ``fp_bin_mul_ofReal #[ra, rb])
        | FBin.add => pure (← mkAppM ``HAdd.hAdd #[ra, rb], ← mkAppM ``fp_bin_add_ofReal #[ra, rb])
        | FBin.sub => pure (← mkAppM ``HSub.hSub #[ra, rb], ← mkAppM ``fp_bin_sub_ofReal #[ra, rb])
        | FBin.div =>
          let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
          let hne ← runSide! "fbin.div nonzero" (← mkAppM ``Ne #[rb, zeroR]) (← `(tactic| recon_side_real_ne))
          pure (← mkAppM ``HDiv.hDiv #[ra, rb], ← mkAppM ``fp_bin_div_ofReal #[hne])
        | FBin.min => pure (← mkAppM ``Min.min #[ra, rb], ← mkAppM ``fp_bin_min_ofReal #[ra, rb])
        | FBin.max => pure (← mkAppM ``Max.max #[ra, rb], ← mkAppM ``fp_bin_max_ofReal #[ra, rb])
        | _ => throwError "reconstruct_denote: unsupported FBin {opw}"
      return .real resR (← mkAppM ``denote_fbin #[hExact, s, op, m, t, hm, ht, ha, hb, hdecA, hdecB, hres])
    | _ => throwError "reconstruct_denote: unsupported Fn2 {fw}"

  synthApp3 (s f a b c : Expr) : ReconM DenoteRes := do
    let I := (← get).I
    let fw ← whnf f
    match_expr fw with
    | Fn3.selp =>
      let (vc, hc) ← synthInt s a
      let liftSel (selEq : Expr) (res : DenoteRes) : ReconM DenoteRes := do
        match res with
        | .int z p => return .int z (← mkEqTrans selEq p)
        | .real r p => return .real r (← mkEqTrans selEq p)
        | .extReal x p => return .extReal x (← mkEqTrans selEq p)
        | .idx is p => return .idx is (← mkEqTrans selEq p)
        | .negInf p => return .negInf (← mkEqTrans selEq p)
      let vcLit? ← getIntLit? vc
      if vcLit? == some 1 then
        let res ← synth s b
        let selEq ← mkAppOptM ``denote_selp_true #[I, s, a, b, c, hc]
        liftSel selEq res
      else if let some k := vcLit? then
        if k != 1 then
          let hne ← runSide! "selp ≠ 1" (← mkAppM ``Ne #[vc, mkIntLit 1]) (← `(tactic| recon_side_cond))
          let res ← synth s c
          let selEq ← mkAppOptM ``denote_selp_false #[I, s, a, b, c, vc, hc, hne]
          liftSel selEq res
        else
          throwError "reconstruct_denote: unreachable selp"
      else
        if let some h1 ← runSide (← mkEq vc (mkIntLit 1)) (← `(tactic| recon_side_cond)) then
          let hc1 ← mkAppM ``denote_int_cast #[hc, h1]
          let res ← synth s b
          let selEq ← mkAppOptM ``denote_selp_true #[I, s, a, b, c, hc1]
          liftSel selEq res
        else if let some hne ← runSide (← mkAppM ``Ne #[vc, mkIntLit 1]) (← `(tactic| recon_side_cond)) then
          let res ← synth s c
          let selEq ← mkAppOptM ``denote_selp_false #[I, s, a, b, c, vc, hc, hne]
          liftSel selEq res
        else
          -- Residual undecided `selp`: lift both branches under branch-scoped guards (int, real, or ExtReal)
          let savedMemo := (← get).memo
          match_expr vc with
          | ite _ prop decInst tLitE fLitE =>
            if (← getIntLit? tLitE) == some 1 && (← getIntLit? fLitE) == some 0 then
              let notProp ← mkAppM ``Not #[prop]
              let (resB, hbLam) ← withLocalDeclD `hsel_t prop fun ht => do
                let r ← synth s b
                let prf := match r with
                  | .int _ p | .real _ p | .extReal _ p | .idx _ p | .negInf p => p
                let shared ← shareProofDag prf
                let lam ← mkLambdaFVars #[ht] shared
                modify fun st => { st with memo := savedMemo }
                pure (r, lam)
              let (resC, hcLam) ← withLocalDeclD `hsel_f notProp fun hf => do
                let r ← synth s c
                let prf := match r with
                  | .int _ p | .real _ p | .extReal _ p | .idx _ p | .negInf p => p
                let shared ← shareProofDag prf
                let lam ← mkLambdaFVars #[hf] shared
                modify fun st => { st with memo := savedMemo }
                pure (r, lam)
              match resB, resC with
              | .int vb _, .int vc' _ =>
                let iteZ ← mkAppOptM ``ite #[mkConst ``Int, prop, decInst, vb, vc']
                return .int iteZ (← mkAppOptM ``denote_selp_int_ite_prop
                  #[I, s, a, b, c, prop, decInst, vb, vc', hc, hbLam, hcLam])
              | .real rb _, .real rc _ =>
                let iteR ← mkAppOptM ``ite #[mkConst ``Real, prop, decInst, rb, rc]
                return .real iteR (← mkAppOptM ``denote_selp_real_ite_prop
                  #[I, s, a, b, c, prop, decInst, rb, rc, hc, hbLam, hcLam])
              | _, _ =>
                let extTy ← mkAppM ``ExtReal #[mkConst ``Real]
                let botE ← mkAppOptM ``Bot.bot #[extTy, none]
                let toExt : DenoteRes → MetaM (Option Expr)
                  | .real r _ => some <$> mkAppM ``SymValue.ofReal #[r]
                  | .extReal x _ => pure (some x)
                  | .negInf _ => pure (some botE)
                  | _ => pure none
                match ← toExt resB, ← toExt resC with
                | some xb, some xc =>
                  let iteX ← mkAppOptM ``ite #[extTy, prop, decInst, xb, xc]
                  return .extReal iteX (← mkAppOptM ``denote_selp_extReal_ite_prop
                    #[I, s, a, b, c, prop, decInst, xb, xc, hc, hbLam, hcLam])
                | _, _ =>
                  throwError "reconstruct_denote: incompatible selp branch sorts under {prop}"
            else
              let condEq1 ← mkEq vc (mkIntLit 1)
              let condNe1 ← mkAppM ``Ne #[vc, mkIntLit 1]
              let (vb, hbLam) ← withLocalDeclD `hsel_t condEq1 fun ht => do
                let (v, hv) ← synthInt s b
                let shared ← shareProofDag hv
                let lam ← mkLambdaFVars #[ht] shared
                modify fun st => { st with memo := savedMemo }
                pure (v, lam)
              let (vc', hcLam) ← withLocalDeclD `hsel_f condNe1 fun hf => do
                let (v, hv) ← synthInt s c
                let shared ← shareProofDag hv
                let lam ← mkLambdaFVars #[hf] shared
                modify fun st => { st with memo := savedMemo }
                pure (v, lam)
              let iteZ ← mkAppM ``ite #[condEq1, vb, vc']
              return .int iteZ (← mkAppOptM ``denote_selp_int_ite #[I, s, a, b, c, vc, vb, vc', hc, hbLam, hcLam])
          | _ =>
            let condEq1 ← mkEq vc (mkIntLit 1)
            let condNe1 ← mkAppM ``Ne #[vc, mkIntLit 1]
            let (vb, hbLam) ← withLocalDeclD `hsel_t condEq1 fun ht => do
              let (v, hv) ← synthInt s b
              let shared ← shareProofDag hv
              let lam ← mkLambdaFVars #[ht] shared
              modify fun st => { st with memo := savedMemo }
              pure (v, lam)
            let (vc', hcLam) ← withLocalDeclD `hsel_f condNe1 fun hf => do
              let (v, hv) ← synthInt s c
              let shared ← shareProofDag hv
              let lam ← mkLambdaFVars #[hf] shared
              modify fun st => { st with memo := savedMemo }
              pure (v, lam)
            let iteZ ← mkAppM ``ite #[condEq1, vb, vc']
            return .int iteZ (← mkAppOptM ``denote_selp_int_ite #[I, s, a, b, c, vc, vb, vc', hc, hbLam, hcLam])
    | Fn3.madWide t =>
      let (va, ha) ← synthInt s a; let (vb, hb) ← synthInt s b; let (vc, hc) ← synthInt s c
      let resZ ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[va, vb], vc]
      let ht ← runSide! "madWide non-signed"
        (← mkAppM ``Ne #[← mkAppM ``ITy.basic #[t], mkConst ``Basic.s]) (← `(tactic| recon_side_int))
      let hw ← runSide! "madWide ≠ w64"
        (← mkAppM ``Ne #[← mkAppM ``ITy.width #[t], mkConst ``Width.w64]) (← `(tactic| recon_side_int))
      let h0 ← runSide! "madWide ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, resZ]) (← `(tactic| recon_side_int))
      let lim ← mkAppM ``HPow.hPow #[mkIntLit 2, ← mkAppM ``Width.bits #[← mkAppM ``Width.dbl #[← mkAppM ``ITy.width #[t]]]]
      let hlt ← runSide! "madWide < 2^(2w)" (← mkAppM ``LT.lt #[resZ, lim]) (← `(tactic| recon_side_int))
      return .int resZ (← mkAppOptM ``rule_madWide_exact #[I, s, t, a, b, c, va, vb, vc, ht, hw, ha, hb, hc, h0, hlt])
    | Fn3.ffma m t =>
      let some hExact := (← get).exactI?
        | throwError "reconstruct_denote: ffma requires ExactFloatInterp hypothesis"
      let hm ← runSide! "ffma sat = false" (← mkEq (← mkAppM ``FMods.sat #[m]) (mkConst ``Bool.false))
        (← `(tactic| first | rfl | decide | assumption))
      let ht ← runSide! "ffma packed = false" (← mkEq (← mkAppM ``FTy.packed #[t]) (mkConst ``Bool.false))
        (← `(tactic| first | rfl | decide | assumption))
      let fmt ← mkAppM ``FTy.fmt #[t]
      let (ra, ha, hdecA) ← synthDecodesAs s fmt a
      let (rb, hb, hdecB) ← synthDecodesAs s fmt b
      let (rc, hc, hdecC) ← synthDecodesAs s fmt c
      let resR ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[ra, rb], rc]
      return .real resR (← mkAppM ``denote_ffma_gen #[hExact, s, m, t, hm, ht, ha, hb, hc, hdecA, hdecB, hdecC])
    | Fn3.reduce op k =>
      let opw ← whnf op
      let (l, hlo) ← synthInt s a
      let (h, hhi) ← synthInt s b
      let bodyW ← whnfSymTerm c
      match_expr opw with
      | RedOp.radd => synthReduceRadd s k l h hlo hhi bodyW
      | RedOp.rmax => synthReduceRmax s k l h hlo hhi bodyW
      | RedOp.or => synthReduceOr s k l h hlo hhi bodyW
      | _ => throwError "reconstruct_denote: unsupported reduce op {opw}"
    | _ => throwError "reconstruct_denote: unsupported Fn3 {fw}"

  /-- Introduce `j : ℤ` and `hj : j ∈ Finset.Ico l u`, exposing `l ≤ j` and `j < u` (and both
  components when `u = min u₁ u₂`) for `omega` and `nlinarith`. Also runs `shareProofDag` on the
  body proof before abstracting `j`, `hj`, and `let`-bound bounds so no free variables ever leak. -/
  withIcoBinder {α : Type} (l u : Expr) (k : Expr → (Expr → MetaM Expr) → ReconM α) : ReconM α := do
    let icoTy ← mkAppM ``Finset.Ico #[l, u]
    withLocalDeclD `j (mkConst ``Int) fun j => do
      let memTy ← mkAppM ``Membership.mem #[icoTy, j]
      withLocalDeclD `hj memTy fun hj => do
        let hLo ← mkAppM ``mem_Ico_lo #[hj]
        let hHi ← mkAppM ``mem_Ico_hi #[hj]
        let loTy ← mkAppM ``LE.le #[l, j]
        let hiTy ← mkAppM ``LT.lt #[j, u]
        withLetDecl `hj_lo loTy hLo fun hj_lo =>
          withLetDecl `hj_hi hiTy hHi fun hj_hi => do
            match_expr u with
            | Min.min _ _ u1 u2 =>
              let hHi1 ← mkAppM ``mem_Ico_hi_min_left #[hj]
              let hHi2 ← mkAppM ``mem_Ico_hi_min_right #[hj]
              let hi1Ty ← mkAppM ``LT.lt #[j, u1]
              let hi2Ty ← mkAppM ``LT.lt #[j, u2]
              withLetDecl `hj_hi1 hi1Ty hHi1 fun hj_hi1 =>
                withLetDecl `hj_hi2 hi2Ty hHi2 fun hj_hi2 =>
                  let mkPrf (body : Expr) : MetaM Expr := do
                    let shared ← shareProofDag body
                    mkLambdaFVars #[j, hj, hj_lo, hj_hi, hj_hi1, hj_hi2] shared
                  k j mkPrf
            | _ =>
              let mkPrf (body : Expr) : MetaM Expr := do
                let shared ← shareProofDag body
                mkLambdaFVars #[j, hj, hj_lo, hj_hi] shared
              k j mkPrf

  /-- Compositional `reduce .radd`: synthesizes the body once over `[l, h)`. Any masked-prefix
  body `if j < d then g j else 0` (whether from `selp (j < d) g 0`, `exp (selp (j < d) f (-∞) - m)`,
  or any other compositional expression) collapses uniformly to `∑ j ∈ Finset.Ico l (min h d), g j`. -/
  synthReduceRadd (s k l h hlo hhi bodyW : Expr) : ReconM DenoteRes := do
    let I := (← get).I
    let (masked?, fLam, hbodyPrf) ← withIcoBinder l h fun j mkPrf => do
      let s' := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Int) j s
      let (fj, hfj) ← synthReal s' bodyW
      let fLam ← mkLambdaFVars #[j] fj
      let prf ← mkPrf hfj
      let masked? : Option (Expr × Expr) ← do
        match_expr fj with
        | ite _ cond _ gVal zeroVal =>
          match_expr cond with
          | LT.lt _ _ a d =>
            let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
            if (← isDefEq a j) && !d.containsFVar j.fvarId! && (← isDefEq zeroVal zeroR) then
              pure (some (d, ← mkLambdaFVars #[j] gVal))
            else pure none
          | _ => pure none
        | _ => pure none
      pure (masked?, fLam, prf)
    if let some (dExpr, gLam) := masked? then
      let upper ← mkAppM ``Min.min #[h, dExpr]
      let icoMin ← mkAppM ``Finset.Ico #[l, upper]
      let sumExpr ← mkAppM ``Finset.sum #[icoMin, gLam]
      let prf ← mkAppM ``denote_reduce_radd_ite_lt #[I, s, k, gLam, hlo, hhi, hbodyPrf]
      return .real sumExpr prf
    let ico ← mkAppM ``Finset.Ico #[l, h]
    let sumExpr ← mkAppM ``Finset.sum #[ico, fLam]
    let prf ← mkAppM ``denote_reduce_radd_ofReal #[I, s, k, fLam, hlo, hhi, hbodyPrf]
    return .real sumExpr prf

  /-- Compositional `reduce .rmax`: synthesizes the body once over `[l, h)`. A masked-prefix body
  `if j < d then ofReal (g j) else ⊥` with provably nonempty `[l, min h d)` collapses to finite
  `Finset.sup'`, while general extended-real bodies produce `Finset.sup` refined via `refineExtReal`. -/
  synthReduceRmax (s k l h hlo hhi bodyW : Expr) : ReconM DenoteRes := do
    let I := (← get).I
    let (isExt, masked?, fLam, hbodyPrf) ← withIcoBinder l h fun j mkPrf => do
      let s' := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Int) j s
      match ← synth s' bodyW with
      | .extReal xj hxj =>
        let fLam ← mkLambdaFVars #[j] xj
        let prf ← mkPrf hxj
        let masked? : Option (Expr × Expr) ← do
          match_expr xj with
          | ite _ cond _ tVal botVal =>
            match_expr cond with
            | LT.lt _ _ a d =>
              match_expr tVal with
              | SymValue.ofReal gVal =>
                let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
                if (← isDefEq a j) && !d.containsFVar j.fvarId! && (← isDefEq botVal botE) then
                  pure (some (d, ← mkLambdaFVars #[j] gVal))
                else pure none
              | _ => pure none
            | _ => pure none
          | _ => pure none
        pure (true, masked?, fLam, prf)
      | .negInf hbot =>
        let botE ← mkAppOptM ``Bot.bot #[← mkAppM ``ExtReal #[mkConst ``Real], none]
        let fLam ← mkLambdaFVars #[j] botE
        let prf ← mkPrf hbot
        pure (true, none, fLam, prf)
      | .real rj hrj =>
        let fLam ← mkLambdaFVars #[j] rj
        let prf ← mkPrf hrj
        pure (false, none, fLam, prf)
      | _ => throwError "reconstruct_denote: rmax body is not real/extReal"
    if let some (dExpr, gLam) := masked? then
      let upper ← mkAppM ``Min.min #[h, dExpr]
      if let some hlh ← runSide (← mkAppM ``LT.lt #[l, upper]) (← `(tactic| recon_side_int)) then
        let icoMin ← mkAppM ``Finset.Ico #[l, upper]
        let hne ← mkAppM ``nonempty_Ico_of_lt #[hlh]
        let supExpr ← mkAppM ``Finset.sup' #[icoMin, hne, gLam]
        let prf ← mkAppM ``denote_reduce_rmax_ite_lt #[I, s, k, gLam, hlh, hlo, hhi, hbodyPrf]
        return .real supExpr prf
    let ico ← mkAppM ``Finset.Ico #[l, h]
    if isExt then
      let supExpr ← mkAppM ``Finset.sup #[ico, fLam]
      let prf ← mkAppM ``denote_reduce_rmax_extReal #[I, s, k, fLam, hlo, hhi, hbodyPrf]
      return ← refineExtReal supExpr prf
    else
      let hlh ← runSide! "rmax nonempty" (← mkAppM ``LT.lt #[l, h]) (← `(tactic| recon_side_int))
      let hne ← mkAppM ``nonempty_Ico_of_lt #[hlh]
      let supExpr ← mkAppM ``Finset.sup' #[ico, hne, fLam]
      let prf ← mkAppM ``denote_reduce_rmax_ofReal #[I, s, k, fLam, hlh, hlo, hhi, hbodyPrf]
      return .real supExpr prf

  synthReduceOr (s k l h hlo hhi bodyW : Expr) : ReconM DenoteRes := do
    let I := (← get).I
    let (pLam, hbodyPrf) ← withIcoBinder l h fun j mkPrf => do
      let s' := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Int) j s
      let (pj, hpj) ← synthInt s' bodyW
      let pLam ← mkLambdaFVars #[j] pj
      let prf ← mkPrf hpj
      pure (pLam, prf)
    let ico ← mkAppM ``Finset.Ico #[l, h]
    let exProp ← withLocalDeclD `j (mkConst ``Int) fun j => do
      let memTy ← mkAppM ``Membership.mem #[ico, j]
      let eq1 ← mkEq (mkApp pLam j |>.headBeta) (mkIntLit 1)
      let body ← mkAppM ``And #[memTy, eq1]
      mkAppM ``Exists #[← mkLambdaFVars #[j] body]
    let resZ ← mkAppM ``ite #[exProp, mkIntLit 1, mkIntLit 0]
    let prf ← mkAppM ``denote_reduce_or #[I, s, k, pLam, hlo, hhi, hbodyPrf]
    return .int resZ prf

/-! ## 3. Top-level `selp` case elimination/splitting and user-facing tactics -/

private theorem of_ite_eq_one {P : Prop} [Decidable P] (h : (if P then (1 : ℤ) else 0) = 1) : P :=
  ite_one_zero_eq_one_iff.mp h

private theorem of_ite_ne_one {P : Prop} [Decidable P] (h : (if P then (1 : ℤ) else 0) ≠ 1) : ¬ P :=
  ite_one_zero_ne_one_iff.mp h

private theorem of_sup_eq_bot {S : Finset ℤ} {f : ℤ → ExtReal ℝ} (h : S.sup f = ⊥) :
    ∀ j ∈ S, f j = ⊥ :=
  fun _ hj => le_bot_iff.mp (h ▸ Finset.le_sup hj)

private theorem of_sup_ne_bot {S : Finset ℤ} {f : ℤ → ExtReal ℝ} (h : S.sup f ≠ ⊥) :
    ∃ j ∈ S, f j ≠ ⊥ :=
  finset_sup_ne_bot_iff_exists.mp h

/-- Unpack a `vc = 1` or `vc ≠ 1` branch hypothesis from `denote_selp_cases(_right)`, exposing
the underlying Prop `P` / `¬P`, `Finset.sup = ⊥` → `∀ j ∈ S, f j = ⊥`, `Finset.sup ≠ ⊥` →
`∃ j ∈ S, f j ≠ ⊥` + finite witness `m_sup : ℝ`, and `∃ j ∈ S, 1 - (if f j = ⊥ then 1 else 0) = 1`. -/
private def unpackSelpBranch (g : MVarId) (isTrue : Bool) (vc : Expr) : TermElabM MVarId := do
  let (hCaseFVar, g) ← g.intro (if isTrue then `hsel_t else `hsel_f)
  g.withContext do
    let hCase := mkFVar hCaseFVar
    match_expr vc with
    | ite _ prop _ _ _ =>
      if isTrue then
        let hCondPrf ← mkAppM ``of_ite_eq_one #[hCase]
        let (hCondFVar, g) ← g.note `hcond_t hCondPrf
        g.withContext do
          let hCond := mkFVar hCondFVar
          -- `S.sup f = ⊥ ⟹ ∀ j ∈ S, f j = ⊥`
          if let some hAll ← (try some <$> mkAppM ``of_sup_eq_bot #[hCond] catch _ => pure none) then
            let (_, g) ← g.note `hsup_all_bot hAll
            return g
          -- `∃ j ∈ S, 1 - (if f j = ⊥ then 1 else 0) = 1 ⟹ ∃ j ∈ S, f j ≠ ⊥`
          if let some hEx ← (try some <$> mkAppM ``exists_not_bot_of_exists_one_sub_ite #[hCond] catch _ => pure none) then
            let (_, g) ← g.note `hex_ne_bot hEx
            return g
          return g
      else
        let hCondPrf ← mkAppM ``of_ite_ne_one #[hCase]
        let (hCondFVar, g) ← g.note `hcond_f hCondPrf
        g.withContext do
          let hCond := mkFVar hCondFVar
          -- `S.sup f ≠ ⊥ ⟹ (∃ j ∈ S, f j ≠ ⊥) ∧ (∃ m, S.sup f = ofReal m)`
          if let some hEx ← (try some <$> mkAppM ``of_sup_ne_bot #[hCond] catch _ => pure none) then
            let (_, g) ← g.note `hex_ne_bot hEx
            let mut gCur := g
            let hCondTy ← gCur.withContext (inferType hCond)
            match_expr hCondTy with
            | Not eqProp =>
              match_expr eqProp with
              | Eq _ supE _ =>
                match_expr supE with
                | Finset.sup _ _ _ _ domS fnF =>
                  let hfin? ← gCur.withContext do
                    let hfinTy ← withLocalDeclD `j (mkConst ``Int) fun j => do
                      let memTy ← mkAppM ``Membership.mem #[domS, j]
                      withLocalDeclD `hj memTy fun hj => do
                        let topE ← mkAppOptM ``Top.top #[← mkAppM ``ExtReal #[mkConst ``Real], none]
                        let fj := (mkApp fnF j).headBeta
                        mkForallFVars #[j, hj] (← mkAppM ``Ne #[fj, topE])
                    runSide hfinTy (← `(tactic| (intro _ _; recon_side_extreal_ne_top)))
                  if let some hfin := hfin? then
                    if let some hExFin ← gCur.withContext (try some <$> mkAppM ``finset_sup_eq_ofReal_of_ne_bot #[hfin, hCond] catch _ => pure none) then
                      let (hExFVar, gNext) ← gCur.note `hsup_ex_fin hExFin
                      let subgoals ← gNext.cases hExFVar #[{ varNames := [`m_sup, `hM_sup] }]
                      if hsz : subgoals.size = 1 then
                        gCur := subgoals[0].mvarId
                | _ => pure ()
              | _ => pure ()
            | _ => pure ()
            return gCur
          -- `¬ ∃ j ∈ S, 1 - (if f j = ⊥ then 1 else 0) = 1 ⟹ ∀ j ∈ S, f j = ⊥`
          if let some hAll ← (try some <$> mkAppM ``forall_bot_of_not_exists_one_sub_ite #[hCond] catch _ => pure none) then
            let (_, g) ← g.note `hall_bot hAll
            return g
          return g
    | _ => return g

/-- Recursively eliminate or case-split top-level `selp` nodes on LHS/RHS of a
`lhs.denote I s = rhs.denote I s` goal. Decidable conditions are eliminated without branching;
undecided conditions split via `denote_selp_cases` / `denote_selp_cases_right` and unpack branch facts. -/
private partial def splitTopSelps (fuel : Nat) (g : MVarId) : TermElabM (List MVarId) := do
  if fuel == 0 then return [g]
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := ty.eq? | return [g]
    match_expr lhs with
    | SymTerm.denote I s tL =>
      match_expr rhs with
      | SymTerm.denote I' s' tR =>
        if !(← isDefEq I I') || !(← isDefEq s s') then return [g]
        let tLw ← whnfSymTerm tL
        let tRw ← whnfSymTerm tR
        let matchSelp (t : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
          match_expr t with
          | SymTerm.app3 fn c a b =>
            if (← whnf fn).isConstOf ``Fn3.selp then return some (c, a, b)
            else return none
          | _ => return none
        let target? ← do
          if let some (c, a, b) ← matchSelp tLw then pure (some (true, c, a, b))
          else if let some (c, a, b) ← matchSelp tRw then pure (some (false, c, a, b))
          else pure none
        let some (onLeft, c, a, b) := target? | return [g]
        let exactI? ← findExactFloatInterp I
        let (viewHints, allSpecElems) ← collectViewHints tL tR
        let (resC, _) ← (synth s c).run { I, exactI?, viewHints, allSpecElems }
        let DenoteRes.int vc hc := resC
          | throwError "reconstruct_cases: selp condition did not denote an integer"
        let hc' ← shareProofDag hc
        let mkDenote (t : Expr) : MetaM Expr := mkAppM ``SymTerm.denote #[I, s, t]
        -- Fast path 1: condition provably true (`vc = 1`) — eliminate without splitting
        if let some h1 ← runSide (← mkEq vc (mkIntLit 1)) (← `(tactic| recon_side_cond)) then
          let hc1 ← mkAppM ``denote_int_cast #[hc', h1]
          let selEq ← mkAppOptM ``denote_selp_true #[I, s, c, a, b, hc1]
          if onLeft then
            let subTy ← mkEq (← mkDenote a) rhs
            let subMVar ← mkFreshExprMVar subTy
            g.assign (← mkEqTrans selEq subMVar)
            return ← splitTopSelps (fuel - 1) subMVar.mvarId!
          else
            let subTy ← mkEq lhs (← mkDenote a)
            let subMVar ← mkFreshExprMVar subTy
            g.assign (← mkEqTrans subMVar (← mkEqSymm selEq))
            return ← splitTopSelps (fuel - 1) subMVar.mvarId!
        -- Fast path 2: condition provably false (`vc ≠ 1`) — eliminate without splitting
        if let some h0 ← runSide (← mkAppM ``Ne #[vc, mkIntLit 1]) (← `(tactic| recon_side_cond)) then
          let selEq ← mkAppOptM ``denote_selp_false #[I, s, c, a, b, vc, hc', h0]
          if onLeft then
            let subTy ← mkEq (← mkDenote b) rhs
            let subMVar ← mkFreshExprMVar subTy
            g.assign (← mkEqTrans selEq subMVar)
            return ← splitTopSelps (fuel - 1) subMVar.mvarId!
          else
            let subTy ← mkEq lhs (← mkDenote b)
            let subMVar ← mkFreshExprMVar subTy
            g.assign (← mkEqTrans subMVar (← mkEqSymm selEq))
            return ← splitTopSelps (fuel - 1) subMVar.mvarId!
        -- Undecided condition: split cleanly into 2 branches and unpack branch facts
        let eq1Ty ← mkEq vc (mkIntLit 1)
        let ne1Ty ← mkAppM ``Ne #[vc, mkIntLit 1]
        let (m1Ty, m0Ty) ←
          if onLeft then
            pure (← mkArrow eq1Ty (← mkEq (← mkDenote a) rhs),
                  ← mkArrow ne1Ty (← mkEq (← mkDenote b) rhs))
          else
            pure (← mkArrow eq1Ty (← mkEq lhs (← mkDenote a)),
                  ← mkArrow ne1Ty (← mkEq lhs (← mkDenote b)))
        let m1 ← mkFreshExprMVar m1Ty
        let m0 ← mkFreshExprMVar m0Ty
        let prf ←
          if onLeft then
            mkAppOptM ``denote_selp_cases #[I, s, c, a, b, tR, vc, hc', m1, m0]
          else
            mkAppOptM ``denote_selp_cases_right #[I, s, tL, c, a, b, vc, hc', m1, m0]
        g.assign prf
        let g1 ← unpackSelpBranch m1.mvarId! true vc
        let g0 ← unpackSelpBranch m0.mvarId! false vc
        let gs1 ← splitTopSelps (fuel - 1) g1
        let gs0 ← splitTopSelps (fuel - 1) g0
        return gs1 ++ gs0
      | _ => return [g]
    | _ => return [g]

/-- Eliminate or split top-level `selp` conditions on LHS/RHS of a `SymTerm.denote` equality. -/
elab "reconstruct_cases" : tactic => withMainContext do
  let g ← getMainGoal
  let gs ← splitTopSelps 8 g
  replaceMainGoal gs

/-- Lift a `lhs.denote I s = rhs.denote I s` goal into a pure `ℝ`, `ExtReal ℝ`, or `ℤ` equality
(or close directly if both sides denote `-∞`) by automatically reconstructing both sides' certified
denotation proofs with DAG memoization, lockstep memory-view witness extraction, and O(|DAG|) `let`-sharing. -/
elab "reconstruct_lift" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := ty.eq?
    | throwError "reconstruct_lift: expected an equality `lhs.denote I s = rhs.denote I s`"
  match_expr lhs with
  | SymTerm.denote I s tL =>
    match_expr rhs with
    | SymTerm.denote I' s' tR =>
      if !(← isDefEq I I') || !(← isDefEq s s') then
        throwError "reconstruct_lift: interpretation or bound stack mismatch"
      let exactI? ← findExactFloatInterp I
      let (viewHints, allSpecElems) ← collectViewHints tL tR
      let ((resL, resR), _) ← (do
        let rL ← synth s tL
        let rR ← synth s tR
        return (rL, rR)).run { I, exactI?, viewHints, allSpecElems }
      match resL, resR with
      | .real rL pL, .real rR pR =>
        let pL' ← shareProofDag pL
        let pR' ← shareProofDag pR
        let subTy ← mkEq rL rR
        let subMVar ← mkFreshExprMVar subTy
        let prf ← mkAppM ``denote_ofReal_eq #[pL', pR', subMVar]
        goal.assign prf
        replaceMainGoal [subMVar.mvarId!]
      | .int zL pL, .int zR pR =>
        let pL' ← shareProofDag pL
        let pR' ← shareProofDag pR
        let subTy ← mkEq zL zR
        let subMVar ← mkFreshExprMVar subTy
        let prf ← mkAppM ``denote_int_eq #[pL', pR', subMVar]
        goal.assign prf
        replaceMainGoal [subMVar.mvarId!]
      | .negInf pL, .negInf pR =>
        let pL' ← shareProofDag pL
        let pR' ← shareProofDag pR
        goal.assign (← mkEqTrans pL' (← mkEqSymm pR'))
        replaceMainGoal []
      | .extReal xL pL, .extReal xR pR =>
        let pL' ← shareProofDag pL
        let pR' ← shareProofDag pR
        let subTy ← mkEq xL xR
        let subMVar ← mkFreshExprMVar subTy
        let prf ← mkAppM ``denote_extReal_eq #[pL', pR', subMVar]
        goal.assign prf
        replaceMainGoal [subMVar.mvarId!]
      | _, _ =>
        throwError "reconstruct_lift: mismatched denotation sorts between LHS and RHS"
    | _ => throwError "reconstruct_lift: RHS is not `SymTerm.denote`"
  | _ => throwError "reconstruct_lift: LHS is not `SymTerm.denote`"

/-- Bridge between shifted safe-softmax (`exp(x - m₁) / ∑ exp(f_j - m₁)`) and the backend's
normalized `exp(m₂)`-scaled form (`(exp m₂ * exp x) / (exp m₂ * ∑ exp f_j)`), for any shifts `m₁, m₂`. -/
theorem softmax_shift_eq_scaled (S : Finset ℤ) (x m₁ m₂ : ℝ) (f : ℤ → ℝ) :
    Real.exp (x - m₁) / (∑ j ∈ S, Real.exp (f j - m₁)) =
      (Real.exp m₂ * Real.exp x) / (Real.exp m₂ * ∑ j ∈ S, Real.exp (f j)) := by
  rw [mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos m₂))]
  exact softmax_shift_cancel S x m₁ f

/-- Core algebraic & transcendental closer on `ℝ`: exact shift cancellations (`exp`/`log`),
polynomial/field normalization (`ring1`, `field_simp; ring1`, subterm `ring_nf`), and `grind`. -/
macro "recon_close_real_core" : tactic =>
  `(tactic| (
    first
      | rfl
      | ring1
      | exact softmax_shift_eq_scaled _ _ _ _ _
      | exact softmax_shift_cancel _ _ _ _
      | exact lse_shift_cancel (by recon_side_real_pos)
      | exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))
      | (rw [mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]; all_goals first | rfl | ring1 | grind)
      | (rw [softmax_shift_cancel]; (try rw [mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]); all_goals first | rfl | ring1 | grind)
      | (simp only [neg_mul, Real.exp_neg, Real.exp_sub, one_div]; all_goals first | rfl | ring1 | (field_simp; ring1) | grind)
      | (simp only [div_eq_mul_inv, mul_inv]; all_goals first | rfl | ring1)
      | (field_simp; ring1)
      | (ring_nf; all_goals first | rfl | ring1 | (field_simp; ring1))
      | grind))

/-- Close a pure `ℝ` algebraic / transcendental equality after `reconstruct_lift`. -/
macro "recon_close_real" : tactic =>
  `(tactic| (
    first
      | recon_close_real_core
      | (try recon_norm_min
         try recon_norm_idx
         try recon_norm_sums
         try simp only [zero_div]
         all_goals recon_close_real_core)))

/-- Full automated proof reconstruction tactic for `lhs.denote I s = rhs.denote I s`:
eliminates/splits top-level `selp` guards, lifts both `SymTerm`s via certified `SymTerm.denote` rules
with DAG memoization and `let`-sharing, then discharges the resulting pure `ℝ`, `ExtReal ℝ`, or `ℤ` goals. -/
macro "reconstruct_eq" : tactic =>
  `(tactic| (
    try reconstruct_cases
    all_goals (
      reconstruct_lift
      try (first
        | (guard_target = (_ : ℤ) = _; omega)
        | recon_close_real))))

end PtxSem.Symbolic.Reconstruct
