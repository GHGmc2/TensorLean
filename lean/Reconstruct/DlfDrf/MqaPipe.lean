import Reconstruct.DlfDrf.ProofTrack

/-!
# Release-Clean `RunVal` & Multi-Ring MQA Pipeline DLF/DRF Replay Core (`Reconstruct.DlfDrf.MqaPipe`)

Pure `ProofCore`-only (zero `Check`, zero `HB`, zero `DRF`, zero `Smt`/`Cvc5`, zero `sorryAx`,
zero `native_decide`) replay infrastructure for warp-specialized multi-ring MQA pipelines with
runtime-scheduled (`Var.ctaTrips`) loops and warp-wide collectives (`shfl.sync` / `elect.sync` /
`bar.warp.sync`):

1. **Faithful `RunVal`-parameterized `SyncModel` / `SyncPlan` / `TrackedDRF` (`*RV`)**:
   - Evaluates `SymTerm`s under `rvThreadEnv rv L cid t := withRunVal rv (cutThreadEnv rv.cuts L cid t)`,
     so `Var.ctaTrips s` evaluates genuinely to `rv.ctaTrips s cid.x` (never collapsing to `0`).
   - Faithfully models full-warp (`mask = 0xffffffff`, `kind < 11`) warp collectives (`shfl.sync`,
     `elect.sync`, `bar.warp.sync`, etc., per PTX ISA §9.7.13.5 & `PtxSem.Semantics.WarpStep`) as
     per-warp 32-lane symmetric barriers `warpObjId (tid / 32) 0`, ensuring `NoLapping` holds
     genuinely for TMA follower lanes as well as warp leaders.
   - Instantiates `SyncModel.DeadlockFree`, `SyncModel.Terminates`, `SyncBridge → SCTADeadlockFree`,
     `TrackedSharedDRFRV`, `GlobalOneWriterUnderRV`, and `PTXGraph.spokernel_ptx_drf_sc_end_to_end`.
2. **General Multi-Ring MQA Pipeline DLF Theorem (`MqaPipeModel`)**:
   - Parametric over arbitrary CTA task count `T : Nat` and arbitrary Q-transition indicator
     `qCh : Nat → Bool` (`0 < T → qCh 0 = true`), proving all six `SyncModel` conditions
     (`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`, `WellNumbered`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend Relation
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert

/-! ## 1. Faithful `RunVal` Environments & Synchronization Evaluation -/

section RunValDlfDrf
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Thread environment extended with `RunVal` (`Var.ctaTrips`, `Var.carriedAt`, `Var.cutAt`, etc.). -/
def rvThreadEnv (rv : RunVal 𝕜) (L : Launch 𝕜) (cid : Dim3) (t : Nat) : Var → Option (Val 𝕜) :=
  withRunVal rv (cutThreadEnv rv.cuts L cid t)

/-- Value-level environment for thread `t`, access part `p`, and loop iterations `iters` under `rv`. -/
def rvAccessValEnv (rv : RunVal 𝕜) (L : Launch 𝕜) (cid : Dim3) (t p : Nat)
    (iters : List (Nat × Nat)) : Var → Option (Val 𝕜) :=
  fun v =>
    match v with
    | .accessPart => some (.int (p : ℤ))
    | .iter d => (iters.lookup d).map fun k => .int (k : ℤ)
    | _ => rvThreadEnv rv L cid t v

/-- Whether a `.warpCollective kind mask` is a full-warp 32-lane synchronizing collective
(`shfl.sync`, `vote.sync`, `ballot.sync`, `redux.sync`, `elect.sync`, `bar.warp.sync` with
`membermask = 0xffffffff`; excludes `kind = 11` warpgroup `wgmma.sync`). -/
@[inline] def isFullWarpBarrier (kind mask : Nat) : Bool :=
  kind < 11 && mask == 4294967295

/-- Extended synchronization evaluator under `RunVal` with faithful 32-lane warp barriers. -/
def evalItemsExtRV (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) :
    List (Nat × Nat) → List SyncItemSummary → List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))
  | _, [] => ([], [])
  | iters, item :: rest =>
    let ev := DlfSummary.evalIntExt folds hasRed
    let (curActs, curCopies) :=
      match item with
      | .op site _ guard op numTerm =>
        let envI := iterListEnv env iters
        if ev envI M₀ guard != some 1 then
          ([], [])
        else
          let nVal := (ev envI M₀ numTerm).getD 0
          match op with
          | .barSync id _ =>
            ([(.contrib (barObjId id) 1, 0, true)], [])
          | .barArrive id _ =>
            ([(.contrib (barObjId id) 1, nVal, false)], [])
          | .mbarArrive b c _ _ =>
            let amt := ((ev envI M₀ c).getD 1).toNat
            ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
          | .mbarExpectTx _ _ =>
            ([], [])
          | .mbarWaitParity b par =>
            let p := (((ev envI M₀ par).getD 0) % 2).toNat
            ([(.waitParity (mbarObjId b) p, nVal, false)], [])
          | .tmaLoad b bytesTerm =>
            let cidObj := copyObjId site
            let bytes := max 1 ((ev envI M₀ bytesTerm).getD 1).toNat
            ([(.contrib cidObj 1, 0, false)],
             [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
          | .wgIssue w =>
            ([(.contrib (wgObjId w nVal.toNat) 1, 0, false)], [])
          | .wgCommit _ =>
            ([], [])
          | .wgWait w _ =>
            ([(.waitParity (wgObjId w nVal.toNat) 0, 0, false)], [])
          | .warpCollective kind mask =>
            if isFullWarpBarrier kind mask then
              ([(.contrib (warpObjId (tid / 32) 0) 1, 0, true)], [])
            else
              ([], [])
          | .barSyncAt id _ =>
            ([(.contrib (barObjId id) 1, nVal, false), (.waitRound (barObjId id), nVal, false)], [])
          | .cpIssue slotTerm grpTerm =>
            let sl := ((ev envI M₀ slotTerm).getD 0).toNat
            let gr := ((ev envI M₀ grpTerm).getD 0).toNat
            let issueObj := copyObjId (2 * sl)
            let grpObj := copyObjId (2 * gr + 1)
            ([(.contrib issueObj 1, 0, false)],
             [[(.waitParity issueObj 0, 0), (.contrib grpObj 1, 0)]])
          | .cpWait grpTerm =>
            let gr := ((ev envI M₀ grpTerm).getD 0).toNat
            ([(.waitParity (copyObjId (2 * gr + 1)) 0, 0, false)], [])
          | .tmaLoadAt b slotTerm bytesTerm =>
            let sl := ((ev envI M₀ slotTerm).getD 0).toNat
            let cidObj := copyObjId (2 * sl)
            let bytes := max 1 ((ev envI M₀ bytesTerm).getD 1).toNat
            ([(.contrib cidObj 1, 0, false)],
             [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
          | .mbarArriveDyn mTerm c _ _ =>
            let b := ((ev envI M₀ mTerm).getD 0).toNat
            let amt := ((ev envI M₀ c).getD 1).toNat
            ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
          | .mbarWaitParityDyn mTerm par =>
            let b := ((ev envI M₀ mTerm).getD 0).toNat
            let p := (((ev envI M₀ par).getD 0) % 2).toNat
            ([(.waitParity (mbarObjId b) p, nVal, false)], [])
          | .tmaLoadDyn mTerm slotTerm bytesTerm =>
            let b := ((ev envI M₀ mTerm).getD 0).toNat
            let sl := ((ev envI M₀ slotTerm).getD 0).toNat
            let cidObj := copyObjId (2 * sl)
            let bytes := max 1 ((ev envI M₀ bytesTerm).getD 1).toNat
            ([(.contrib cidObj 1, 0, false)],
             [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
          | .barSyncNum id _ =>
            ([(.contrib (barObjId id) 1, nVal, false), (.waitRound (barObjId id), nVal, false)], [])
          | .warpSyncNum _ _ =>
            ([(.contrib (warpObjId (tid / 32) 0) 1, 0, true)], [])
      | .loop depth _ _ guard trips _ body =>
        let envI := iterListEnv env iters
        if ev envI M₀ guard != some 1 then
          ([], [])
        else
          let nTrips := ((ev envI M₀ trips).getD 0).toNat
          (List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
            let (bA, bC) := evalItemsExtRV folds hasRed tid env M₀ ((depth, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)
    let (restActs, restCopies) := evalItemsExtRV folds hasRed tid env M₀ iters rest
    (curActs ++ restActs, curCopies ++ restCopies)

/-- Tagged counterpart of `evalItemsExtRV`, preserving each event's exact `SyncActTag`. -/
def evalItemsTaggedExtRV (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) :
    List (Nat × Nat) → List SyncItemSummary →
    List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))
  | _, [] => ([], [])
  | iters, item :: rest =>
    let ev := DlfSummary.evalIntExt folds hasRed
    let (curActs, curCopies) :=
      match item with
      | .op site place guard op numTerm =>
        let envI := iterListEnv env iters
        if ev envI M₀ guard != some 1 then
          ([], [])
        else
          let nVal := (ev envI M₀ numTerm).getD 0
          let tagCta : SyncActTag :=
            { issuerTid := tid, path := pathPfx ++ [place], iters, isCopy := false, releasing := op.ctaReleasing }
          let tagCopy : SyncActTag :=
            { issuerTid := tid, path := pathPfx ++ [place], iters, isCopy := true, releasing := true }
          match op with
          | .barSync id _ =>
            ([(tagCta, .contrib (barObjId id) 1, 0, true)], [])
          | .barArrive id _ =>
            ([(tagCta, .contrib (barObjId id) 1, nVal, false)], [])
          | .mbarArrive b c _ _ =>
            let amt := ((ev envI M₀ c).getD 1).toNat
            ([(tagCta, .contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
          | .mbarExpectTx _ _ =>
            ([], [])
          | .mbarWaitParity b par =>
            let p := (((ev envI M₀ par).getD 0) % 2).toNat
            ([(tagCta, .waitParity (mbarObjId b) p, nVal, false)], [])
          | .tmaLoad b bytesTerm =>
            let cidObj := copyObjId site
            let bytes := max 1 ((ev envI M₀ bytesTerm).getD 1).toNat
            ([(tagCta, .contrib cidObj 1, 0, false)],
             [[(tagCopy, .waitParity cidObj 0, 0), (tagCopy, .contrib (mbarObjId b) bytes, nVal)]])
          | .wgIssue w =>
            ([(tagCta, .contrib (wgObjId w nVal.toNat) 1, 0, false)], [])
          | .wgCommit _ =>
            ([], [])
          | .wgWait w _ =>
            ([(tagCta, .waitParity (wgObjId w nVal.toNat) 0, 0, false)], [])
          | .warpCollective kind mask =>
            if isFullWarpBarrier kind mask then
              ([(tagCta, .contrib (warpObjId (tid / 32) 0) 1, 0, true)], [])
            else
              ([], [])
          | .barSyncAt id _ =>
            ([(tagCta, .contrib (barObjId id) 1, nVal, false),
              (tagCta, .waitRound (barObjId id), nVal, false)], [])
          | .cpIssue slotTerm grpTerm =>
            let sl := ((ev envI M₀ slotTerm).getD 0).toNat
            let gr := ((ev envI M₀ grpTerm).getD 0).toNat
            let issueObj := copyObjId (2 * sl)
            let grpObj := copyObjId (2 * gr + 1)
            ([(tagCta, .contrib issueObj 1, 0, false)],
             [[(tagCopy, .waitParity issueObj 0, 0), (tagCopy, .contrib grpObj 1, 0)]])
          | .cpWait grpTerm =>
            let gr := ((ev envI M₀ grpTerm).getD 0).toNat
            ([(tagCta, .waitParity (copyObjId (2 * gr + 1)) 0, 0, false)], [])
          | .tmaLoadAt b slotTerm bytesTerm =>
            let sl := ((ev envI M₀ slotTerm).getD 0).toNat
            let cidObj := copyObjId (2 * sl)
            let bytes := max 1 ((ev envI M₀ bytesTerm).getD 1).toNat
            ([(tagCta, .contrib cidObj 1, 0, false)],
             [[(tagCopy, .waitParity cidObj 0, 0), (tagCopy, .contrib (mbarObjId b) bytes, nVal)]])
          | .mbarArriveDyn mTerm c _ _ =>
            let b := ((ev envI M₀ mTerm).getD 0).toNat
            let amt := ((ev envI M₀ c).getD 1).toNat
            ([(tagCta, .contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
          | .mbarWaitParityDyn mTerm par =>
            let b := ((ev envI M₀ mTerm).getD 0).toNat
            let p := (((ev envI M₀ par).getD 0) % 2).toNat
            ([(tagCta, .waitParity (mbarObjId b) p, nVal, false)], [])
          | .tmaLoadDyn mTerm slotTerm bytesTerm =>
            let b := ((ev envI M₀ mTerm).getD 0).toNat
            let sl := ((ev envI M₀ slotTerm).getD 0).toNat
            let cidObj := copyObjId (2 * sl)
            let bytes := max 1 ((ev envI M₀ bytesTerm).getD 1).toNat
            ([(tagCta, .contrib cidObj 1, 0, false)],
             [[(tagCopy, .waitParity cidObj 0, 0), (tagCopy, .contrib (mbarObjId b) bytes, nVal)]])
          | .barSyncNum id _ =>
            ([(tagCta, .contrib (barObjId id) 1, nVal, false),
              (tagCta, .waitRound (barObjId id), nVal, false)], [])
          | .warpSyncNum _ _ =>
            ([(tagCta, .contrib (warpObjId (tid / 32) 0) 1, 0, true)], [])
      | .loop depth _ place guard trips _ body =>
        let envI := iterListEnv env iters
        if ev envI M₀ guard != some 1 then
          ([], [])
        else
          let nTrips := ((ev envI M₀ trips).getD 0).toNat
          (List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
            let (bA, bC) :=
              evalItemsTaggedExtRV folds hasRed tid env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)
    let (restActs, restCopies) := evalItemsTaggedExtRV folds hasRed tid env M₀ pathPfx iters rest
    (curActs ++ restActs, curCopies ++ restCopies)

private theorem evalItemsTaggedExtRV_loop_foldl_strip
    (folds : List CarriedFoldSpec) (hasRed : Bool)
    (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (depth : Nat) (iters : List (Nat × Nat)) (body : List SyncItemSummary)
    (ks : List Nat)
    (aT : List (SyncActTag × SyncAct × ℤ × Bool)) (cT : List (List (SyncActTag × SyncAct × ℤ)))
    (hbody : ∀ k,
      (evalItemsTaggedExtRV folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body).1.map (·.2) =
        (evalItemsExtRV folds hasRed t env M₀ ((depth, k) :: iters) body).1 ∧
      (evalItemsTaggedExtRV folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body).2.map (fun cp => cp.map (·.2)) =
        (evalItemsExtRV folds hasRed t env M₀ ((depth, k) :: iters) body).2) :
    let rT := ks.foldl (init := (aT, cT)) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItemsTaggedExtRV folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    let rU := ks.foldl (init := (aT.map (·.2), cT.map (fun cp => cp.map (·.2)))) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItemsExtRV folds hasRed t env M₀ ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    rT.1.map (·.2) = rU.1 ∧ rT.2.map (fun cp => cp.map (·.2)) = rU.2 := by
  induction ks generalizing aT cT with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hb1, hb2⟩ := hbody k
    have hstep := ih (aT ++ (evalItemsTaggedExtRV folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body).1)
                     (cT ++ (evalItemsTaggedExtRV folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body).2)
    simpa [List.map_append, hb1, hb2] using hstep

theorem evalItemsTaggedExtRV_strip (folds : List CarriedFoldSpec) (hasRed : Bool)
    (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    (evalItemsTaggedExtRV folds hasRed t env M₀ pathPfx iters items).1.map (·.2) =
      (evalItemsExtRV folds hasRed t env M₀ iters items).1 ∧
    (evalItemsTaggedExtRV folds hasRed t env M₀ pathPfx iters items).2.map (fun cp => cp.map (·.2)) =
      (evalItemsExtRV folds hasRed t env M₀ iters items).2 := by
  match items with
  | [] => simp [evalItemsTaggedExtRV, evalItemsExtRV]
  | item :: rest =>
    have hrest := evalItemsTaggedExtRV_strip folds hasRed t env M₀ pathPfx iters rest
    cases item with
    | op site place guard op numTerm =>
      simp only [evalItemsTaggedExtRV, evalItemsExtRV]
      split
      · simpa [List.map_append] using hrest
      · cases op <;> simp [hrest.1, hrest.2]
        split <;> simp [hrest.1, hrest.2]
    | loop depth site place guard trips tripsHold body =>
      simp only [evalItemsTaggedExtRV, evalItemsExtRV]
      split
      · simpa [List.map_append] using hrest
      · have hbody : ∀ k,
            (evalItemsTaggedExtRV folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body).1.map (·.2) =
              (evalItemsExtRV folds hasRed t env M₀ ((depth, k) :: iters) body).1 ∧
            (evalItemsTaggedExtRV folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body).2.map (fun cp => cp.map (·.2)) =
              (evalItemsExtRV folds hasRed t env M₀ ((depth, k) :: iters) body).2 :=
          fun k => evalItemsTaggedExtRV_strip folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
        have hfold := evalItemsTaggedExtRV_loop_foldl_strip folds hasRed t env M₀ (pathPfx ++ [place]) depth iters body
          (List.range ((DlfSummary.evalIntExt folds hasRed (iterListEnv env iters) M₀ trips).getD 0).toNat) [] [] hbody
        simpa [List.map_append, hrest.1, hrest.2] using hfold

namespace DlfSummary

/-- Evaluate CTA thread `t`'s synchronization actions and spawned async copies under `rv`. -/
def evalCtaThreadRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) (t : Nat) :
    (List (SyncAct × ℤ) × List (Nat × Nat)) × List (List (SyncAct × ℤ)) :=
  match S.groups.find? (fun g => g.threads.contains t) with
  | none => (([], []), [])
  | some g =>
    let (raw, copies) := evalItemsExtRV S.carriedFolds S.hasIntReduce t (rvThreadEnv rv L cid t) M₀ [] g.items
    (numberRawActs raw, copies)

/-- All synchronization threads under `rv` (CTA threads `0 .. ntid-1` followed by spawned async copies). -/
def allEvaluatedThreadsRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) :
    Array (List (SyncAct × ℤ)) :=
  let perTid := (List.range S.ntid).map (S.evalCtaThreadRV L cid M₀ rv)
  let ctaActs := perTid.map (·.1.1)
  let copyActs := perTid.flatMap (·.2)
  (ctaActs ++ copyActs).toArray

/-- Concrete thread count of `S.syncModelRV` at `(L, cid, M₀, rv)`. -/
def numSyncThreadsRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) : Nat :=
  (S.allEvaluatedThreadsRV L cid M₀ rv).size

/-- Concrete `SyncModel` of `S` under `RunVal` `rv` (genuine `Var.ctaTrips` + 32-lane warp barriers). -/
def syncModelRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) :
    SyncModel (S.numSyncThreadsRV L cid M₀ rv) :=
  let ths := S.allEvaluatedThreadsRV L cid M₀ rv
  let env0 := rvThreadEnv rv L cid 0
  let ev := DlfSummary.evalIntExt S.carriedFolds S.hasIntReduce
  { prog := fun t => (ths[t.1]'t.2).map (·.1)
    need := fun o J =>
      if o % 5 == 4 then
        32
      else
        let symCount := (S.evalCtaThreadRV L cid M₀ rv 0).1.2.lookup o
        match symCount with
        | some c => if c > 0 then max 1 S.ntid else 1
        | none =>
          match S.objects.find? (·.objId == o) with
          | some ob =>
            let ndTerm :=
              if ob.periodicNeeds.isEmpty then (ob.roundNeeds.lookup J).getD ob.need
              else (ob.periodicNeeds[J % ob.periodicNeeds.length]?).getD ob.need
            max 1 ((ev env0 M₀ ndTerm).getD 1).toNat
          | none =>
            if S.hasDynamicObjects && hasContribTo ths o then
              if o % 5 == 3 then 128 else 1
            else 1 }

/-- Concrete `SyncPlan` of `S` under `RunVal` `rv`. -/
def syncPlanRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) :
    SyncPlan (S.numSyncThreadsRV L cid M₀ rv) :=
  let ths := S.allEvaluatedThreadsRV L cid M₀ rv
  let env0 := rvThreadEnv rv L cid 0
  let ev := DlfSummary.evalIntExt S.carriedFolds S.hasIntReduce
  { num := fun e => (((ths[e.1.1]'e.1.2)[e.2]?).map (·.2)).getD 0
    phases := fun o =>
      if o % 5 == 4 then
        let w := (o / 5) / 2 ^ 24
        if w * 32 < S.ntid then
          ((S.evalCtaThreadRV L cid M₀ rv (w * 32)).1.2.lookup o).getD 0
        else 0
      else
        let symCount := (S.evalCtaThreadRV L cid M₀ rv 0).1.2.lookup o
        match symCount with
        | some c => c
        | none =>
          match S.objects.find? (·.objId == o) with
          | some ob => ((ev env0 M₀ ob.phases).getD 0).toNat
          | none =>
            if S.hasDynamicObjects && (o % 5 == 2 || o % 5 == 3) && hasContribTo ths o then 1 else 0 }

/-- Tagged synchronization threads under `rv`. -/
def allEvaluatedThreadsTaggedRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) :
    Array (List (SyncActTag × SyncAct × ℤ)) :=
  let perTid := (List.range S.ntid).map fun t =>
    match S.groups.find? (fun g => g.threads.contains t) with
    | none => (([], []), [])
    | some g =>
      let (raw, copies) := evalItemsTaggedExtRV S.carriedFolds S.hasIntReduce t (rvThreadEnv rv L cid t) M₀ [] [] g.items
      (numberRawActsTagged raw, copies)
  let ctaActs := perTid.map (·.1.1)
  let copyActs := perTid.flatMap (·.2)
  (ctaActs ++ copyActs).toArray

theorem allEvaluatedThreadsTaggedRV_strip (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) :
    (S.allEvaluatedThreadsTaggedRV L cid M₀ rv).map (fun xs => xs.map (·.2)) =
      S.allEvaluatedThreadsRV L cid M₀ rv := by
  unfold allEvaluatedThreadsTaggedRV allEvaluatedThreadsRV evalCtaThreadRV
  apply Array.toList_inj.mp
  rw [Array.toList_map, List.toList_toArray, List.toList_toArray]
  rw [List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    dsimp only [Function.comp_apply]
    cases S.groups.find? (fun g => g.threads.contains t) with
    | none => rfl
    | some g =>
      have h1 := (evalItemsTaggedExtRV_strip S.carriedFolds S.hasIntReduce t (rvThreadEnv rv L cid t) M₀ [] [] g.items).1
      have h2 := (numberRawActsTagged_strip (evalItemsTaggedExtRV S.carriedFolds S.hasIntReduce t (rvThreadEnv rv L cid t) M₀ [] [] g.items).1).1
      simpa [h1] using h2
  · simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro t _
    cases S.groups.find? (fun g => g.threads.contains t) with
    | none => rfl
    | some g =>
      exact (evalItemsTaggedExtRV_strip S.carriedFolds S.hasIntReduce t (rvThreadEnv rv L cid t) M₀ [] [] g.items).2

/-- Source tag of event `e` in `S.syncModelRV L cid M₀ rv`. -/
def eventTagRV? (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (e : SyncEv (S.numSyncThreadsRV L cid M₀ rv)) : Option SyncActTag :=
  match (S.allEvaluatedThreadsTaggedRV L cid M₀ rv)[e.1.1]? with
  | some xs => (xs[e.2]?).map (·.1)
  | none => none

theorem eventTagRV?_act_num (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    {tid idx : Nat} {xs : List (SyncActTag × SyncAct × ℤ)} {tag : SyncActTag} {act : SyncAct} {n : ℤ}
    (ht : (S.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? = some xs)
    (hi : xs[idx]? = some (tag, act, n)) :
    ∃ (htLt : tid < S.numSyncThreadsRV L cid M₀ rv),
      let e : SyncEv (S.numSyncThreadsRV L cid M₀ rv) := (⟨tid, htLt⟩, idx)
      S.eventTagRV? L cid M₀ rv e = some tag ∧
      (S.syncModelRV L cid M₀ rv).act e.1 e.2 = some act ∧
      (S.syncPlanRV L cid M₀ rv).num e = n := by
  have hstrip := allEvaluatedThreadsTaggedRV_strip S L cid M₀ rv
  have hsize : (S.allEvaluatedThreadsTaggedRV L cid M₀ rv).size = S.numSyncThreadsRV L cid M₀ rv := by
    unfold numSyncThreadsRV
    rw [← hstrip, Array.size_map]
  have htLt : tid < S.numSyncThreadsRV L cid M₀ rv := by
    rw [← hsize]
    exact (Array.getElem?_eq_some_iff.mp ht).1
  refine ⟨htLt, ?_, ?_, ?_⟩
  · unfold eventTagRV?
    simp [ht, hi]
  · unfold syncModelRV SyncModel.act
    have hget : (S.allEvaluatedThreadsRV L cid M₀ rv)[tid]? = some (xs.map (·.2)) := by
      rw [← hstrip, Array.getElem?_map, ht]; rfl
    have hget' : (S.allEvaluatedThreadsRV L cid M₀ rv)[tid]'htLt = xs.map (·.2) := by
      have := Array.getElem?_eq_getElem htLt
      rw [hget] at this
      exact Option.some.inj this.symm
    simp [hget', hi]
  · unfold syncPlanRV
    have hget : (S.allEvaluatedThreadsRV L cid M₀ rv)[tid]? = some (xs.map (·.2)) := by
      rw [← hstrip, Array.getElem?_map, ht]; rfl
    have hget' : (S.allEvaluatedThreadsRV L cid M₀ rv)[tid]'htLt = xs.map (·.2) := by
      have := Array.getElem?_eq_getElem htLt
      rw [hget] at this
      exact Option.some.inj this.symm
    simp [hget', hi]

/-- Memory-causality phase-edge filter on `S.syncModelRV` (PTX ISA §8.9.1.1). -/
def memPhaseAllowRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (a b : SyncEv (S.numSyncThreadsRV L cid M₀ rv)) : Prop :=
  (a.1.1 < S.ntid → b.1.1 < S.ntid) ∧
  (∀ tag, S.eventTagRV? L cid M₀ rv a = some tag → tag.releasing = true)

private theorem foldl_copies_propRV {α : Type} (ks : List Nat)
    (step : Nat → List α × List (List (SyncActTag × SyncAct × ℤ)))
    (P : SyncActTag × SyncAct × ℤ → Prop)
    (hstep : ∀ k cp x, cp ∈ (step k).2 → x ∈ cp → P x)
    (aAcc : List α) (cAcc : List (List (SyncActTag × SyncAct × ℤ)))
    (hcAcc : ∀ cp ∈ cAcc, ∀ x ∈ cp, P x) :
    ∀ cp ∈ (ks.foldl (init := (aAcc, cAcc)) fun (a, c) k =>
      let (bA, bC) := step k; (a ++ bA, c ++ bC)).2, ∀ x ∈ cp, P x := by
  induction ks generalizing aAcc cAcc with
  | nil => exact hcAcc
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    intro cp hcp x hx
    rcases List.mem_append.mp hcp with h1 | h2
    · exact hcAcc cp h1 x hx
    · exact hstep k cp x h2 hx

private theorem evalItemsTaggedExtRV_copies_isCopy (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    ∀ cp ∈ (evalItemsTaggedExtRV folds hasRed tid env M₀ pathPfx iters items).2, ∀ x ∈ cp, x.1.isCopy = true := by
  match items with
  | [] => simp [evalItemsTaggedExtRV]
  | item :: rest =>
    have hrest := evalItemsTaggedExtRV_copies_isCopy folds hasRed tid env M₀ pathPfx iters rest
    intro cp hcp x hx
    unfold evalItemsTaggedExtRV at hcp
    rcases List.mem_append.mp hcp with hcur | htail
    · cases item with
      | op site place guard op numTerm =>
        dsimp only at hcur
        split at hcur
        · cases hcur
        · cases op with
          | warpCollective kind mask => by_cases hw : isFullWarpBarrier kind mask = true <;> simp [hw] at hcur
          | _ => simp at hcur <;> rcases hcur with rfl <;> simp at hx <;> rcases hx with rfl | rfl <;> rfl
      | loop depth site place guard trips _ body =>
        dsimp only at hcur
        split at hcur
        · cases hcur
        · exact foldl_copies_propRV
            (List.range ((DlfSummary.evalIntExt folds hasRed (iterListEnv env iters) M₀ trips).getD 0).toNat)
            (fun k => evalItemsTaggedExtRV folds hasRed tid env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body)
            (fun y => y.1.isCopy = true)
            (fun k cp x hcp hx => evalItemsTaggedExtRV_copies_isCopy folds hasRed tid env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body cp hcp x hx)
            [] [] (by simp) cp hcur x hx
    · exact hrest cp htail x hx

/-- Any event tagged `isCopy = false` in `allEvaluatedThreadsTaggedRV` belongs to a CTA thread (`e.1.1 < S.ntid`). -/
theorem tid_lt_ntid_of_isCopy_falseRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    {e : SyncEv (S.numSyncThreadsRV L cid M₀ rv)} {tag : SyncActTag}
    (hev : S.eventTagRV? L cid M₀ rv e = some tag) (hcopy : tag.isCopy = false) :
    e.1.1 < S.ntid := by
  unfold eventTagRV? allEvaluatedThreadsTaggedRV at hev
  set perTid := (List.range S.ntid).map fun t =>
    match S.groups.find? (fun g => g.threads.contains t) with
    | none => ((([] : List (SyncActTag × SyncAct × ℤ)), ([] : List (Nat × Nat))), ([] : List (List (SyncActTag × SyncAct × ℤ))))
    | some g =>
      let (raw, copies) := evalItemsTaggedExtRV S.carriedFolds S.hasIntReduce t (rvThreadEnv rv L cid t) M₀ [] [] g.items
      (numberRawActsTagged raw, copies)
  set ctaActs := perTid.map (·.1.1)
  set copyActs := perTid.flatMap (·.2)
  have hctaLen : ctaActs.length = S.ntid := by simp [ctaActs, perTid]
  by_contra hge
  have hge' : ctaActs.length ≤ e.1.1 := by omega
  have hget : (ctaActs ++ copyActs).toArray[e.1.1]? = copyActs[e.1.1 - ctaActs.length]? := by
    simp [List.getElem?_append_right hge']
  rw [hget] at hev
  cases hcp : copyActs[e.1.1 - ctaActs.length]? with
  | none => simp [hcp] at hev
  | some cp =>
    rw [hcp] at hev
    dsimp only at hev
    cases hx : cp[e.2]? with
    | none => simp [hx] at hev
    | some x =>
      rw [hx] at hev
      simp only [Option.map_some, Option.some.injEq] at hev
      have hcpMem : cp ∈ copyActs := List.mem_of_getElem? hcp
      have hxMem : x ∈ cp := List.mem_of_getElem? hx
      obtain ⟨elem, helem, hcpIn⟩ := List.mem_flatMap.mp hcpMem
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp helem
      dsimp only at hcpIn
      cases hg : S.groups.find? (fun g => g.threads.contains t) with
      | none => rw [hg] at hcpIn; cases hcpIn
      | some g =>
        simp only [hg] at hcpIn
        have htrue := evalItemsTaggedExtRV_copies_isCopy S.carriedFolds S.hasIntReduce t
          (rvThreadEnv rv L cid t) M₀ [] [] g.items cp hcpIn x hxMem
        rw [hev, hcopy] at htrue
        cases htrue

/-- Single-hop restricted `SyncModel.BeforeWhen` under `RunVal` `rv` and certified plan `P`. -/
theorem beforeWhen_of_tagged_eventsRV {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {P : SyncPlan (S.numSyncThreadsRV L cid M₀ rv)}
    {c w : SyncEv (S.numSyncThreadsRV L cid M₀ rv)} {o amt : Nat} {tag₁ tag₂ : SyncActTag} {act₂ : SyncAct}
    (hev₁ : S.eventTagRV? L cid M₀ rv c = some tag₁)
    (hrel₁ : tag₁.releasing = true)
    (hact₁ : (S.syncModelRV L cid M₀ rv).act c.1 c.2 = some (.contrib o amt))
    (hev₂ : S.eventTagRV? L cid M₀ rv w = some tag₂)
    (hcopy₂ : tag₂.isCopy = false)
    (hact₂ : (S.syncModelRV L cid M₀ rv).act w.1 w.2 = some act₂)
    (hwait₂ : (∃ p, act₂ = .waitParity o p) ∨ act₂ = .waitRound o)
    (hle : P.num c ≤ P.num w)
    (hE : (S.syncModelRV L cid M₀ rv).Exact P)
    (hStep : P.num c = P.num w ∨
      ((∃ p, act₂ = .waitParity o p) ∧ (S.syncModelRV L cid M₀ rv).WellNumbered P) ∨
      (act₂ = .waitRound o ∧ (S.syncModelRV L cid M₀ rv).RoundPrev P o w.1)) :
    (S.syncModelRV L cid M₀ rv).BeforeWhen P (S.memPhaseAllowRV L cid M₀ rv) c w := by
  have hc : (S.syncModelRV L cid M₀ rv).contribObj? c = some o := by
    simp [SyncModel.contribObj?, SyncModel.actAt, hact₁]
  have hw : (S.syncModelRV L cid M₀ rv).waitObj? w = some o := by
    rcases hwait₂ with ⟨p, rfl⟩ | rfl <;> simp [SyncModel.waitObj?, SyncModel.actAt, hact₂]
  have hw_cta : w.1.1 < S.ntid := S.tid_lt_ntid_of_isCopy_falseRV L cid M₀ rv hev₂ hcopy₂
  have hallow : ∀ i', S.memPhaseAllowRV L cid M₀ rv c (w.1, i') := fun _ =>
    ⟨fun _ => hw_cta, fun tag htag => by rw [hev₁] at htag; injection htag with h; subst h; exact hrel₁⟩
  rcases hStep with heq | ⟨⟨p, rfl⟩, hW⟩ | ⟨rfl, hR⟩
  · exact SyncModel.BeforeWhen.of_contrib_eq_wait hc hw heq (hallow w.2)
  · exact SyncModel.BeforeWhen.of_contrib_le_waitParity hE hW hc hact₂ hle hallow
  · exact SyncModel.BeforeWhen.of_contrib_le_waitRound hE hR hc hact₂ hle hallow

/-- `EvAtOrAfterDone` under `RunVal` `rv` and certified `SyncPlan` `P`. -/
def EvAtOrAfterDoneWithPlanRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (P : SyncPlan (S.numSyncThreadsRV L cid M₀ rv))
    (a : SharedAccessSummary) (t : Nat) (iters : List (Nat × Nat))
    (c : SyncEv (S.numSyncThreadsRV L cid M₀ rv)) : Prop :=
  (∃ tag, S.eventTagRV? L cid M₀ rv c = some tag ∧
    tag.issuerTid = t ∧
    if a.engine then
      (tag.isCopy = true ∧ tag.path = a.syncPath ∧ tag.iters = iters) ∨
      (a.donePath ≠ [] ∧ S.hasCopyOpAt a.group a.syncPath = false ∧ tag.isCopy = false ∧
        ProgramPosLe a.donePath (shiftDoneIters a.doneDelta iters) tag.path tag.iters)
    else
      (tag.isCopy = false ∧ tag.releasing = true ∧ ProgramPosLe a.syncPath iters tag.path tag.iters)) ∨
  (a.engine = true ∧ a.donePath ≠ [] ∧ S.hasCopyOpAt a.group a.syncPath = false ∧
    ∃ (c₀ : SyncEv (S.numSyncThreadsRV L cid M₀ rv)) (tag₀ tag : SyncActTag) (o : Nat),
      S.eventTagRV? L cid M₀ rv c₀ = some tag₀ ∧
      tag₀.issuerTid = t ∧ tag₀.isCopy = false ∧
      tag₀.path = a.donePath ∧ tag₀.iters = shiftDoneIters a.doneDelta iters ∧
      o % 5 = 3 ∧
      (S.syncModelRV L cid M₀ rv).act c₀.1 c₀.2 = some (.waitParity o 0) ∧
      S.eventTagRV? L cid M₀ rv c = some tag ∧ tag.isCopy = false ∧
      (S.syncModelRV L cid M₀ rv).act c.1 c.2 = some (.waitParity o 0) ∧
      P.num c = P.num c₀)

/-- `EvAtOrAfterDone` under `RunVal` `rv` using `S.syncPlanRV`. -/
abbrev EvAtOrAfterDoneRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (a : SharedAccessSummary) (t : Nat) (iters : List (Nat × Nat))
    (c : SyncEv (S.numSyncThreadsRV L cid M₀ rv)) : Prop :=
  S.EvAtOrAfterDoneWithPlanRV L cid M₀ rv (S.syncPlanRV L cid M₀ rv) a t iters c

/-- `EvAtOrBeforeStart` under `RunVal` `rv`. -/
def EvAtOrBeforeStartRV (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (a : SharedAccessSummary) (t : Nat) (iters : List (Nat × Nat))
    (w : SyncEv (S.numSyncThreadsRV L cid M₀ rv)) : Prop :=
  ∃ tag, S.eventTagRV? L cid M₀ rv w = some tag ∧
    tag.issuerTid = t ∧ tag.isCopy = false ∧
    ProgramPosLt tag.path tag.iters a.syncPath iters

/-- Cut-fact satisfaction under `rv`. -/
def CutValSatisfiesRV (S : DlfSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) : Prop :=
  ∀ f ∈ S.cutFacts, ∀ (cid : Dim3) (t : Nat), InGrid L S.ntid cid t →
    HoldsIn (rvThreadEnv rv L cid t) M₀ f

/-- All six `SyncModel` conditions hold on the exact PTX model `S.syncModelRV L cid M₀ rv`
(witnessed by an exact `SyncPlan P`) across every valid CTA and `rv` satisfying `SafeRV`. -/
def AllCtasConditionsHoldRV (S : DlfSummary) (ms : MemSpec 𝕜)
    (params : List Param) (binding : Binding)
    (SafeRV : Launch 𝕜 → Mem 𝕜 → (sz : ms.Sizes) → ms.In sz → RunVal 𝕜 → Prop) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (i : ms.In sz) (rv : RunVal 𝕜) (cid : Dim3),
    SafeRV L M₀ sz i rv →
    S.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
    (LoweredSpec.of (ms.spec sz) params binding L).pre s i M₀ →
    S.CutValSatisfiesRV L M₀ rv →
    cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
    let M := S.syncModelRV L cid M₀ rv
    ∃ P : SyncPlan (S.numSyncThreadsRV L cid M₀ rv),
      M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P

/-- Master `RunVal`-instantiated Deadlock-Freedom & Termination contract over the exact PTX
synchronization model `S.syncModelRV L cid M₀ rv`. -/
def AllCtasDeadlockFreeRV (S : DlfSummary) (ms : MemSpec 𝕜)
    (params : List Param) (binding : Binding)
    (SafeRV : Launch 𝕜 → Mem 𝕜 → (sz : ms.Sizes) → ms.In sz → RunVal 𝕜 → Prop) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (i : ms.In sz) (rv : RunVal 𝕜) (cid : Dim3),
    SafeRV L M₀ sz i rv →
    S.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
    (LoweredSpec.of (ms.spec sz) params binding L).pre s i M₀ →
    S.CutValSatisfiesRV L M₀ rv →
    cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
    let M := S.syncModelRV L cid M₀ rv
    (∃ P : SyncPlan (S.numSyncThreadsRV L cid M₀ rv),
      M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumberedHB P) ∧
    M.DeadlockFree ∧ M.Terminates ∧
    (∀ s₀ : SCTAConfig 𝕜 S.ntid, SyncBridge L s₀ M → SCTADeadlockFree L s₀)

theorem allCtasDeadlockFreeRV_of_conditions {S : DlfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding}
    {SafeRV : Launch 𝕜 → Mem 𝕜 → (sz : ms.Sizes) → ms.In sz → RunVal 𝕜 → Prop}
    (h : S.AllCtasConditionsHoldRV ms params binding SafeRV) :
    S.AllCtasDeadlockFreeRV ms params binding SafeRV := by
  intro L M₀ sz s i rv cid hSafe hL hM hSpec hpre hcuts hcid
  obtain ⟨P, hE, hN, hG1, hG2, hO, hW⟩ := h L M₀ sz s i rv cid hSafe hL hM hSpec hpre hcuts hcid
  refine ⟨⟨P, hE, hN, hG1, hG2, hO, hW.toHB⟩,
    SyncModel.deadlockFree hE hN hG1 hG2 hO hW,
    SyncModel.terminates hE hN hG1 hG2 hO hW,
    fun s₀ B => B.deadlockFree_of_conditions hE hN hG1 hG2 hO hW⟩

end DlfSummary

namespace DrfSummary

/-- Active loop iterations under `RunVal` `rv` and `evalIntExt`. -/
def ValidItersRV (S : DrfSummary) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (specIters : List (Nat × SymTerm)) (iters : List (Nat × Nat)) : Prop :=
  iters.map (·.1) = specIters.map (·.1) ∧
  ∀ d trips k, (d, trips) ∈ specIters → (d, k) ∈ iters →
    ∃ n, DlfSummary.evalIntExt S.sync.carriedFolds S.sync.hasIntReduce (iterListEnv env iters) M₀ trips = some n ∧
      (k : ℤ) < n

/-- Active dynamic shared-memory occurrence under `RunVal` `rv` and `evalIntExt`. -/
def ActiveSharedOccRV (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (a : SharedAccessSummary) (t p : Nat) (iters : List (Nat × Nat)) : Prop :=
  t < S.ntid ∧ p < a.parts ∧
  S.ValidItersRV (rvThreadEnv rv L cid t) M₀ a.iters iters ∧
  DlfSummary.evalIntExt S.sync.carriedFolds S.sync.hasIntReduce (rvAccessValEnv rv L cid t p iters) M₀ a.guard = some 1

/-- Active dynamic occurrence of `f : ProxyFenceSummary` under `RunVal` `rv`. -/
def ActiveProxyFenceRV (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (f : ProxyFenceSummary) (t : Nat) (iters : List (Nat × Nat)) : Prop :=
  t < S.ntid ∧
  S.ValidItersRV (rvThreadEnv rv L cid t) M₀ f.iters iters ∧
  DlfSummary.evalIntExt S.sync.carriedFolds S.sync.hasIntReduce (iterListEnv (rvThreadEnv rv L cid t) iters) M₀ f.guard = some 1

/-- An active `fence.proxy.async` on thread `t₁` occurs in program order strictly between generic
access `(a₁, t₁, iters₁)` and async access `(a₂, t₁, iters₂)` under `RunVal` `rv`. -/
def HasProxyFenceBetweenRV (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (a₂ : SharedAccessSummary) (iters₂ : List (Nat × Nat)) : Prop :=
  ∃ f ∈ S.proxyFences, ∃ itF : List (Nat × Nat),
    f.group = a₁.group ∧
    S.ActiveProxyFenceRV L cid M₀ rv f t₁ itF ∧
    ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ f.syncPath f.syncOrder itF ∧
    ProgramOrderLt f.syncPath f.syncOrder itF a₂.syncPath a₂.syncOrder iters₂

/-- An active `fence.proxy.async` on thread `t₁` occurs in program order after generic access
`(a₁, t₁, iters₁)` and at or before CTA release event `c` on thread `t₁` under `RunVal` `rv`. -/
def HasProxyFenceBeforeEvRV (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (c : SyncEv (S.sync.numSyncThreadsRV L cid M₀ rv)) : Prop :=
  ∃ tag_c, S.sync.eventTagRV? L cid M₀ rv c = some tag_c ∧
    tag_c.issuerTid = t₁ ∧ tag_c.isCopy = false ∧
    ∃ f ∈ S.proxyFences, ∃ itF : List (Nat × Nat),
      f.group = a₁.group ∧
      S.ActiveProxyFenceRV L cid M₀ rv f t₁ itF ∧
      ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ f.syncPath f.syncOrder itF ∧
      ProgramPosLe f.syncPath itF tag_c.path tag_c.iters

/-- Direct restricted `SyncModel.BeforeWhen` happens-before relation inside `S.sync.syncModelRV`
under plan `P`, enforcing PTX ISA §8.9.1.1 and §8.9.5. -/
def SyncBeforeWithPlanRV (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv))
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (a₂ : SharedAccessSummary) (t₂ : Nat) (iters₂ : List (Nat × Nat)) : Prop :=
  let M := S.sync.syncModelRV L cid M₀ rv
  (a₁.engine = false ∧ a₁.group = a₂.group ∧ t₁ = t₂ ∧
    ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ a₂.syncPath a₂.syncOrder iters₂ ∧
    (a₁.async = false → a₂.async = true → S.HasProxyFenceBetweenRV L cid M₀ rv a₁ t₁ iters₁ a₂ iters₂)) ∨
  (∃ c w : SyncEv (S.sync.numSyncThreadsRV L cid M₀ rv),
    S.sync.EvAtOrAfterDoneWithPlanRV L cid M₀ rv P a₁ t₁ iters₁ c ∧
    S.sync.EvAtOrBeforeStartRV L cid M₀ rv a₂ t₂ iters₂ w ∧
    M.BeforeWhen P (S.sync.memPhaseAllowRV L cid M₀ rv) c w ∧
    (a₁.async = false → a₂.async = true → S.HasProxyFenceBeforeEvRV L cid M₀ rv a₁ t₁ iters₁ c))

/-- Symmetric `SyncModel.BeforeWhen` ordering inside `S.sync.syncModelRV` under plan `P`. -/
def SyncHbOrderedWithPlanRV (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv))
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (a₂ : SharedAccessSummary) (t₂ : Nat) (iters₂ : List (Nat × Nat)) : Prop :=
  S.SyncBeforeWithPlanRV L cid M₀ rv P a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
  S.SyncBeforeWithPlanRV L cid M₀ rv P a₂ t₂ iters₂ a₁ t₁ iters₁

theorem SyncHbOrderedWithPlanRV.symm {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv)}
    {a₁ : SharedAccessSummary} {t₁ : Nat} {iters₁ : List (Nat × Nat)}
    {a₂ : SharedAccessSummary} {t₂ : Nat} {iters₂ : List (Nat × Nat)}
    (h : S.SyncHbOrderedWithPlanRV L cid M₀ rv P a₁ t₁ iters₁ a₂ t₂ iters₂) :
    S.SyncHbOrderedWithPlanRV L cid M₀ rv P a₂ t₂ iters₂ a₁ t₁ iters₁ :=
  Or.symm h

/-- One-hop restricted `SyncModel.BeforeWhen` witness under `RunVal` `rv` and certified plan `P`. -/
theorem syncBeforeWithPlanRV_of_tagged_one_hop {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv)}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {tid₁ idx₁ tid₂ idx₂ o a : Nat} {n₁ n₂ : ℤ}
    {xs₁ xs₂ : List (SyncActTag × SyncAct × ℤ)} {tag₁ tag₂ : SyncActTag} {act₂ : SyncAct}
    (ht₁ : (S.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid₁]? = some xs₁)
    (hi₁ : xs₁[idx₁]? = some (tag₁, .contrib o a, n₁))
    (hrel₁ : tag₁.releasing = true)
    (htag₁ : tag₁.issuerTid = t₁ ∧
      if a₁.engine then
        (tag₁.isCopy = true ∧ tag₁.path = a₁.syncPath ∧ tag₁.iters = iters₁) ∨
        (a₁.donePath ≠ [] ∧ S.sync.hasCopyOpAt a₁.group a₁.syncPath = false ∧ tag₁.isCopy = false ∧
          ProgramPosLe a₁.donePath (DlfSummary.shiftDoneIters a₁.doneDelta iters₁) tag₁.path tag₁.iters)
      else (tag₁.isCopy = false ∧ ProgramPosLe a₁.syncPath iters₁ tag₁.path tag₁.iters))
    (ht₂ : (S.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid₂]? = some xs₂)
    (hi₂ : xs₂[idx₂]? = some (tag₂, act₂, n₂))
    (hwait₂ : (∃ p, act₂ = .waitParity o p) ∨ act₂ = .waitRound o)
    (htag₂ : tag₂.issuerTid = t₂ ∧ tag₂.isCopy = false ∧ ProgramPosLt tag₂.path tag₂.iters a₂.syncPath iters₂)
    (hle : ∀ (h₁ : tid₁ < S.sync.numSyncThreadsRV L cid M₀ rv) (h₂ : tid₂ < S.sync.numSyncThreadsRV L cid M₀ rv),
      P.num (⟨tid₁, h₁⟩, idx₁) ≤ P.num (⟨tid₂, h₂⟩, idx₂))
    (hE : (S.sync.syncModelRV L cid M₀ rv).Exact P)
    (hStep : ∀ (h₁ : tid₁ < S.sync.numSyncThreadsRV L cid M₀ rv) (h₂ : tid₂ < S.sync.numSyncThreadsRV L cid M₀ rv),
      P.num (⟨tid₁, h₁⟩, idx₁) = P.num (⟨tid₂, h₂⟩, idx₂) ∨
      ((∃ p, act₂ = .waitParity o p) ∧ (S.sync.syncModelRV L cid M₀ rv).WellNumbered P) ∨
      (act₂ = .waitRound o ∧ (S.sync.syncModelRV L cid M₀ rv).RoundPrev P o ⟨tid₂, h₂⟩))
    (hfence : a₁.async = false → a₂.async = true →
      ∀ (htLt₁ : tid₁ < S.sync.numSyncThreadsRV L cid M₀ rv),
        S.sync.eventTagRV? L cid M₀ rv (⟨tid₁, htLt₁⟩, idx₁) = some tag₁ →
        S.HasProxyFenceBeforeEvRV L cid M₀ rv a₁ t₁ iters₁ (⟨tid₁, htLt₁⟩, idx₁)) :
    S.SyncBeforeWithPlanRV L cid M₀ rv P a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  obtain ⟨htLt₁, hev₁, hact₁, _⟩ := S.sync.eventTagRV?_act_num L cid M₀ rv ht₁ hi₁
  obtain ⟨htLt₂, hev₂, hact₂, _⟩ := S.sync.eventTagRV?_act_num L cid M₀ rv ht₂ hi₂
  let c : SyncEv (S.sync.numSyncThreadsRV L cid M₀ rv) := (⟨tid₁, htLt₁⟩, idx₁)
  let w : SyncEv (S.sync.numSyncThreadsRV L cid M₀ rv) := (⟨tid₂, htLt₂⟩, idx₂)
  right
  have hdone₁ : S.sync.EvAtOrAfterDoneWithPlanRV L cid M₀ rv P a₁ t₁ iters₁ c := by
    refine Or.inl ⟨tag₁, hev₁, htag₁.1, ?_⟩
    cases he : a₁.engine <;> simp only [he] at htag₁ ⊢
    · exact ⟨htag₁.2.1, hrel₁, htag₁.2.2⟩
    · exact htag₁.2
  exact ⟨c, w, hdone₁, ⟨tag₂, hev₂, htag₂⟩,
    DlfSummary.beforeWhen_of_tagged_eventsRV hev₁ hrel₁ hact₁ hev₂ htag₂.2.1 hact₂ hwait₂
      (hle htLt₁ htLt₂) hE (hStep htLt₁ htLt₂),
    fun ha₁ ha₂ => hfence ha₁ ha₂ htLt₁ hev₁⟩

/-- Two-hop restricted `SyncModel.BeforeWhen` witness under `RunVal` `rv` and certified plan `P`. -/
theorem syncBeforeWithPlanRV_of_tagged_two_hops {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv)}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {tid₁ idx₁ tidM idxM₁ idxM₂ tid₂ idx₂ o₁ o₂ amt₁ amt₂ : Nat} {n₁ nM₁ nM₂ n₂ : ℤ}
    {xs₁ xsM xs₂ : List (SyncActTag × SyncAct × ℤ)} {tag₁ tagM₁ tagM₂ tag₂ : SyncActTag} {actM₁ act₂ : SyncAct}
    (ht₁ : (S.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid₁]? = some xs₁)
    (hi₁ : xs₁[idx₁]? = some (tag₁, .contrib o₁ amt₁, n₁))
    (hrel₁ : tag₁.releasing = true)
    (htag₁ : tag₁.issuerTid = t₁ ∧
      if a₁.engine then
        (tag₁.isCopy = true ∧ tag₁.path = a₁.syncPath ∧ tag₁.iters = iters₁) ∨
        (a₁.donePath ≠ [] ∧ S.sync.hasCopyOpAt a₁.group a₁.syncPath = false ∧ tag₁.isCopy = false ∧
          ProgramPosLe a₁.donePath (DlfSummary.shiftDoneIters a₁.doneDelta iters₁) tag₁.path tag₁.iters)
      else (tag₁.isCopy = false ∧ ProgramPosLe a₁.syncPath iters₁ tag₁.path tag₁.iters))
    (htM : (S.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tidM]? = some xsM)
    (hiM₁ : xsM[idxM₁]? = some (tagM₁, actM₁, nM₁))
    (hcopyM₁ : tagM₁.isCopy = false)
    (hwaitM : (∃ p, actM₁ = .waitParity o₁ p) ∨ actM₁ = .waitRound o₁)
    (hiM₂ : xsM[idxM₂]? = some (tagM₂, .contrib o₂ amt₂, nM₂))
    (hrelM₂ : tagM₂.releasing = true)
    (hmidLe : idxM₁ ≤ idxM₂)
    (ht₂ : (S.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid₂]? = some xs₂)
    (hi₂ : xs₂[idx₂]? = some (tag₂, act₂, n₂))
    (hwait₂ : (∃ p, act₂ = .waitParity o₂ p) ∨ act₂ = .waitRound o₂)
    (htag₂ : tag₂.issuerTid = t₂ ∧ tag₂.isCopy = false ∧ ProgramPosLt tag₂.path tag₂.iters a₂.syncPath iters₂)
    (hle₁ : ∀ (h₁ : tid₁ < S.sync.numSyncThreadsRV L cid M₀ rv) (hM : tidM < S.sync.numSyncThreadsRV L cid M₀ rv),
      P.num (⟨tid₁, h₁⟩, idx₁) ≤ P.num (⟨tidM, hM⟩, idxM₁))
    (hle₂ : ∀ (hM : tidM < S.sync.numSyncThreadsRV L cid M₀ rv) (h₂ : tid₂ < S.sync.numSyncThreadsRV L cid M₀ rv),
      P.num (⟨tidM, hM⟩, idxM₂) ≤ P.num (⟨tid₂, h₂⟩, idx₂))
    (hE : (S.sync.syncModelRV L cid M₀ rv).Exact P)
    (hStep₁ : ∀ (h₁ : tid₁ < S.sync.numSyncThreadsRV L cid M₀ rv) (hM : tidM < S.sync.numSyncThreadsRV L cid M₀ rv),
      P.num (⟨tid₁, h₁⟩, idx₁) = P.num (⟨tidM, hM⟩, idxM₁) ∨
      ((∃ p, actM₁ = .waitParity o₁ p) ∧ (S.sync.syncModelRV L cid M₀ rv).WellNumbered P) ∨
      (actM₁ = .waitRound o₁ ∧ (S.sync.syncModelRV L cid M₀ rv).RoundPrev P o₁ ⟨tidM, hM⟩))
    (hStep₂ : ∀ (hM : tidM < S.sync.numSyncThreadsRV L cid M₀ rv) (h₂ : tid₂ < S.sync.numSyncThreadsRV L cid M₀ rv),
      P.num (⟨tidM, hM⟩, idxM₂) = P.num (⟨tid₂, h₂⟩, idx₂) ∨
      ((∃ p, act₂ = .waitParity o₂ p) ∧ (S.sync.syncModelRV L cid M₀ rv).WellNumbered P) ∨
      (act₂ = .waitRound o₂ ∧ (S.sync.syncModelRV L cid M₀ rv).RoundPrev P o₂ ⟨tid₂, h₂⟩))
    (hfence : a₁.async = false → a₂.async = true →
      ∀ (htLt₁ : tid₁ < S.sync.numSyncThreadsRV L cid M₀ rv),
        S.sync.eventTagRV? L cid M₀ rv (⟨tid₁, htLt₁⟩, idx₁) = some tag₁ →
        S.HasProxyFenceBeforeEvRV L cid M₀ rv a₁ t₁ iters₁ (⟨tid₁, htLt₁⟩, idx₁)) :
    S.SyncBeforeWithPlanRV L cid M₀ rv P a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  obtain ⟨htLt₁, hev₁, hact₁, _⟩ := S.sync.eventTagRV?_act_num L cid M₀ rv ht₁ hi₁
  obtain ⟨htLtM, hevM₁, hactM₁, _⟩ := S.sync.eventTagRV?_act_num L cid M₀ rv htM hiM₁
  obtain ⟨_, hevM₂, hactM₂, _⟩ := S.sync.eventTagRV?_act_num L cid M₀ rv htM hiM₂
  obtain ⟨htLt₂, hev₂, hact₂, _⟩ := S.sync.eventTagRV?_act_num L cid M₀ rv ht₂ hi₂
  let c₁ : SyncEv (S.sync.numSyncThreadsRV L cid M₀ rv) := (⟨tid₁, htLt₁⟩, idx₁)
  let w₁ : SyncEv (S.sync.numSyncThreadsRV L cid M₀ rv) := (⟨tidM, htLtM⟩, idxM₁)
  let c₂ : SyncEv (S.sync.numSyncThreadsRV L cid M₀ rv) := (⟨tidM, htLtM⟩, idxM₂)
  let w₂ : SyncEv (S.sync.numSyncThreadsRV L cid M₀ rv) := (⟨tid₂, htLt₂⟩, idx₂)
  right
  have hdone₁ : S.sync.EvAtOrAfterDoneWithPlanRV L cid M₀ rv P a₁ t₁ iters₁ c₁ := by
    refine Or.inl ⟨tag₁, hev₁, htag₁.1, ?_⟩
    cases he : a₁.engine <;> simp only [he] at htag₁ ⊢
    · exact ⟨htag₁.2.1, hrel₁, htag₁.2.2⟩
    · exact htag₁.2
  have hb₁ := DlfSummary.beforeWhen_of_tagged_eventsRV hev₁ hrel₁ hact₁ hevM₁ hcopyM₁ hactM₁ hwaitM
    (hle₁ htLt₁ htLtM) hE (hStep₁ htLt₁ htLtM)
  have hb₂ := DlfSummary.beforeWhen_of_tagged_eventsRV hevM₂ hrelM₂ hactM₂ hev₂ htag₂.2.1 hact₂ hwait₂
    (hle₂ htLtM htLt₂) hE (hStep₂ htLtM htLt₂)
  have hbef : (S.sync.syncModelRV L cid M₀ rv).BeforeWhen P (S.sync.memPhaseAllowRV L cid M₀ rv) c₁ w₂ := by
    rcases Nat.eq_or_lt_of_le hmidLe with heq | hlt
    · subst heq
      exact hb₁.trans hb₂
    · exact (hb₁.trans (SyncModel.BeforeWhen.of_prog hlt (SyncModel.act_lt hactM₂))).trans hb₂
  exact ⟨c₁, w₂, hdone₁, ⟨tag₂, hev₂, htag₂⟩, hbef, fun ha₁ ha₂ => hfence ha₁ ha₂ htLt₁ hev₁⟩

/-- Proof-tracked pairwise shared-memory DRF obligation at a fixed CTA `(L, cid, M₀, rv)` and certified plan `P`. -/
def TrackedPairSafeWithPlanRV (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv)) (i j : Nat) : Prop :=
  match S.sharedAccesses[i]?, S.sharedAccesses[j]? with
  | some a₁, some a₂ =>
    (a₁.write = true ∨ a₂.write = true) →
    ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
      S.ActiveSharedOccRV L cid M₀ rv a₁ t₁ p₁ iters₁ →
      S.ActiveSharedOccRV L cid M₀ rv a₂ t₂ p₂ iters₂ →
      (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
      S.SyncHbOrderedWithPlanRV L cid M₀ rv P a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
      ∀ addr₁ addr₂,
        DlfSummary.evalIntExt S.sync.carriedFolds S.sync.hasIntReduce (rvAccessValEnv rv L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
        DlfSummary.evalIntExt S.sync.carriedFolds S.sync.hasIntReduce (rvAccessValEnv rv L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
        (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
         BenignSharedOverlap M₀ (rvAccessValEnv rv L cid t₁ p₁ iters₁) a₁ addr₁
           (rvAccessValEnv rv L cid t₂ p₂ iters₂) a₂ addr₂)
  | _, _ => True

theorem trackedPairSafeWithPlanRV_symm {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv)} {i j : Nat}
    (h : S.TrackedPairSafeWithPlanRV L cid M₀ rv P i j) :
    S.TrackedPairSafeWithPlanRV L cid M₀ rv P j i := by
  unfold TrackedPairSafeWithPlanRV at h ⊢
  cases ha₁ : S.sharedAccesses[i]? <;> cases ha₂ : S.sharedAccesses[j]?
  · trivial
  · trivial
  · trivial
  · rw [ha₁, ha₂] at h
    intro hw t₂ p₂ it₂ t₁ p₁ it₁ hocc₂ hocc₁ hne
    rcases h hw.symm t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne.symm with hord | hdisj
    · exact Or.inl hord.symm
    · right
      intro addr₂ addr₁ hev₂ hev₁
      rcases hdisj addr₁ addr₂ hev₁ hev₂ with hd | hb
      · exact Or.inl (disjointMod_symm hd)
      · exact Or.inr hb.symm

/-- Proof-tracked intra-CTA shared-memory DRF across all pairs `(i, j)` under plan `P`. -/
def TrackedSharedDRFWithPlanRV (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv)) : Prop :=
  ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length,
    S.TrackedPairSafeWithPlanRV L cid M₀ rv P i j

theorem trackedSharedDRFWithPlanRV_of_upper {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv)}
    (h : ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      S.TrackedPairSafeWithPlanRV L cid M₀ rv P i j) :
    S.TrackedSharedDRFWithPlanRV L cid M₀ rv P := by
  intro i hi j hj
  by_cases hij : i ≤ j
  · exact h i hi j hj hij
  · exact trackedPairSafeWithPlanRV_symm (h j hj i hi (by omega))

/-- Global-memory `OneWriter` freedom under `RunVal` `rv` and `SafeRV`. -/
def GlobalOneWriterUnderRV (S : DrfSummary) (ms : MemSpec 𝕜)
    (SafeRV : Launch 𝕜 → Mem 𝕜 → (sz : ms.Sizes) → ms.In sz → RunVal 𝕜 → Prop) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (i : ms.In sz) (rv : RunVal 𝕜),
    SafeRV L M₀ sz i rv →
    S.structuralView.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
    (LoweredSpec.of (ms.spec sz) ms.params ms.binding L).pre s i M₀ →
    S.structuralView.CutValSatisfiesRV L M₀ rv →
    S.structuralView.WritesPlacedRV ms L M₀ sz s i rv →
    ∀ w₁ ∈ S.globalWrites, S.structuralView.OneWriterWithRV ms L M₀ sz s i rv w₁

/-- **Master Proof-Tracked `RunVal` Kernel DRF & DRF-SC Contract**:
1. Exact PTX model `M := S.sync.syncModelRV L cid M₀ rv` is deadlock-free & terminating (`AllCtasDeadlockFreeRV`);
2. Global writes satisfy `GlobalOneWriterUnderRV`;
3. For every valid CTA & `rv`, there exists a single certified `SyncPlan P` for `M` such that:
   - `(M, P)` satisfies all six `SyncModel` conditions (`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`, `WellNumberedHB`),
   - every shared-memory access pair is ordered in `M.Before P` or byte-disjoint (`TrackedSharedDRFWithPlanRV`), and
   - every valid PTX weak-memory execution graph embedding `(M, P)` admits a deterministic `IsSCTrace`
     (`PTXGraph.spokernel_ptx_drf_sc_end_to_end`). -/
def TrackedDRFUnderRV (S : DrfSummary) (ms : MemSpec 𝕜)
    (params : List Param) (binding : Binding)
    (SafeRV : Launch 𝕜 → Mem 𝕜 → (sz : ms.Sizes) → ms.In sz → RunVal 𝕜 → Prop) : Prop :=
  S.sync.AllCtasDeadlockFreeRV ms params binding SafeRV ∧
  S.GlobalOneWriterUnderRV ms SafeRV ∧
  (∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (i : ms.In sz) (rv : RunVal 𝕜) (cid : Dim3),
    SafeRV L M₀ sz i rv →
    S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
    (LoweredSpec.of (ms.spec sz) params binding L).pre s i M₀ →
    S.sync.CutValSatisfiesRV L M₀ rv →
    cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
    let M := S.sync.syncModelRV L cid M₀ rv
    ∃ P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv),
      M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumberedHB P ∧
      S.TrackedSharedDRFWithPlanRV L cid M₀ rv P ∧
      (∀ {Ev Val : Type} [Fintype Ev] [DecidableEq Ev] (G : PTXGraph Ev Val),
        G.PTXValid →
        G.SyncModelEmbed M P →
        G.SpoKernelDRFCond →
        (∃ tr : List Ev, G.IsSCTrace tr ∧
          ∀ tr' : List Ev, G.IsSCTrace tr' → ∀ b : ByteAddr, G.execTrace tr' b = G.execTrace tr b) ∧
        (∀ (r : Ev) (b : ByteAddr), G.isRead r → G.touches r b →
          ((∀ w, G.isWrite w → G.touches w b → ¬ G.baseCausality w r) ∧
            G.rf b none r ∧ G.valR r b = G.initMem b) ∨
          (∃ w : Ev, G.IsLastWriteBefore b w r ∧ G.rf b (some w) r ∧ G.valR r b = G.valW w b))))

theorem trackedDRFUnderRV_of_parts {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding}
    {SafeRV : Launch 𝕜 → Mem 𝕜 → (sz : ms.Sizes) → ms.In sz → RunVal 𝕜 → Prop}
    (hcta : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (i : ms.In sz) (rv : RunVal 𝕜) (cid : Dim3),
      SafeRV L M₀ sz i rv →
      S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) params binding L).pre s i M₀ →
      S.sync.CutValSatisfiesRV L M₀ rv →
      cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
      let M := S.sync.syncModelRV L cid M₀ rv
      ∃ P : SyncPlan (S.sync.numSyncThreadsRV L cid M₀ rv),
        M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P ∧
        S.TrackedSharedDRFWithPlanRV L cid M₀ rv P)
    (hgl : S.GlobalOneWriterUnderRV ms SafeRV) :
    S.TrackedDRFUnderRV ms params binding SafeRV := by
  refine ⟨?_, hgl, ?_⟩
  · apply DlfSummary.allCtasDeadlockFreeRV_of_conditions
    intro L M₀ sz s i rv cid hSafe hL hM hSpec hpre hcuts hcid
    obtain ⟨P, hE, hN, hG1, hG2, hO, hW, _⟩ := hcta L M₀ sz s i rv cid hSafe hL hM hSpec hpre hcuts hcid
    exact ⟨P, hE, hN, hG1, hG2, hO, hW⟩
  · intro L M₀ sz s i rv cid hSafe hL hM hSpec hpre hcuts hcid
    obtain ⟨P, hE, hN, hG1, hG2, hO, hW, hsh⟩ := hcta L M₀ sz s i rv cid hSafe hL hM hSpec hpre hcuts hcid
    exact ⟨P, hE, hN, hG1, hG2, hO, hW.toHB, hsh,
      fun G hv E hsk => G.spokernel_ptx_drf_sc_end_to_end hv E hO hsk⟩

end DrfSummary

/-! ## 2. Used-Object `SyncModel` 6-Condition Transport -/

theorem syncModel_conditions_transport_used {T₁ T₂ : Nat}
    {M₁ : SyncModel T₁} {P₁ : SyncPlan T₁}
    {M₂ : SyncModel T₂} {P₂ : SyncPlan T₂}
    (hT : T₁ = T₂)
    (hprog : ∀ (t : Fin T₁), M₁.prog t = M₂.prog ⟨t.1, hT ▸ t.2⟩)
    (hnum : ∀ (t : Fin T₁) (i : Nat), P₁.num (t, i) = P₂.num (⟨t.1, hT ▸ t.2⟩, i))
    (hph : ∀ o, P₁.phases o = P₂.phases o)
    (hneed_pos : ∀ o J, 0 < M₁.need o J)
    (hneed_eq : ∀ o J, (∃ e, M₂.contribObj? e = some o) ∨ J < P₂.phases o → M₁.need o J = M₂.need o J)
    (hcond : M₂.Exact P₂ ∧ M₂.Enough P₂ ∧ M₂.NoEarlyArrival P₂ ∧
             M₂.NoLapping P₂ ∧ M₂.NoCircularWait P₂ ∧ M₂.WellNumbered P₂) :
    M₁.Exact P₁ ∧ M₁.Enough P₁ ∧ M₁.NoEarlyArrival P₁ ∧
    M₁.NoLapping P₁ ∧ M₁.NoCircularWait P₁ ∧ M₁.WellNumbered P₁ := by
  subst hT
  have hprogEq : M₁.prog = M₂.prog := funext hprog
  have hPEq : P₁ = P₂ := by
    cases P₁; cases P₂; congr 1
    · funext ⟨t, i⟩; exact hnum t i
    · funext o; exact hph o
  subst hPEq
  have hevEq : M₁.events = M₂.events := by simp [SyncModel.events, hprogEq]
  have hactEq : ∀ t i, M₁.act t i = M₂.act t i := fun t i => by simp [SyncModel.act, hprogEq]
  have hactAtEq : ∀ e, M₁.actAt e = M₂.actAt e := fun e => by simp [SyncModel.actAt, hactEq]
  have hcontribEq : ∀ e, M₁.contribObj? e = M₂.contribObj? e := fun e => by simp [SyncModel.contribObj?, hactAtEq]
  have hwaitEq : ∀ e, M₁.waitObj? e = M₂.waitObj? e := fun e => by simp [SyncModel.waitObj?, hactAtEq]
  have hamtEq : ∀ e, M₁.amount e = M₂.amount e := fun e => by simp [SyncModel.amount, hactAtEq]
  have hedgeEq : M₁.Edge P₁ = M₂.Edge P₁ := by
    funext a b; apply propext; constructor
    · intro h; cases h with
      | prog hlt => exact .prog (by rwa [hprogEq] at hlt)
      | phase hc hw hnm => exact .phase (by rwa [hcontribEq] at hc) (by rwa [hwaitEq] at hw) hnm
    · intro h; cases h with
      | prog hlt => exact .prog (by rwa [← hprogEq] at hlt)
      | phase hc hw hnm => exact .phase (by rwa [← hcontribEq] at hc) (by rwa [← hwaitEq] at hw) hnm
  have hbefEq : M₁.Before P₁ = M₂.Before P₁ := by
    funext x y; simp [SyncModel.Before, SyncModel.Axioms, hedgeEq]
  obtain ⟨hE, hN, hG1, hG2, hO, hW⟩ := hcond
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hneed_pos, ?_, ?_, ?_⟩
    · intro o e hc
      rw [hamtEq]
      exact hE.contrib o e (by rwa [← hcontribEq])
    · intro o J hJ
      rw [hevEq, hneed_eq o J (Or.inr hJ)]
      simpa [hcontribEq, hamtEq] using hE.sum o J hJ
    · intro o
      by_cases hex : ∃ e, M₂.contribObj? e = some o
      · rw [hevEq, hneed_eq o (P₁.phases o) (Or.inl hex)]
        simpa [hcontribEq, hamtEq] using hE.rest o
      · have hzero : ∑ e ∈ M₁.events.filter (fun e => M₁.contribObj? e = some o ∧ P₁.num e = P₁.phases o),
            M₁.amount e = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          have hc := (Finset.mem_filter.mp he).2.1
          rw [hcontribEq] at hc
          exact absurd ⟨e, hc⟩ hex
        rw [hzero]; exact hneed_pos o (P₁.phases o)
  · intro o e hw; exact hN o e (by rwa [← hwaitEq])
  · intro o x y hx hy hxy
    rw [hbefEq]
    exact hG1 o x y (by rwa [← hcontribEq]) (by rwa [← hcontribEq]) hxy
  · intro o w hw hph'
    obtain ⟨y, hyc, hyn, hyb⟩ := hG2 o w (by rwa [← hwaitEq]) hph'
    exact ⟨y, by rwa [hcontribEq], hyn, by rwa [hbefEq]⟩
  · obtain ⟨rk, hrk⟩ := hO
    exact ⟨rk, fun a b he => hrk a b (by rwa [← hedgeEq])⟩
  · refine ⟨?_, ?_⟩
    · intro t i o p ha
      obtain ⟨hpar, hprev⟩ := hW.parity t i o p (by rwa [← hactEq])
      refine ⟨hpar, hprev.imp id ?_⟩
      rintro ⟨i', hi', p', hact', hle'⟩
      exact ⟨i', hi', p', by rwa [hactEq], hle'⟩
    · intro t i o ha
      obtain ⟨a, hi, ha', hn⟩ := hW.round t i o (by rwa [← hactEq])
      exact ⟨a, hi, by rwa [hactEq], hn⟩

/-- Transport all six `SyncModel` conditions across identical `.prog` and used-object `.need`,
automatically constructing the transported exact `SyncPlan` `P₁` from `P₂`. -/
theorem syncModel_conditions_transport_prog {T₁ T₂ : Nat}
    {M₁ : SyncModel T₁} {M₂ : SyncModel T₂} {P₂ : SyncPlan T₂}
    (hT : T₁ = T₂)
    (hprog : ∀ (t : Fin T₁), M₁.prog t = M₂.prog ⟨t.1, hT ▸ t.2⟩)
    (hneed_pos : ∀ o J, 0 < M₁.need o J)
    (hneed_eq : ∀ o J, (∃ e, M₂.contribObj? e = some o) ∨ J < P₂.phases o → M₁.need o J = M₂.need o J)
    (hcond : M₂.Exact P₂ ∧ M₂.Enough P₂ ∧ M₂.NoEarlyArrival P₂ ∧
             M₂.NoLapping P₂ ∧ M₂.NoCircularWait P₂ ∧ M₂.WellNumbered P₂) :
    let P₁ : SyncPlan T₁ := { num := fun e => P₂.num (⟨e.1.1, hT ▸ e.1.2⟩, e.2), phases := P₂.phases }
    M₁.Exact P₁ ∧ M₁.Enough P₁ ∧ M₁.NoEarlyArrival P₁ ∧
    M₁.NoLapping P₁ ∧ M₁.NoCircularWait P₁ ∧ M₁.WellNumbered P₁ :=
  syncModel_conditions_transport_used hT hprog (fun _ _ => rfl) (fun _ => rfl) hneed_pos hneed_eq hcond

end RunValDlfDrf

end PtxSem.Symbolic.Reconstruct.DlfDrf
