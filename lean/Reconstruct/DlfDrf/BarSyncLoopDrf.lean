import Reconstruct.DlfDrf.ProofTrack
import Reconstruct.DlfDrf.TrackedDrf

/-!
# General `ProofCore` Replay for Structured `bar.sync 0` + `cp.async` Loop Pipelines

100% general, zero-SMT, zero-specialization proof-tracking DRF replay for CTA-wide
`bar.sync 0` + per-thread `cp.async` (`cpIssue`/`cpWait`) kernels with structured loops:

1. **Placed barrier-loop skeleton (`Bar0SkelItemP`, `extractBar0SkelPlaced`)**:
   Mirroring `ProofTrack.extractBar0Skel`, extracts top-level `bar.sync 0` sites and
   depth-0 loops containing CTA-uniform `bar.sync 0` sequences, computing exact CTA-uniform
   round numbers `skelRounds` / `barListRounds` for every top-level and in-loop barrier.
2. **Genuine `SyncModel.Before` HB edges**:
   Every happens-before rule (`skelTopBar`, `cpSkelTopBar`, `beforeToLoopBar`,
   `cpTopToLoopBar`, `loopToAfterBar`, `cpLoopToAfterBar`, `sameLoop`) discharges
   `DrfSummary.SyncBefore` directly inside `S.sync.syncModel` via `syncBefore_of_tagged_one_hop`,
   `syncBefore_of_tagged_two_hops`, or `syncBefore_of_progOrder`.
3. **General multi-part address disjointness (`checkPrecompDisjMode`)**:
   Supports all-pair (`mode = 0`), distinct-`(t, part)` (`mode = 1`), distinct-`tid` across
   arbitrary `parts₁, parts₂ ≥ 1` (`mode = 2`), and modular separation (`mode ≥ 3`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend Relation
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

section BarSyncLoopDrfCore
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Placed Barrier-Loop Skeleton & Round-Counting Extraction -/

/-- Placed CTA-uniform `bar.sync 0` skeleton item (top-level barrier or depth-0 loop). -/
inductive Bar0SkelItemP where
  | bar (place : Nat) (guard : SymTerm)
  | loop (place : Nat) (guard trips : SymTerm) (bodyBars : List (Nat × SymTerm)) (body : List SyncItemSummary)
  deriving Repr

/-- Extract placed CTA-uniform `bar.sync 0` sequence inside a depth-0 loop body. -/
def extractLoopBar0Placed (ntid : Nat) : List SyncItemSummary → Option (List (Nat × SymTerm))
  | [] => some []
  | .op _ place g (.barSync 0 cnt?) _ :: rest =>
    if isUniformTerm g && cnt?.all (· == ntid) then
      (extractLoopBar0Placed ntid rest).map ((place, g) :: ·)
    else none
  | .op _ _ _ (.warpCollective _ _) _ :: rest
  | .op _ _ _ (.cpIssue _ _) _ :: rest
  | .op _ _ _ (.cpWait _) _ :: rest =>
    extractLoopBar0Placed ntid rest
  | .loop _ _ _ _ _ _ body :: rest =>
    if itemsNoSymOp body then extractLoopBar0Placed ntid rest else none
  | _ :: _ => none

/-- Extract placed top-level CTA-uniform `bar.sync 0` + depth-0 sync-loop skeleton. -/
def extractBar0SkelPlaced (ntid : Nat) : List SyncItemSummary → Option (List Bar0SkelItemP)
  | [] => some []
  | .op _ place g (.barSync 0 cnt?) _ :: rest =>
    if isUniformTerm g && cnt?.all (· == ntid) then
      (extractBar0SkelPlaced ntid rest).map (.bar place g :: ·)
    else none
  | .op _ _ _ (.warpCollective _ _) _ :: rest
  | .op _ _ _ (.cpIssue _ _) _ :: rest
  | .op _ _ _ (.cpWait _) _ :: rest =>
    extractBar0SkelPlaced ntid rest
  | .loop d _ place lg trips _ body :: rest =>
    if itemsNoSymOp body then
      extractBar0SkelPlaced ntid rest
    else if d == 0 then
      match extractLoopBar0Placed ntid body with
      | none => none
      | some bBars =>
        if isUniformTerm lg && isUniformTerm trips then
          (extractBar0SkelPlaced ntid rest).map (.loop place lg trips bBars body :: ·)
        else none
    else none
  | _ :: _ => none

def barListGuardsEq (b₁ b₂ : List (Nat × SymTerm)) : Bool :=
  b₁.length == b₂.length && (b₁.zip b₂).all (fun (x, y) => symTermEq x.2 y.2)

/-- Structural equality of two `Bar0SkelItemP` items ignoring places and bodies (comparing only
CTA-uniform guards and loop trip counts for round-count equivalence across groups). -/
def bar0SkelItemSameRounds : Bar0SkelItemP → Bar0SkelItemP → Bool
  | .bar _ g₁, .bar _ g₂ => symTermEq g₁ g₂
  | .loop _ lg₁ tr₁ b₁ _, .loop _ lg₂ tr₂ b₂ _ =>
    symTermEq lg₁ lg₂ && symTermEq tr₁ tr₂ && barListGuardsEq b₁ b₂
  | _, _ => false

def bar0SkelPrefixSameRounds (k : Nat) (sk₁ sk₂ : List Bar0SkelItemP) : Bool :=
  let p₁ := sk₁.take k
  let p₂ := sk₂.take k
  p₁.length == p₂.length && (p₁.zip p₂).all (fun (x, y) => bar0SkelItemSameRounds x y)

/-- Exact CTA-uniform round count contributed by a list of placed `(place, guard)` barriers. -/
def barListRounds (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (bars : List (Nat × SymTerm)) : Nat :=
  (bars.filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length

/-- Exact CTA-uniform round count contributed by one `Bar0SkelItemP`. -/
def skelItemRounds (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) : Bar0SkelItemP → Nat
  | .bar _ g =>
    if evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1 then 1 else 0
  | .loop _ lg trips bBars _ =>
    if evalInt (cutThreadEnv cuts L cid 0) M₀ lg == some 1 then
      ((evalInt (cutThreadEnv cuts L cid 0) M₀ trips).getD (0 : ℤ)).toNat *
        barListRounds cuts L cid M₀ bBars
    else 0

/-- Total CTA-uniform round count contributed by a prefix of `Bar0SkelItemP`. -/
def skelRounds (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (sk : List Bar0SkelItemP) : Nat :=
  (sk.map (skelItemRounds cuts L cid M₀)).sum

private theorem barListRounds_eq_of_guardsEq {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} :
    ∀ {b₁ b₂ : List (Nat × SymTerm)}, barListGuardsEq b₁ b₂ = true →
      barListRounds cuts L cid M₀ b₁ = barListRounds cuts L cid M₀ b₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [barListGuardsEq] at h
  | _ :: _, [], h => by simp [barListGuardsEq] at h
  | (_, g₁) :: t₁, (_, g₂) :: t₂, h => by
    simp only [barListGuardsEq, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hg : g₁ = g₂ := (symTermEq_iff _ _).mp h.2.1
    subst hg
    have ih := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
      (b₁ := t₁) (b₂ := t₂) (by simp [barListGuardsEq, h.1, h.2.2])
    simp only [barListRounds, List.filter_cons] at ih ⊢
    by_cases h1 : (evalInt (cutThreadEnv cuts L cid 0) M₀ g₁ == some 1) = true
    · simp [h1, ih]
    · simp [Bool.eq_false_iff.mpr h1, ih]

private theorem barListGuardsEq_take {k : Nat} :
    ∀ {b₁ b₂ : List (Nat × SymTerm)}, barListGuardsEq b₁ b₂ = true →
      barListGuardsEq (b₁.take k) (b₂.take k) = true
  | [], [], _ => by simp [barListGuardsEq]
  | [], _ :: _, h => by simp [barListGuardsEq] at h
  | _ :: _, [], h => by simp [barListGuardsEq] at h
  | x :: t₁, y :: t₂, h => by
    cases k with
    | zero => simp [barListGuardsEq]
    | succ k' =>
      simp only [barListGuardsEq, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      have ih := barListGuardsEq_take (k := k') (b₁ := t₁) (b₂ := t₂) (by simp [barListGuardsEq, h.1, h.2.2])
      simp only [barListGuardsEq, List.take_succ_cons, List.length_cons, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, beq_iff_eq] at ih ⊢
      exact ⟨congrArg Nat.succ ih.1, h.2.1, ih.2⟩

private theorem skelItemRounds_eq_of_same {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {x y : Bar0SkelItemP} (h : bar0SkelItemSameRounds x y = true) :
    skelItemRounds cuts L cid M₀ x = skelItemRounds cuts L cid M₀ y := by
  cases x <;> cases y <;> try cases h
  · simp only [bar0SkelItemSameRounds] at h
    have hg := (symTermEq_iff _ _).mp h
    simp [skelItemRounds, hg]
  · simp only [bar0SkelItemSameRounds, Bool.and_eq_true] at h
    have hlg := (symTermEq_iff _ _).mp h.1.1
    have htr := (symTermEq_iff _ _).mp h.1.2
    simp [skelItemRounds, hlg, htr, barListRounds_eq_of_guardsEq h.2]

private theorem skelRounds_take_eq {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {k : Nat} {sk₁ sk₂ : List Bar0SkelItemP}
    (h : bar0SkelPrefixSameRounds k sk₁ sk₂ = true) :
    skelRounds cuts L cid M₀ (sk₁.take k) = skelRounds cuts L cid M₀ (sk₂.take k) := by
  unfold bar0SkelPrefixSameRounds at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have go : ∀ (xs ys : List Bar0SkelItemP), xs.length = ys.length →
      (xs.zip ys).all (fun (x, y) => bar0SkelItemSameRounds x y) = true →
      skelRounds cuts L cid M₀ xs = skelRounds cuts L cid M₀ ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
    | cons x xt ih =>
      intro ys hl hall
      cases ys with
      | nil => simp at hl
      | cons y yt =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
        simp only [skelRounds, List.map_cons, List.sum_cons]
        rw [skelItemRounds_eq_of_same hall.1]
        congr 1
        exact ih yt hl hall.2
  exact go (sk₁.take k) (sk₂.take k) h.1 h.2

private theorem barListRounds_take_lt {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} :
    ∀ {bars : List (Nat × SymTerm)} {bIdx bp : Nat} {gb : SymTerm},
      bars[bIdx]? = some (bp, gb) →
      evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
      barListRounds cuts L cid M₀ (bars.take bIdx) < barListRounds cuts L cid M₀ bars
  | [], _, _, _, h, _ => by simp at h
  | (_, _) :: _, 0, _, _, h, hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [barListRounds, List.filter_cons, hg]
  | (_, _) :: _, bIdx + 1, _, _, h, hg => by
    simp only [List.getElem?_cons_succ] at h
    have ih := barListRounds_take_lt (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) h hg
    simp only [barListRounds, List.take_succ_cons, List.filter_cons] at ih ⊢
    split_ifs <;> simp <;> omega

private theorem barListRounds_take_mono {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    (bars : List (Nat × SymTerm)) {i j : Nat} (hij : i ≤ j) :
    barListRounds cuts L cid M₀ (bars.take i) ≤ barListRounds cuts L cid M₀ (bars.take j) := by
  induction bars generalizing i j with
  | nil => simp [barListRounds]
  | cons x rest ih =>
    cases i with
    | zero => simp [barListRounds]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have h' := ih (by omega : i' ≤ j')
        simp only [barListRounds, List.take_succ_cons, List.filter_cons] at h' ⊢
        split_ifs <;> simp <;> omega

private theorem evalInt_uniform_iter_thread {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t₁ t₂ : Nat} {it : List (Nat × Nat)} {e : SymTerm} (h : isUniformTerm e = true) :
    evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) it) M₀ e =
      evalInt (cutThreadEnv cuts L cid t₂) M₀ e := by
  unfold evalInt
  rw [evalVal_isUniformTerm (env₂ := cutThreadEnv cuts L cid t₂) (fun v htid hsreg hiter _ => by
    cases v with
    | tid => exact absurd rfl htid
    | iter d => exact absurd rfl (hiter d)
    | sreg s =>
      cases hs : isUniformSReg s with
      | false => exact absurd rfl (hsreg s hs)
      | true =>
        simp only [iterListEnv, cutThreadEnv, withCutVal]
        cases s <;> simp [isUniformSReg, threadEnv] at hs ⊢ <;> rfl
    | _ => rfl) h]

private theorem extractLoopBar0Placed_uniform {ntid : Nat} :
    ∀ {body : List SyncItemSummary} {bBars : List (Nat × SymTerm)},
      extractLoopBar0Placed ntid body = some bBars →
      ∀ x ∈ bBars, isUniformTerm x.2 = true := by
  intro body
  induction body with
  | nil => intro bBars h _ hx; simp [extractLoopBar0Placed] at h; subst h; cases hx
  | cons item rest ih =>
    intro bBars h x hx
    cases item with
    | op _ _ g op _ =>
      cases op with
      | barSync id _ =>
        cases id with
        | zero =>
          simp only [extractLoopBar0Placed] at h; split_ifs at h with hc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨bRest, hbRest, rfl⟩ := h
          simp only [Bool.and_eq_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hc.1
          · exact ih hbRest x hx'
        | succ _ => simp [extractLoopBar0Placed] at h
      | warpCollective _ _ | cpIssue _ _ | cpWait _ => exact ih h x hx
      | _ => simp [extractLoopBar0Placed] at h
    | loop _ _ _ _ _ _ bd =>
      simp only [extractLoopBar0Placed] at h; split_ifs at h
      exact ih h x hx

private theorem extractBar0SkelPlaced_props {ntid : Nat} :
    ∀ {items : List SyncItemSummary} {skel : List Bar0SkelItemP},
      extractBar0SkelPlaced ntid items = some skel →
      (∀ bp gb, Bar0SkelItemP.bar bp gb ∈ skel → isUniformTerm gb = true) ∧
      (∀ lp lg tr bBars body, Bar0SkelItemP.loop lp lg tr bBars body ∈ skel →
        isUniformTerm lg = true ∧ isUniformTerm tr = true ∧
        (∀ x ∈ bBars, isUniformTerm x.2 = true) ∧
        (∃ lsite th, SyncItemSummary.loop 0 lsite lp lg tr th body ∈ items)) := by
  intro items
  induction items with
  | nil =>
    intro skel h; simp [extractBar0SkelPlaced] at h; subst h
    exact ⟨fun _ _ hm => (by cases hm), fun _ _ _ _ _ hm => (by cases hm)⟩
  | cons item rest ih =>
    intro skel h
    cases item with
    | op _ place g op _ =>
      cases op with
      | barSync id _ =>
        cases id with
        | zero =>
          simp only [extractBar0SkelPlaced] at h; split_ifs at h with hc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨skRest, hskRest, rfl⟩ := h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨ihB, ihL⟩ := ih hskRest
          refine ⟨fun bp gb hm => ?_, fun lp lg tr bBars bd hm => ?_⟩
          · rcases List.mem_cons.mp hm with heq | hm'
            · injection heq with _ hg; subst hg; exact hc.1
            · exact ihB bp gb hm'
          · rcases List.mem_cons.mp hm with heq | hm'
            · cases heq
            · obtain ⟨h1, h2, h3, s, th, hmem⟩ := ihL lp lg tr bBars bd hm'
              exact ⟨h1, h2, h3, s, th, List.mem_cons_of_mem _ hmem⟩
        | succ _ => simp [extractBar0SkelPlaced] at h
      | warpCollective _ _ | cpIssue _ _ | cpWait _ =>
        obtain ⟨ihB, ihL⟩ := ih h
        exact ⟨ihB, fun lp lg tr bBars bd hm => by
          obtain ⟨h1, h2, h3, s, th, hmem⟩ := ihL lp lg tr bBars bd hm
          exact ⟨h1, h2, h3, s, th, List.mem_cons_of_mem _ hmem⟩⟩
      | _ => simp [extractBar0SkelPlaced] at h
    | loop d lsite lp lg tr th bd =>
      simp only [extractBar0SkelPlaced] at h
      by_cases hnb : itemsNoSymOp bd = true
      · simp only [hnb, ↓reduceIte] at h
        obtain ⟨ihB, ihL⟩ := ih h
        exact ⟨ihB, fun lp' lg' tr' bBars' bd' hm => by
          obtain ⟨h1, h2, h3, s, th', hmem⟩ := ihL lp' lg' tr' bBars' bd' hm
          exact ⟨h1, h2, h3, s, th', List.mem_cons_of_mem _ hmem⟩⟩
      · simp only [Bool.eq_false_iff.mpr hnb, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hd0 : d = 0
        · subst hd0; simp only [beq_self_eq_true, ↓reduceIte] at h
          cases hb : extractLoopBar0Placed ntid bd with
          | none => rw [hb] at h; cases h
          | some bBars =>
            rw [hb] at h; dsimp only at h
            by_cases hlt : (isUniformTerm lg && isUniformTerm tr) = true
            · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at h
              obtain ⟨skRest, hskRest, rfl⟩ := h
              simp only [Bool.and_eq_true] at hlt
              obtain ⟨ihB, ihL⟩ := ih hskRest
              refine ⟨fun bp gb hm => ?_, fun lp' lg' tr' bBars' bd' hm => ?_⟩
              · rcases List.mem_cons.mp hm with heq | hm'
                · cases heq
                · exact ihB bp gb hm'
              · rcases List.mem_cons.mp hm with heq | hm'
                · injection heq with h1 h2 h3 h4 h5
                  subst h1; subst h2; subst h3; subst h4; subst h5
                  exact ⟨hlt.1, hlt.2, extractLoopBar0Placed_uniform hb, lsite, th, List.mem_cons_self ..⟩
                · obtain ⟨h1, h2, h3, s, th', hmem⟩ := ihL lp' lg' tr' bBars' bd' hm'
                  exact ⟨h1, h2, h3, s, th', List.mem_cons_of_mem _ hmem⟩
            · simp [Bool.eq_false_iff.mpr hlt] at h
        · simp [beq_false_of_ne hd0] at h

/-- Step function of `DlfSummary.numberRawActsTagged`. -/
abbrev numRawStep (st : List (SyncActTag × SyncAct × ℤ) × List (Nat × Nat))
    (x : SyncActTag × SyncAct × ℤ × Bool) :
    List (SyncActTag × SyncAct × ℤ) × List (Nat × Nat) :=
  let (a, c) := st
  let (tg, ac, fn, isSym) := x
  if !isSym then (a ++ [(tg, ac, fn)], c)
  else match ac with
    | .contrib o amt =>
      let r := (c.lookup o).getD 0
      let c' := (o, r + 1) :: c.filter (·.1 != o)
      (a ++ [(tg, .contrib o amt, (r : ℤ)), (tg, .waitRound o, (r : ℤ))], c')
    | _ => (a, c)

private theorem numRawStep_foldl_append
    (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)) :
    ∃ tail, (raw.foldl numRawStep (acc, cnts)).1 = acc ++ tail :=
  numberRawActsTagged_foldl_append raw acc cnts

private theorem numRawStep_foldl_noSym
    (xs : List (SyncActTag × SyncAct × ℤ × Bool))
    (hns : ∀ x ∈ xs, x.2.2.2 = false)
    (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)) :
    xs.foldl numRawStep (acc, cnts) = (acc ++ xs.map (fun x => (x.1, x.2.1, x.2.2.1)), cnts) :=
  numberRawActsTagged_foldl_noSym xs hns acc cnts

private theorem numberRawActsTagged_step_len
    (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)) :
    (raw.foldl numRawStep (acc, cnts)).1.length ≥ acc.length := by
  obtain ⟨tail, ht⟩ := numRawStep_foldl_append raw acc cnts
  rw [ht]; simp

private theorem evalItemsTagged_loopBar0_foldl
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid : Nat}
    (pathPfx : List Nat) (iters : List (Nat × Nat)) :
    ∀ {body : List SyncItemSummary} {bBars : List (Nat × SymTerm)},
      extractLoopBar0Placed ntid body = some bBars →
      ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
        let raw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters body).1
        let res := raw.foldl numRawStep (acc, cnts)
        (res.2.lookup (barObjId 0)).getD 0 =
          (cnts.lookup (barObjId 0)).getD 0 + barListRounds cuts L cid M₀ bBars ∧
        (∀ (bIdx bp : Nat) (gb : SymTerm), bBars[bIdx]? = some (bp, gb) →
          evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
          let r := (cnts.lookup (barObjId 0)).getD 0 + barListRounds cuts L cid M₀ (bBars.take bIdx)
          ∃ idx ≥ acc.length,
            res.1[idx]? = some ({ issuerTid := t, path := pathPfx ++ [bp], iters, isCopy := false },
              .contrib (barObjId 0) 1, (r : ℤ)) ∧
            res.1[idx + 1]? = some ({ issuerTid := t, path := pathPfx ++ [bp], iters, isCopy := false },
              .waitRound (barObjId 0), (r : ℤ))) := by
  intro body
  induction body with
  | nil =>
    intro bBars hb acc cnts
    simp only [extractLoopBar0Placed, Option.some.injEq] at hb; subst hb
    exact ⟨by simp [DlfSummary.evalItemsTagged, barListRounds], fun _ _ _ h => by simp at h⟩
  | cons item rest ih =>
    intro bBars hb acc cnts
    cases item with
    | op site place g op num =>
      cases op with
      | barSync id cnt? =>
        cases id with
        | zero =>
          simp only [extractLoopBar0Placed] at hb; split_ifs at hb with hc
          simp only [Option.map_eq_some_iff] at hb
          obtain ⟨bRest, hbRest, rfl⟩ := hb
          simp only [Bool.and_eq_true] at hc
          have hgdEq := evalInt_uniform_iter_thread (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
            (t₁ := t) (t₂ := 0) (it := iters) hc.1
          by_cases hgd0 : evalInt (cutThreadEnv cuts L cid 0) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false := by
              rw [hgdEq]; simp [hgd0]
            let r0 := (cnts.lookup (barObjId 0)).getD 0
            let tag0 : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false }
            let acc1 := acc ++ [(tag0, .contrib (barObjId 0) 1, (r0 : ℤ)), (tag0, .waitRound (barObjId 0), (r0 : ℤ))]
            let cnts1 := (barObjId 0, r0 + 1) :: cnts.filter (·.1 != barObjId 0)
            have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
                (.op site place g (.barSync 0 cnt?) num :: rest)).1 =
                (tag0, .contrib (barObjId 0) 1, (0 : ℤ), true) ::
                  (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
              simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hne, tag0]
            obtain ⟨hcntRest, hbarRest⟩ := ih hbRest acc1 cnts1
            have hcnt1 : (cnts1.lookup (barObjId 0)).getD 0 = r0 + 1 := by simp [cnts1]
            constructor
            · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              change (((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
                numRawStep (acc1, cnts1)).2.lookup (barObjId 0)).getD 0 = _
              rw [hcntRest, hcnt1]
              simp only [barListRounds, List.filter_cons, hgd0, beq_self_eq_true, ↓reduceIte, List.length_cons]
              omega
            · intro bIdx bp gb hget hgb
              cases bIdx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
                obtain ⟨rfl, rfl⟩ := hget
                obtain ⟨tail, htail⟩ := numRawStep_foldl_append
                  (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 acc1 cnts1
                refine ⟨acc.length, le_refl _, ?_, ?_⟩
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
                    numRawStep (acc1, cnts1)).1[acc.length]? = _
                  rw [htail]; simp [acc1, List.append_assoc, barListRounds, tag0, r0]
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
                    numRawStep (acc1, cnts1)).1[acc.length + 1]? = _
                  rw [htail]; simp only [acc1, List.append_assoc,
                    List.getElem?_append_right (Nat.le_succ acc.length),
                    show acc.length + 1 - acc.length = 1 by omega]
                  simp [barListRounds, tag0, r0]
              | succ bi' =>
                simp only [List.getElem?_cons_succ] at hget
                obtain ⟨idx, hge, h1, h2⟩ := hbarRest bi' bp gb hget hgb
                have hreq : (cnts1.lookup (barObjId 0)).getD 0 + barListRounds cuts L cid M₀ (bRest.take bi') =
                    r0 + barListRounds cuts L cid M₀ (((place, g) :: bRest).take (bi' + 1)) := by
                  rw [hcnt1]
                  simp only [barListRounds, List.take_succ_cons, List.filter_cons, hgd0,
                    beq_self_eq_true, ↓reduceIte, List.length_cons]
                  omega
                rw [hreq] at h1 h2
                refine ⟨idx, by simp [acc1] at hge; omega, ?_, ?_⟩
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact h1
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact h2
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true := by
              rw [hgdEq]; simp [bne, hgd0]
            have hgd0f : (evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1) = false := beq_false_of_ne hgd0
            have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
                (.op site place g (.barSync 0 cnt?) num :: rest)).1 =
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
              simp [DlfSummary.evalItemsTagged, hne]
            obtain ⟨hcntRest, hbarRest⟩ := ih hbRest acc cnts
            constructor
            · rw [hstep, hcntRest]; simp [barListRounds, List.filter_cons, hgd0f]
            · intro bIdx bp gb hget hgb
              cases bIdx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
                obtain ⟨_, rfl⟩ := hget; exact absurd hgb hgd0
              | succ bi' =>
                simp only [List.getElem?_cons_succ] at hget
                obtain ⟨idx, hge, h1, h2⟩ := hbarRest bi' bp gb hget hgb
                rw [hstep]
                simpa [barListRounds, List.take_succ_cons, List.filter_cons, hgd0f] using ⟨idx, hge, h1, h2⟩
        | succ _ => simp [extractLoopBar0Placed] at hb
      | warpCollective kind mask =>
        simp only [extractLoopBar0Placed] at hb
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            (.op site place g (.warpCollective kind mask) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        rw [hstep]; exact ih hb acc cnts
      | cpIssue sl gr =>
        simp only [extractLoopBar0Placed] at hb
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true
        · have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.op site place g (.cpIssue sl gr) num :: rest)).1 =
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, hgd]
          rw [hstep]; exact ih hb acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let slVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ sl).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := false },
            .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ))]
          obtain ⟨hcntRest, hbarRest⟩ := ih hb acc1 cnts
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.op site place g (.cpIssue sl gr) num :: rest)).1 =
              ({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := false },
                .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ), false) ::
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', slVal]
          rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
          refine ⟨hcntRest, fun bIdx bp gb hget hgb => ?_⟩
          obtain ⟨idx, hge, h1, h2⟩ := hbarRest bIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
      | cpWait gr =>
        simp only [extractLoopBar0Placed] at hb
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true
        · have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.op site place g (.cpWait gr) num :: rest)).1 =
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, hgd]
          rw [hstep]; exact ih hb acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
            .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ))]
          obtain ⟨hcntRest, hbarRest⟩ := ih hb acc1 cnts
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.op site place g (.cpWait gr) num :: rest)).1 =
              ({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
                .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ::
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', grVal]
          rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
          refine ⟨hcntRest, fun bIdx bp gb hget hgb => ?_⟩
          obtain ⟨idx, hge, h1, h2⟩ := hbarRest bIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
      | _ => simp [extractLoopBar0Placed] at hb
    | loop d site place lg trips th inner =>
      simp only [extractLoopBar0Placed] at hb; split_ifs at hb with hnb
      have hnsLoop : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          [.loop d site place lg trips th inner]).1, x.2.2.2 = false := by
        have hok : itemsNoSymOpGo 257 [.loop d site place lg trips th inner] = true := by
          simp [itemsNoSymOpGo]; exact hnb
        exact evalItemsTagged_noSymOp t (cutThreadEnv cuts L cid t) M₀ pathPfx 257 _ iters hok
      have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          (.loop d site place lg trips th inner :: rest)).1 =
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            [.loop d site place lg trips th inner]).1 ++
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
        simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
      let acc1 := acc ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
        [.loop d site place lg trips th inner]).1.map (fun x => (x.1, x.2.1, x.2.2.1))
      obtain ⟨hcntRest, hbarRest⟩ := ih hb acc1 cnts
      dsimp only
      rw [hsplit, List.foldl_append, numRawStep_foldl_noSym _ hnsLoop acc cnts]
      refine ⟨hcntRest, fun bIdx bp gb hget hgb => ?_⟩
      obtain ⟨idx, hge, h1, h2⟩ := hbarRest bIdx bp gb hget hgb
      exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩

/-- Check whether `body` contains `.op _ pWt gWt (.cpWait gr) _` strictly before its `bIdx`-th `bar.sync 0`. -/
def hasBodyCpWaitBeforeBar0 (pWt : Nat) (gWt gr : SymTerm) : Nat → List SyncItemSummary → Bool
  | _, [] => false
  | bIdx, .op _ p g (.cpWait gr') _ :: rest =>
    if p == pWt && symTermEq g gWt && symTermEq gr' gr then true
    else hasBodyCpWaitBeforeBar0 pWt gWt gr bIdx rest
  | 0, .op _ _ _ (.barSync 0 _) _ :: _ => false
  | bIdx + 1, .op _ _ _ (.barSync 0 _) _ :: rest =>
    hasBodyCpWaitBeforeBar0 pWt gWt gr bIdx rest
  | bIdx, _ :: rest => hasBodyCpWaitBeforeBar0 pWt gWt gr bIdx rest

private theorem evalItemsTagged_bodyCpWait_before_bar0
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid pWt : Nat}
    (pathPfx : List Nat) (iters : List (Nat × Nat)) {gWt gr : SymTerm} :
    ∀ {body : List SyncItemSummary} {bBars : List (Nat × SymTerm)} {bIdx bp : Nat} {gb : SymTerm},
      extractLoopBar0Placed ntid body = some bBars →
      hasBodyCpWaitBeforeBar0 pWt gWt gr bIdx body = true →
      bBars[bIdx]? = some (bp, gb) →
      evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gWt = some 1 →
      ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
        let raw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters body).1
        let res := raw.foldl numRawStep (acc, cnts)
        let r := (cnts.lookup (barObjId 0)).getD 0 + barListRounds cuts L cid M₀ (bBars.take bIdx)
        let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr).getD (0 : ℤ)).toNat
        ∃ idxW idxB, acc.length ≤ idxW ∧ idxW < idxB ∧
          res.1[idxW]? = some ({ issuerTid := t, path := pathPfx ++ [pWt], iters, isCopy := false },
            .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ)) ∧
          res.1[idxB]? = some ({ issuerTid := t, path := pathPfx ++ [bp], iters, isCopy := false },
            .contrib (barObjId 0) 1, (r : ℤ)) := by
  intro body
  induction body with
  | nil => intro _ _ _ _ _ h; cases h
  | cons item rest ih =>
    intro bBars bIdx bp gb hb hwb hget hgb hgw acc cnts
    cases item with
    | op site place g op num =>
      cases op with
      | cpWait gr' =>
        simp only [extractLoopBar0Placed] at hb
        simp only [hasBodyCpWaitBeforeBar0] at hwb
        split_ifs at hwb with hmatch
        · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          obtain ⟨⟨hpEq, hgEq⟩, hgrEq⟩ := hmatch
          have hge := (symTermEq_iff _ _).mp hgEq
          have hgre := (symTermEq_iff _ _).mp hgrEq
          subst hpEq; subst hge; subst hgre
          have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false := by
            simp [hgw]
          let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr').getD (0 : ℤ)).toNat
          let wItem : SyncActTag × SyncAct × ℤ :=
            ({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
              .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ))
          let acc1 := acc ++ [wItem]
          obtain ⟨_, hbar⟩ := evalItemsTagged_loopBar0_foldl cuts L cid M₀ (t := t) pathPfx iters hb acc1 cnts
          obtain ⟨idxB, hgeB, hB, _⟩ := hbar bIdx bp gb hget hgb
          obtain ⟨tail, htail⟩ := numRawStep_foldl_append
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 acc1 cnts
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.op site place g (.cpWait gr') num :: rest)).1 =
              ({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
                .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ::
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hne, grVal]
          refine ⟨acc.length, idxB, le_refl _, by simp [acc1] at hgeB; omega, ?_, ?_⟩
          · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
            change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
              numRawStep (acc1, cnts)).1[acc.length]? = _
            rw [htail]; simp [acc1, List.append_assoc, wItem, grVal]
          · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
            exact hB
        · by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true
          · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
            exact ih hb hwb hget hgb hgw acc cnts
          · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false :=
              Bool.eq_false_iff.mpr hgd
            let grV := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr').getD (0 : ℤ)).toNat
            let acc1 := acc ++ [({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
              .waitParity (copyObjId (2 * grV + 1)) 0, (0 : ℤ))]
            obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hb hwb hget hgb hgw acc1 cnts
            refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
            · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hW
            · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hB
      | barSync id cnt? =>
        cases id with
        | zero =>
          cases bIdx with
          | zero => simp [hasBodyCpWaitBeforeBar0] at hwb
          | succ bi' =>
            simp only [hasBodyCpWaitBeforeBar0] at hwb
            simp only [extractLoopBar0Placed] at hb; split_ifs at hb with hc
            simp only [Option.map_eq_some_iff] at hb
            obtain ⟨bRest, hbRest, rfl⟩ := hb
            simp only [List.getElem?_cons_succ] at hget
            simp only [Bool.and_eq_true] at hc
            have hgdEq := evalInt_uniform_iter_thread (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
              (t₁ := t) (t₂ := 0) (it := iters) hc.1
            by_cases hgd0 : evalInt (cutThreadEnv cuts L cid 0) M₀ g = some 1
            · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false := by
                rw [hgdEq]; simp [hgd0]
              let r0 := (cnts.lookup (barObjId 0)).getD 0
              let tag0 : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false }
              let acc1 := acc ++ [(tag0, .contrib (barObjId 0) 1, (r0 : ℤ)), (tag0, .waitRound (barObjId 0), (r0 : ℤ))]
              let cnts1 := (barObjId 0, r0 + 1) :: cnts.filter (·.1 != barObjId 0)
              obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hbRest hwb hget hgb hgw acc1 cnts1
              have hcnt1 : (cnts1.lookup (barObjId 0)).getD 0 = r0 + 1 := by simp [cnts1]
              have hreq : (cnts1.lookup (barObjId 0)).getD 0 + barListRounds cuts L cid M₀ (bRest.take bi') =
                  r0 + barListRounds cuts L cid M₀ (((place, g) :: bRest).take (bi' + 1)) := by
                rw [hcnt1]
                simp only [barListRounds, List.take_succ_cons, List.filter_cons, hgd0,
                  beq_self_eq_true, ↓reduceIte, List.length_cons]
                omega
              rw [hreq] at hB
              refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
              · simp only [DlfSummary.evalItemsTagged, hne, Bool.false_eq_true, ↓reduceIte,
                  List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_true]; exact hW
              · simp only [DlfSummary.evalItemsTagged, hne, Bool.false_eq_true, ↓reduceIte,
                  List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_true]; exact hB
            · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true := by
                rw [hgdEq]; simp [bne, hgd0]
              have hgd0f : (evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1) = false := beq_false_of_ne hgd0
              obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hbRest hwb hget hgb hgw acc cnts
              refine ⟨idxW, idxB, hgeW, hlt, ?_, ?_⟩
              · simp only [DlfSummary.evalItemsTagged, hne, ↓reduceIte, List.nil_append]; exact hW
              · simp only [DlfSummary.evalItemsTagged, hne, ↓reduceIte, List.nil_append]
                simpa [barListRounds, List.take_succ_cons, List.filter_cons, hgd0f] using hB
        | succ _ => simp [extractLoopBar0Placed] at hb
      | warpCollective kind mask =>
        simp only [extractLoopBar0Placed] at hb; simp only [hasBodyCpWaitBeforeBar0] at hwb
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            (.op site place g (.warpCollective kind mask) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        simp only [hstep]; exact ih hb hwb hget hgb hgw acc cnts
      | cpIssue sl gr' =>
        simp only [extractLoopBar0Placed] at hb; simp only [hasBodyCpWaitBeforeBar0] at hwb
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true
        · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
          exact ih hb hwb hget hgb hgw acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let slV := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ sl).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := false },
            .contrib (copyObjId (2 * slV)) 1, (0 : ℤ))]
          obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hb hwb hget hgb hgw acc1 cnts
          refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hW
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hB
      | _ => simp [extractLoopBar0Placed] at hb
    | loop d site place lg trips th inner =>
      simp only [extractLoopBar0Placed] at hb; split_ifs at hb with hnb
      simp only [hasBodyCpWaitBeforeBar0] at hwb
      have hnsLoop : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          [.loop d site place lg trips th inner]).1, x.2.2.2 = false := by
        have hok : itemsNoSymOpGo 257 [.loop d site place lg trips th inner] = true := by
          simp [itemsNoSymOpGo]; exact hnb
        exact evalItemsTagged_noSymOp t (cutThreadEnv cuts L cid t) M₀ pathPfx 257 _ iters hok
      have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          (.loop d site place lg trips th inner :: rest)).1 =
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            [.loop d site place lg trips th inner]).1 ++
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
        simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
      let acc1 := acc ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
        [.loop d site place lg trips th inner]).1.map (fun x => (x.1, x.2.1, x.2.2.1))
      obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hb hwb hget hgb hgw acc1 cnts
      dsimp only
      rw [hsplit, List.foldl_append, numRawStep_foldl_noSym _ hnsLoop acc cnts]
      exact ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, hW, hB⟩

/-- Folding `evalItemsTagged` over `List.range n` of a depth-0 loop body with `bBars`. -/
private theorem foldl_range_loopBar0
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid lp : Nat}
    {body : List SyncItemSummary} {bBars : List (Nat × SymTerm)}
    (hb : extractLoopBar0Placed ntid body = some bBars) :
    ∀ (n : Nat) (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
      let rawLoop := ((List.range n).foldl (init := ([], [])) fun (aA, cA) k =>
        let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp] [(0, k)] body
        (aA ++ bA, cA ++ bC)).1
      let res := rawLoop.foldl numRawStep (acc, cnts)
      (res.2.lookup (barObjId 0)).getD 0 =
        (cnts.lookup (barObjId 0)).getD 0 + n * barListRounds cuts L cid M₀ bBars ∧
      (∀ (k : Nat), k < n →
        ∀ (bIdx bp : Nat) (gb : SymTerm), bBars[bIdx]? = some (bp, gb) →
          evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
          let r := (cnts.lookup (barObjId 0)).getD 0 +
            k * barListRounds cuts L cid M₀ bBars + barListRounds cuts L cid M₀ (bBars.take bIdx)
          ∃ idx ≥ acc.length,
            res.1[idx]? = some ({ issuerTid := t, path := [lp, bp], iters := [(0, k)], isCopy := false },
              .contrib (barObjId 0) 1, (r : ℤ)) ∧
            res.1[idx + 1]? = some ({ issuerTid := t, path := [lp, bp], iters := [(0, k)], isCopy := false },
              .waitRound (barObjId 0), (r : ℤ))) ∧
      (∀ (k pWt bIdx bp : Nat) (gWt gr gb : SymTerm), k < n →
        hasBodyCpWaitBeforeBar0 pWt gWt gr bIdx body = true →
        bBars[bIdx]? = some (bp, gb) →
        evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
        evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ gWt = some 1 →
        let r := (cnts.lookup (barObjId 0)).getD 0 +
          k * barListRounds cuts L cid M₀ bBars + barListRounds cuts L cid M₀ (bBars.take bIdx)
        let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ gr).getD (0 : ℤ)).toNat
        ∃ idxW idxB, acc.length ≤ idxW ∧ idxW < idxB ∧
          res.1[idxW]? = some ({ issuerTid := t, path := [lp, pWt], iters := [(0, k)], isCopy := false },
            .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ)) ∧
          res.1[idxB]? = some ({ issuerTid := t, path := [lp, bp], iters := [(0, k)], isCopy := false },
            .contrib (barObjId 0) 1, (r : ℤ))) := by
  intro n
  induction n with
  | zero =>
    intro acc cnts
    exact ⟨by simp, fun _ hk => by omega, fun _ _ _ _ _ _ _ hk => by omega⟩
  | succ m ih =>
    intro acc cnts
    obtain ⟨hcntM, hbarM, hcpM⟩ := ih acc cnts
    set prevRaw := ((List.range m).foldl (init := ([], [])) fun (aA, cA) k =>
      let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp] [(0, k)] body
      (aA ++ bA, cA ++ bC)).1
    set stM := prevRaw.foldl numRawStep (acc, cnts)
    set curRaw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp] [(0, m)] body).1
    have hsplit : ((List.range (m + 1)).foldl (init := ([], [])) fun (aA, cA) k =>
        let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp] [(0, k)] body
        (aA ++ bA, cA ++ bC)).1 =
        prevRaw ++ curRaw := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hcntCur, hbarCur⟩ := evalItemsTagged_loopBar0_foldl cuts L cid M₀ [lp] [(0, m)] hb stM.1 stM.2
    obtain ⟨tailM, htailM⟩ := numRawStep_foldl_append curRaw stM.1 stM.2
    have hlenM : acc.length ≤ stM.1.length := numberRawActsTagged_step_len prevRaw acc cnts
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit, List.foldl_append]; change ((curRaw.foldl numRawStep stM).2.lookup (barObjId 0)).getD 0 = _
      rw [hcntCur, hcntM, Nat.succ_mul]; omega
    · intro k hk bIdx bp gb hget hgb
      rw [hsplit, List.foldl_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · obtain ⟨idx, hge, h1, h2⟩ := hbarM k hlt bIdx bp gb hget hgb
        have hlt1 : idx + 1 < stM.1.length := (List.getElem?_eq_some_iff.mp h2).1
        refine ⟨idx, hge, ?_, ?_⟩
        · change (curRaw.foldl numRawStep stM).1[idx]? = _
          rw [htailM, List.getElem?_append_left (by omega)]; exact h1
        · change (curRaw.foldl numRawStep stM).1[idx + 1]? = _
          rw [htailM, List.getElem?_append_left hlt1]; exact h2
      · obtain ⟨idx, hge, h1, h2⟩ := hbarCur bIdx bp gb hget hgb
        rw [hcntM] at h1 h2
        exact ⟨idx, le_trans hlenM hge, h1, h2⟩
    · intro k pWt bIdx bp gWt gr gb hk hwb hget hgb hgw
      rw [hsplit, List.foldl_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · obtain ⟨idxW, idxB, hgeW, hltWB, hW, hB⟩ := hcpM k pWt bIdx bp gWt gr gb hlt hwb hget hgb hgw
        have hltB : idxB < stM.1.length := (List.getElem?_eq_some_iff.mp hB).1
        refine ⟨idxW, idxB, hgeW, hltWB, ?_, ?_⟩
        · change (curRaw.foldl numRawStep stM).1[idxW]? = _
          rw [htailM, List.getElem?_append_left (by omega)]; exact hW
        · change (curRaw.foldl numRawStep stM).1[idxB]? = _
          rw [htailM, List.getElem?_append_left hltB]; exact hB
      · obtain ⟨idxW, idxB, hgeW, hltWB, hW, hB⟩ :=
          evalItemsTagged_bodyCpWait_before_bar0 cuts L cid M₀ [lp] [(0, k)] hb hwb hget hgb hgw stM.1 stM.2
        rw [hcntM] at hB
        exact ⟨idxW, idxB, le_trans hlenM hgeW, hltWB, hW, hB⟩

/-- Master extraction theorem over `extractBar0SkelPlaced`: extracts exact tagged indices and
round numbers for every top-level `bar.sync 0`, every loop-body `bar.sync 0` at every iteration `k`,
and every loop-body `cpWait` before a loop-body `bar.sync 0`. -/
private theorem evalItemsTagged_bar0Skel_foldl
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid : Nat} :
    ∀ {items : List SyncItemSummary} {skel : List Bar0SkelItemP},
      extractBar0SkelPlaced ntid items = some skel →
      ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
        let raw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] items).1
        let res := raw.foldl numRawStep (acc, cnts)
        (∀ (sIdx bp : Nat) (gb : SymTerm), skel[sIdx]? = some (.bar bp gb) →
          evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
          let r := (cnts.lookup (barObjId 0)).getD 0 + skelRounds cuts L cid M₀ (skel.take sIdx)
          ∃ idx ≥ acc.length,
            res.1[idx]? = some ({ issuerTid := t, path := [bp], iters := [], isCopy := false },
              .contrib (barObjId 0) 1, (r : ℤ)) ∧
            res.1[idx + 1]? = some ({ issuerTid := t, path := [bp], iters := [], isCopy := false },
              .waitRound (barObjId 0), (r : ℤ))) ∧
        (∀ (sIdx lp k bIdx bp : Nat) (lg trips gb : SymTerm) (bBars : List (Nat × SymTerm)) (body : List SyncItemSummary),
          skel[sIdx]? = some (.loop lp lg trips bBars body) →
          evalInt (cutThreadEnv cuts L cid 0) M₀ lg = some 1 →
          k < ((evalInt (cutThreadEnv cuts L cid 0) M₀ trips).getD (0 : ℤ)).toNat →
          bBars[bIdx]? = some (bp, gb) →
          evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
          let r := (cnts.lookup (barObjId 0)).getD 0 + skelRounds cuts L cid M₀ (skel.take sIdx) +
            k * barListRounds cuts L cid M₀ bBars + barListRounds cuts L cid M₀ (bBars.take bIdx)
          ∃ idx ≥ acc.length,
            res.1[idx]? = some ({ issuerTid := t, path := [lp, bp], iters := [(0, k)], isCopy := false },
              .contrib (barObjId 0) 1, (r : ℤ)) ∧
            res.1[idx + 1]? = some ({ issuerTid := t, path := [lp, bp], iters := [(0, k)], isCopy := false },
              .waitRound (barObjId 0), (r : ℤ))) ∧
        (∀ (sIdx lp k pWt bIdx bp : Nat) (lg trips gWt gr gb : SymTerm)
          (bBars : List (Nat × SymTerm)) (body : List SyncItemSummary),
          skel[sIdx]? = some (.loop lp lg trips bBars body) →
          hasBodyCpWaitBeforeBar0 pWt gWt gr bIdx body = true →
          evalInt (cutThreadEnv cuts L cid 0) M₀ lg = some 1 →
          k < ((evalInt (cutThreadEnv cuts L cid 0) M₀ trips).getD (0 : ℤ)).toNat →
          bBars[bIdx]? = some (bp, gb) →
          evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
          evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ gWt = some 1 →
          let r := (cnts.lookup (barObjId 0)).getD 0 + skelRounds cuts L cid M₀ (skel.take sIdx) +
            k * barListRounds cuts L cid M₀ bBars + barListRounds cuts L cid M₀ (bBars.take bIdx)
          let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ gr).getD (0 : ℤ)).toNat
          ∃ idxW idxB, acc.length ≤ idxW ∧ idxW < idxB ∧
            res.1[idxW]? = some ({ issuerTid := t, path := [lp, pWt], iters := [(0, k)], isCopy := false },
              .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ)) ∧
            res.1[idxB]? = some ({ issuerTid := t, path := [lp, bp], iters := [(0, k)], isCopy := false },
              .contrib (barObjId 0) 1, (r : ℤ))) := by
  intro items
  induction items with
  | nil =>
    intro skel hsk acc cnts
    simp only [extractBar0SkelPlaced, Option.some.injEq] at hsk; subst hsk
    exact ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ _ _ _ h => by simp at h,
           fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp at h⟩
  | cons item rest ih =>
    intro skel hsk acc cnts
    cases item with
    | op site place g op num =>
      cases op with
      | barSync id cnt? =>
        cases id with
        | zero =>
          simp only [extractBar0SkelPlaced] at hsk; split_ifs at hsk with hc
          simp only [Option.map_eq_some_iff] at hsk
          obtain ⟨skRest, hskRest, rfl⟩ := hsk
          simp only [Bool.and_eq_true] at hc
          have hgdEq := evalInt_uniform_iter_thread (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
            (t₁ := t) (t₂ := 0) (it := []) hc.1
          by_cases hgd0 : evalInt (cutThreadEnv cuts L cid 0) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false := by
              rw [hgdEq]; simp [hgd0]
            let r0 := (cnts.lookup (barObjId 0)).getD 0
            let tag0 : SyncActTag := { issuerTid := t, path := [place], iters := [], isCopy := false }
            let acc1 := acc ++ [(tag0, .contrib (barObjId 0) 1, (r0 : ℤ)), (tag0, .waitRound (barObjId 0), (r0 : ℤ))]
            let cnts1 := (barObjId 0, r0 + 1) :: cnts.filter (·.1 != barObjId 0)
            have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
                (.op site place g (.barSync 0 cnt?) num :: rest)).1 =
                (tag0, .contrib (barObjId 0) 1, (0 : ℤ), true) ::
                  (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
              simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hne, tag0]
            obtain ⟨ihTop, ihLoop, ihCp⟩ := ih hskRest acc1 cnts1
            have hcnt1 : (cnts1.lookup (barObjId 0)).getD 0 = r0 + 1 := by simp [cnts1]
            have hadd : ∀ si, (cnts1.lookup (barObjId 0)).getD 0 + skelRounds cuts L cid M₀ (skRest.take si) =
                r0 + skelRounds cuts L cid M₀ ((Bar0SkelItemP.bar place g :: skRest).take (si + 1)) := by
              intro si; rw [hcnt1]
              simp only [skelRounds, List.take_succ_cons, List.map_cons, List.sum_cons,
                skelItemRounds, hgd0, beq_self_eq_true, ↓reduceIte]; omega
            refine ⟨?_, ?_, ?_⟩
            · intro sIdx bp gb hget hgb
              cases sIdx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Bar0SkelItemP.bar.injEq] at hget
                obtain ⟨rfl, rfl⟩ := hget
                obtain ⟨tail, htail⟩ := numRawStep_foldl_append
                  (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 acc1 cnts1
                refine ⟨acc.length, le_refl _, ?_, ?_⟩
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1.foldl
                    numRawStep (acc1, cnts1)).1[acc.length]? = _
                  rw [htail]; simp [acc1, List.append_assoc, skelRounds, tag0, r0]
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1.foldl
                    numRawStep (acc1, cnts1)).1[acc.length + 1]? = _
                  rw [htail]; simp only [acc1, List.append_assoc,
                    List.getElem?_append_right (Nat.le_succ acc.length),
                    show acc.length + 1 - acc.length = 1 by omega]
                  simp [skelRounds, tag0, r0]
              | succ si' =>
                simp only [List.getElem?_cons_succ] at hget
                obtain ⟨idx, hge, h1, h2⟩ := ihTop si' bp gb hget hgb
                rw [hadd si'] at h1 h2
                refine ⟨idx, by simp [acc1] at hge; omega, ?_, ?_⟩
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h1
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h2
            · intro sIdx lp k bIdx bp lg trips gb bBars body hget hlg hk hgbGet hgb
              cases sIdx with
              | zero => simp at hget
              | succ si' =>
                simp only [List.getElem?_cons_succ] at hget
                obtain ⟨idx, hge, h1, h2⟩ := ihLoop si' lp k bIdx bp lg trips gb bBars body hget hlg hk hgbGet hgb
                rw [hadd si'] at h1 h2
                refine ⟨idx, by simp [acc1] at hge; omega, ?_, ?_⟩
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h1
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h2
            · intro sIdx lp k pWt bIdx bp lg trips gWt gr gb bBars body hget hwb hlg hk hgbGet hgb hgw
              cases sIdx with
              | zero => simp at hget
              | succ si' =>
                simp only [List.getElem?_cons_succ] at hget
                obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
                  ihCp si' lp k pWt bIdx bp lg trips gWt gr gb bBars body hget hwb hlg hk hgbGet hgb hgw
                rw [hadd si'] at hB
                refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hW
                · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hB
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true := by
              rw [hgdEq]; simp [bne, hgd0]
            have hgd0f : (evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1) = false := beq_false_of_ne hgd0
            have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
                (.op site place g (.barSync 0 cnt?) num :: rest)).1 =
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
              simp [DlfSummary.evalItemsTagged, hne]
            obtain ⟨ihTop, ihLoop, ihCp⟩ := ih hskRest acc cnts
            have hadd : ∀ si, skelRounds cuts L cid M₀ ((Bar0SkelItemP.bar place g :: skRest).take (si + 1)) =
                skelRounds cuts L cid M₀ (skRest.take si) := by
              intro si
              simp [skelRounds, List.take_succ_cons, skelItemRounds, hgd0f]
            refine ⟨?_, ?_, ?_⟩
            · intro sIdx bp gb hget hgb
              cases sIdx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Bar0SkelItemP.bar.injEq] at hget
                obtain ⟨_, rfl⟩ := hget; exact absurd hgb hgd0
              | succ si' =>
                simp only [List.getElem?_cons_succ] at hget
                rw [hstep, hadd si']; exact ihTop si' bp gb hget hgb
            · intro sIdx lp k bIdx bp lg trips gb bBars body hget hlg hk hgbGet hgb
              cases sIdx with
              | zero => simp at hget
              | succ si' =>
                simp only [List.getElem?_cons_succ] at hget
                rw [hstep, hadd si']; exact ihLoop si' lp k bIdx bp lg trips gb bBars body hget hlg hk hgbGet hgb
            · intro sIdx lp k pWt bIdx bp lg trips gWt gr gb bBars body hget hwb hlg hk hgbGet hgb hgw
              cases sIdx with
              | zero => simp at hget
              | succ si' =>
                simp only [List.getElem?_cons_succ] at hget
                rw [hstep, hadd si']
                exact ihCp si' lp k pWt bIdx bp lg trips gWt gr gb bBars body hget hwb hlg hk hgbGet hgb hgw
        | succ _ => simp [extractBar0SkelPlaced] at hsk
      | warpCollective kind mask =>
        simp only [extractBar0SkelPlaced] at hsk
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            (.op site place g (.warpCollective kind mask) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        rw [hstep]; exact ih hsk acc cnts
      | cpIssue sl gr =>
        simp only [extractBar0SkelPlaced] at hsk
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
              (.op site place g (.cpIssue sl gr) num :: rest)).1 =
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
            simp [DlfSummary.evalItemsTagged, hgd]
          rw [hstep]; exact ih hsk acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let slVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ sl).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := false },
            .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ))]
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
              (.op site place g (.cpIssue sl gr) num :: rest)).1 =
              ({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := false },
                .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ), false) ::
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', slVal]
          obtain ⟨ihTop, ihLoop, ihCp⟩ := ih hsk acc1 cnts
          rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
          refine ⟨fun sIdx bp gb hget hgb => ?_, fun sIdx lp k bIdx bp lg trips gb bBars body hget hlg hk hgbGet hgb => ?_,
                  fun sIdx lp k pWt bIdx bp lg trips gWt gr' gb bBars body hget hwb hlg hk hgbGet hgb hgw => ?_⟩
          · obtain ⟨idx, hge, h1, h2⟩ := ihTop sIdx bp gb hget hgb
            exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
          · obtain ⟨idx, hge, h1, h2⟩ := ihLoop sIdx lp k bIdx bp lg trips gb bBars body hget hlg hk hgbGet hgb
            exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
          · obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
              ihCp sIdx lp k pWt bIdx bp lg trips gWt gr' gb bBars body hget hwb hlg hk hgbGet hgb hgw
            exact ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, hW, hB⟩
      | cpWait gr =>
        simp only [extractBar0SkelPlaced] at hsk
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
              (.op site place g (.cpWait gr) num :: rest)).1 =
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
            simp [DlfSummary.evalItemsTagged, hgd]
          rw [hstep]; exact ih hsk acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ gr).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false },
            .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ))]
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
              (.op site place g (.cpWait gr) num :: rest)).1 =
              ({ issuerTid := t, path := [place], iters := [], isCopy := false },
                .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ::
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', grVal]
          obtain ⟨ihTop, ihLoop, ihCp⟩ := ih hsk acc1 cnts
          rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
          refine ⟨fun sIdx bp gb hget hgb => ?_, fun sIdx lp k bIdx bp lg trips gb bBars body hget hlg hk hgbGet hgb => ?_,
                  fun sIdx lp k pWt bIdx bp lg trips gWt gr' gb bBars body hget hwb hlg hk hgbGet hgb hgw => ?_⟩
          · obtain ⟨idx, hge, h1, h2⟩ := ihTop sIdx bp gb hget hgb
            exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
          · obtain ⟨idx, hge, h1, h2⟩ := ihLoop sIdx lp k bIdx bp lg trips gb bBars body hget hlg hk hgbGet hgb
            exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
          · obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
              ihCp sIdx lp k pWt bIdx bp lg trips gWt gr' gb bBars body hget hwb hlg hk hgbGet hgb hgw
            exact ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, hW, hB⟩
      | _ => simp [extractBar0SkelPlaced] at hsk
    | loop d site place lg trips th inner =>
      simp only [extractBar0SkelPlaced] at hsk
      by_cases hnb : itemsNoSymOp inner = true
      · simp only [hnb, ↓reduceIte] at hsk
        have hnsLoop : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            [.loop d site place lg trips th inner]).1, x.2.2.2 = false := by
          have hok : itemsNoSymOpGo 257 [.loop d site place lg trips th inner] = true := by
            simp [itemsNoSymOpGo]; exact hnb
          exact evalItemsTagged_noSymOp t (cutThreadEnv cuts L cid t) M₀ [] 257 _ [] hok
        have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            (.loop d site place lg trips th inner :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
              [.loop d site place lg trips th inner]).1 ++
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        let acc1 := acc ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
          [.loop d site place lg trips th inner]).1.map (fun x => (x.1, x.2.1, x.2.2.1))
        obtain ⟨ihTop, ihLoop, ihCp⟩ := ih hsk acc1 cnts
        dsimp only
        rw [hsplit, List.foldl_append, numRawStep_foldl_noSym _ hnsLoop acc cnts]
        refine ⟨fun sIdx bp gb hget hgb => ?_, fun sIdx lp k bIdx bp lg' trips' gb bBars body hget hlg hk hgbGet hgb => ?_,
                fun sIdx lp k pWt bIdx bp lg' trips' gWt gr' gb bBars body hget hwb hlg hk hgbGet hgb hgw => ?_⟩
        · obtain ⟨idx, hge, h1, h2⟩ := ihTop sIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
        · obtain ⟨idx, hge, h1, h2⟩ := ihLoop sIdx lp k bIdx bp lg' trips' gb bBars body hget hlg hk hgbGet hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
        · obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
            ihCp sIdx lp k pWt bIdx bp lg' trips' gWt gr' gb bBars body hget hwb hlg hk hgbGet hgb hgw
          exact ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, hW, hB⟩
      · have hnbF : itemsNoSymOp inner = false := Bool.eq_false_iff.mpr hnb
        simp only [hnbF, Bool.false_eq_true, ↓reduceIte] at hsk
        cases d with
        | succ _ => simp at hsk
        | zero =>
          simp only [beq_self_eq_true, ↓reduceIte] at hsk
          cases hb : extractLoopBar0Placed ntid inner with
          | none => rw [hb] at hsk; cases hsk
          | some bBars0 =>
            rw [hb] at hsk; dsimp only at hsk; split_ifs at hsk with huniLT
            simp only [Option.map_eq_some_iff] at hsk
            obtain ⟨skRest, hskRest, rfl⟩ := hsk
            simp only [Bool.and_eq_true] at huniLT
            have hlgEq := evalInt_uniform_iter_thread (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
              (t₁ := t) (t₂ := 0) (it := []) huniLT.1
            have htrEq := evalInt_uniform_iter_thread (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
              (t₁ := t) (t₂ := 0) (it := []) huniLT.2
            by_cases hlg0 : evalInt (cutThreadEnv cuts L cid 0) M₀ lg = some 1
            · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg != some 1) = false := by
                rw [hlgEq]; simp [hlg0]
              set nTrips := ((evalInt (cutThreadEnv cuts L cid 0) M₀ trips).getD (0 : ℤ)).toNat
              have htrN : ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ trips).getD (0 : ℤ)).toNat = nTrips := by
                rw [htrEq]
              set rawLoop := ((List.range nTrips).foldl (init := ([], [])) fun (aA, cA) k =>
                let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [place] [(0, k)] inner
                (aA ++ bA, cA ++ bC)).1
              have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
                  (.loop 0 site place lg trips th inner :: rest)).1 =
                  rawLoop ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
                simp [DlfSummary.evalItemsTagged, hne, htrN, rawLoop]
              set stL := rawLoop.foldl numRawStep (acc, cnts)
              obtain ⟨hcntL, hbarL, hcpL⟩ := foldl_range_loopBar0 cuts L cid M₀ hb nTrips acc cnts
              obtain ⟨tailL, htailL⟩ := numRawStep_foldl_append
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 stL.1 stL.2
              obtain ⟨ihTop, ihLoop, ihCp⟩ := ih hskRest stL.1 stL.2
              have hlenL : acc.length ≤ stL.1.length := numberRawActsTagged_step_len rawLoop acc cnts
              have hadd : ∀ si, (stL.2.lookup (barObjId 0)).getD 0 + skelRounds cuts L cid M₀ (skRest.take si) =
                  (cnts.lookup (barObjId 0)).getD 0 +
                    skelRounds cuts L cid M₀ ((Bar0SkelItemP.loop place lg trips bBars0 inner :: skRest).take (si + 1)) := by
                intro si; rw [hcntL]
                simp only [skelRounds, List.take_succ_cons, List.map_cons, List.sum_cons,
                  skelItemRounds, hlg0, beq_self_eq_true, ↓reduceIte, nTrips]; omega
              refine ⟨?_, ?_, ?_⟩
              · intro sIdx bp gb hget hgb
                cases sIdx with
                | zero => simp at hget
                | succ si' =>
                  simp only [List.getElem?_cons_succ] at hget
                  obtain ⟨idx, hge, h1, h2⟩ := ihTop si' bp gb hget hgb
                  rw [hadd si'] at h1 h2
                  rw [hsplit, List.foldl_append]
                  exact ⟨idx, le_trans hlenL hge, h1, h2⟩
              · intro sIdx lp k bIdx bp lg' trips' gb bBars body hget hlg' hk hgbGet hgb
                rw [hsplit, List.foldl_append]
                cases sIdx with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq, Bar0SkelItemP.loop.injEq] at hget
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hget
                  obtain ⟨idx, hge, h1, h2⟩ := hbarL k hk bIdx bp gb hgbGet hgb
                  have hlt1 : idx + 1 < stL.1.length := (List.getElem?_eq_some_iff.mp h2).1
                  refine ⟨idx, hge, ?_, ?_⟩
                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1.foldl
                      numRawStep stL).1[idx]? = _
                    rw [htailL, List.getElem?_append_left (by omega)]
                    simpa [skelRounds] using h1
                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1.foldl
                      numRawStep stL).1[idx + 1]? = _
                    rw [htailL, List.getElem?_append_left hlt1]
                    simpa [skelRounds] using h2
                | succ si' =>
                  simp only [List.getElem?_cons_succ] at hget
                  obtain ⟨idx, hge, h1, h2⟩ := ihLoop si' lp k bIdx bp lg' trips' gb bBars body hget hlg' hk hgbGet hgb
                  rw [hadd si'] at h1 h2
                  exact ⟨idx, le_trans hlenL hge, h1, h2⟩
              · intro sIdx lp k pWt bIdx bp lg' trips' gWt gr' gb bBars body hget hwb hlg' hk hgbGet hgb hgw
                rw [hsplit, List.foldl_append]
                cases sIdx with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq, Bar0SkelItemP.loop.injEq] at hget
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hget
                  obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := hcpL k pWt bIdx bp gWt gr' gb hk hwb hgbGet hgb hgw
                  have hltB : idxB < stL.1.length := (List.getElem?_eq_some_iff.mp hB).1
                  refine ⟨idxW, idxB, hgeW, hlt, ?_, ?_⟩
                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1.foldl
                      numRawStep stL).1[idxW]? = _
                    rw [htailL, List.getElem?_append_left (by omega)]; exact hW
                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1.foldl
                      numRawStep stL).1[idxB]? = _
                    rw [htailL, List.getElem?_append_left hltB]
                    simpa [skelRounds] using hB
                | succ si' =>
                  simp only [List.getElem?_cons_succ] at hget
                  obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
                    ihCp si' lp k pWt bIdx bp lg' trips' gWt gr' gb bBars body hget hwb hlg' hk hgbGet hgb hgw
                  rw [hadd si'] at hB
                  exact ⟨idxW, idxB, le_trans hlenL hgeW, hlt, hW, hB⟩
            · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg != some 1) = true := by
                rw [hlgEq]; simp [bne, hlg0]
              have hlg0f : (evalInt (cutThreadEnv cuts L cid 0) M₀ lg == some 1) = false := beq_false_of_ne hlg0
              have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
                  (.loop 0 site place lg trips th inner :: rest)).1 =
                  (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
                simp [DlfSummary.evalItemsTagged, hne]
              obtain ⟨ihTop, ihLoop, ihCp⟩ := ih hskRest acc cnts
              have hadd : ∀ si, skelRounds cuts L cid M₀ ((Bar0SkelItemP.loop place lg trips bBars0 inner :: skRest).take (si + 1)) =
                  skelRounds cuts L cid M₀ (skRest.take si) := by
                intro si; simp [skelRounds, List.take_succ_cons, skelItemRounds, hlg0f]
              refine ⟨?_, ?_, ?_⟩
              · intro sIdx bp gb hget hgb
                cases sIdx with
                | zero => simp at hget
                | succ si' =>
                  simp only [List.getElem?_cons_succ] at hget
                  rw [hstep, hadd si']; exact ihTop si' bp gb hget hgb
              · intro sIdx lp k bIdx bp lg' trips' gb bBars body hget hlg' hk hgbGet hgb
                cases sIdx with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq, Bar0SkelItemP.loop.injEq] at hget
                  obtain ⟨_, rfl, _, _, _⟩ := hget; exact absurd hlg' hlg0
                | succ si' =>
                  simp only [List.getElem?_cons_succ] at hget
                  rw [hstep, hadd si']; exact ihLoop si' lp k bIdx bp lg' trips' gb bBars body hget hlg' hk hgbGet hgb
              · intro sIdx lp k pWt bIdx bp lg' trips' gWt gr' gb bBars body hget hwb hlg' hk hgbGet hgb hgw
                cases sIdx with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq, Bar0SkelItemP.loop.injEq] at hget
                  obtain ⟨_, rfl, _, _, _⟩ := hget; exact absurd hlg' hlg0
                | succ si' =>
                  simp only [List.getElem?_cons_succ] at hget
                  rw [hstep, hadd si']
                  exact ihCp si' lp k pWt bIdx bp lg' trips' gWt gr' gb bBars body hget hwb hlg' hk hgbGet hgb hgw

/-- Check whether `items` has a top-level `.op _ pWt gWt (.cpWait gr) _` strictly before the
`sIdx`-th skeleton item of `extractBar0SkelPlaced ntid items`. -/
def hasTopCpWaitBeforeSkel (ntid pWt : Nat) (gWt gr : SymTerm) : Nat → List SyncItemSummary → Bool
  | _, [] => false
  | sIdx, .op _ p g (.cpWait gr') _ :: rest =>
    if p == pWt && symTermEq g gWt && symTermEq gr' gr then true
    else hasTopCpWaitBeforeSkel ntid pWt gWt gr sIdx rest
  | 0, .op _ _ _ (.barSync 0 _) _ :: _ => false
  | sIdx + 1, .op _ _ _ (.barSync 0 _) _ :: rest =>
    hasTopCpWaitBeforeSkel ntid pWt gWt gr sIdx rest
  | sIdx, .loop d _ _ _ _ _ body :: rest =>
    if itemsNoSymOp body then hasTopCpWaitBeforeSkel ntid pWt gWt gr sIdx rest
    else if d == 0 then
      match sIdx with
      | 0 => false
      | sIdx' + 1 => hasTopCpWaitBeforeSkel ntid pWt gWt gr sIdx' rest
    else false
  | sIdx, _ :: rest => hasTopCpWaitBeforeSkel ntid pWt gWt gr sIdx rest

private theorem evalItemsTagged_topCpWait_before_skelTopBar
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid pWt : Nat} {gWt gr : SymTerm} :
    ∀ {items : List SyncItemSummary} {skel : List Bar0SkelItemP} {sIdx bp : Nat} {gb : SymTerm},
      extractBar0SkelPlaced ntid items = some skel →
      hasTopCpWaitBeforeSkel ntid pWt gWt gr sIdx items = true →
      skel[sIdx]? = some (.bar bp gb) →
      evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1 →
      evalInt (cutThreadEnv cuts L cid t) M₀ gWt = some 1 →
      ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
        let raw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] items).1
        let res := raw.foldl numRawStep (acc, cnts)
        let r := (cnts.lookup (barObjId 0)).getD 0 + skelRounds cuts L cid M₀ (skel.take sIdx)
        let grVal := ((evalInt (cutThreadEnv cuts L cid t) M₀ gr).getD (0 : ℤ)).toNat
        ∃ idxW idxB, acc.length ≤ idxW ∧ idxW < idxB ∧
          res.1[idxW]? = some ({ issuerTid := t, path := [pWt], iters := [], isCopy := false },
            .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ)) ∧
          res.1[idxB]? = some ({ issuerTid := t, path := [bp], iters := [], isCopy := false },
            .contrib (barObjId 0) 1, (r : ℤ)) := by
  intro items
  induction items with
  | nil => intro _ _ _ _ _ h; cases h
  | cons item rest ih =>
    intro skel sIdx bp gb hsk hwb hget hgb hgw acc cnts
    cases item with
    | op site place g op num =>
      cases op with
      | cpWait gr' =>
        simp only [extractBar0SkelPlaced] at hsk; simp only [hasTopCpWaitBeforeSkel] at hwb
        have hiter : iterListEnv (cutThreadEnv cuts L cid t) [] = cutThreadEnv cuts L cid t := by
          funext v; cases v <;> rfl
        split_ifs at hwb with hmatch
        · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          obtain ⟨⟨hpEq, hgEq⟩, hgrEq⟩ := hmatch
          have hge := (symTermEq_iff _ _).mp hgEq
          have hgre := (symTermEq_iff _ _).mp hgrEq
          subst hpEq; subst hge; subst hgre
          have hne : (evalInt (cutThreadEnv cuts L cid t) M₀ g != some 1) = false := by simp [hgw]
          let grVal := ((evalInt (cutThreadEnv cuts L cid t) M₀ gr').getD (0 : ℤ)).toNat
          let wItem : SyncActTag × SyncAct × ℤ :=
            ({ issuerTid := t, path := [place], iters := [], isCopy := false },
              .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ))
          let acc1 := acc ++ [wItem]
          obtain ⟨hTop, _, _⟩ := evalItemsTagged_bar0Skel_foldl cuts L cid M₀ (t := t) hsk acc1 cnts
          obtain ⟨idxB, hgeB, hB, _⟩ := hTop sIdx bp gb hget hgb
          obtain ⟨tail, htail⟩ := numRawStep_foldl_append
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 acc1 cnts
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
              (.op site place g (.cpWait gr') num :: rest)).1 =
              ({ issuerTid := t, path := [place], iters := [], isCopy := false },
                .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ::
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hiter, hne, grVal]
          refine ⟨acc.length, idxB, le_refl _, by simp [acc1] at hgeB; omega, ?_, ?_⟩
          · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
            change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1.foldl
              numRawStep (acc1, cnts)).1[acc.length]? = _
            rw [htail]; simp [acc1, List.append_assoc, wItem, grVal]
          · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]; exact hB
        · by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
          · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
            exact ih hsk hwb hget hgb hgw acc cnts
          · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
              Bool.eq_false_iff.mpr hgd
            let grV := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ gr').getD (0 : ℤ)).toNat
            let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false },
              .waitParity (copyObjId (2 * grV + 1)) 0, (0 : ℤ))]
            obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hsk hwb hget hgb hgw acc1 cnts
            refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
            · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hW
            · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hB
      | barSync id cnt? =>
        cases id with
        | zero =>
          cases sIdx with
          | zero => simp [hasTopCpWaitBeforeSkel] at hwb
          | succ si' =>
            simp only [hasTopCpWaitBeforeSkel] at hwb
            simp only [extractBar0SkelPlaced] at hsk; split_ifs at hsk with hc
            simp only [Option.map_eq_some_iff] at hsk
            obtain ⟨skRest, hskRest, rfl⟩ := hsk
            simp only [List.getElem?_cons_succ] at hget
            simp only [Bool.and_eq_true] at hc
            have hgdEq := evalInt_uniform_iter_thread (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
              (t₁ := t) (t₂ := 0) (it := []) hc.1
            by_cases hgd0 : evalInt (cutThreadEnv cuts L cid 0) M₀ g = some 1
            · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false := by
                rw [hgdEq]; simp [hgd0]
              let r0 := (cnts.lookup (barObjId 0)).getD 0
              let tag0 : SyncActTag := { issuerTid := t, path := [place], iters := [], isCopy := false }
              let acc1 := acc ++ [(tag0, .contrib (barObjId 0) 1, (r0 : ℤ)), (tag0, .waitRound (barObjId 0), (r0 : ℤ))]
              let cnts1 := (barObjId 0, r0 + 1) :: cnts.filter (·.1 != barObjId 0)
              obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hskRest hwb hget hgb hgw acc1 cnts1
              have hcnt1 : (cnts1.lookup (barObjId 0)).getD 0 = r0 + 1 := by simp [cnts1]
              have hadd : (cnts1.lookup (barObjId 0)).getD 0 + skelRounds cuts L cid M₀ (skRest.take si') =
                  r0 + skelRounds cuts L cid M₀ ((Bar0SkelItemP.bar place g :: skRest).take (si' + 1)) := by
                rw [hcnt1]
                simp only [skelRounds, List.take_succ_cons, List.map_cons, List.sum_cons,
                  skelItemRounds, hgd0, beq_self_eq_true, ↓reduceIte]; omega
              rw [hadd] at hB
              refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
              · simp only [DlfSummary.evalItemsTagged, hne, Bool.false_eq_true, ↓reduceIte,
                  List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_true]; exact hW
              · simp only [DlfSummary.evalItemsTagged, hne, Bool.false_eq_true, ↓reduceIte,
                  List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_true]; exact hB
            · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true := by
                rw [hgdEq]; simp [bne, hgd0]
              have hgd0f : (evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1) = false := beq_false_of_ne hgd0
              obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hskRest hwb hget hgb hgw acc cnts
              refine ⟨idxW, idxB, hgeW, hlt, ?_, ?_⟩
              · simp only [DlfSummary.evalItemsTagged, hne, ↓reduceIte, List.nil_append]; exact hW
              · simp only [DlfSummary.evalItemsTagged, hne, ↓reduceIte, List.nil_append]
                simpa [skelRounds, List.take_succ_cons, skelItemRounds, hgd0f] using hB
        | succ _ => simp [extractBar0SkelPlaced] at hsk
      | warpCollective kind mask =>
        simp only [extractBar0SkelPlaced] at hsk; simp only [hasTopCpWaitBeforeSkel] at hwb
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            (.op site place g (.warpCollective kind mask) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        simp only [hstep]; exact ih hsk hwb hget hgb hgw acc cnts
      | cpIssue sl gr' =>
        simp only [extractBar0SkelPlaced] at hsk; simp only [hasTopCpWaitBeforeSkel] at hwb
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
          exact ih hsk hwb hget hgb hgw acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let slV := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ sl).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := false },
            .contrib (copyObjId (2 * slV)) 1, (0 : ℤ))]
          obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hsk hwb hget hgb hgw acc1 cnts
          refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hW
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hB
      | _ => simp [extractBar0SkelPlaced] at hsk
    | loop d site place lg trips th inner =>
      simp only [extractBar0SkelPlaced] at hsk; simp only [hasTopCpWaitBeforeSkel] at hwb
      by_cases hnb : itemsNoSymOp inner = true
      · simp only [hnb, ↓reduceIte] at hsk hwb
        have hnsLoop : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            [.loop d site place lg trips th inner]).1, x.2.2.2 = false := by
          have hok : itemsNoSymOpGo 257 [.loop d site place lg trips th inner] = true := by
            simp [itemsNoSymOpGo]; exact hnb
          exact evalItemsTagged_noSymOp t (cutThreadEnv cuts L cid t) M₀ [] 257 _ [] hok
        have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            (.loop d site place lg trips th inner :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
              [.loop d site place lg trips th inner]).1 ++
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        let acc1 := acc ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
          [.loop d site place lg trips th inner]).1.map (fun x => (x.1, x.2.1, x.2.2.1))
        obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hsk hwb hget hgb hgw acc1 cnts
        dsimp only
        rw [hsplit, List.foldl_append, numRawStep_foldl_noSym _ hnsLoop acc cnts]
        exact ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, hW, hB⟩
      · have hnbF : itemsNoSymOp inner = false := Bool.eq_false_iff.mpr hnb
        simp only [hnbF, Bool.false_eq_true, ↓reduceIte] at hsk hwb
        cases d with
        | succ _ => simp at hsk
        | zero =>
          simp only [beq_self_eq_true, ↓reduceIte] at hsk hwb
          cases sIdx with
          | zero => cases hwb
          | succ si' =>
            cases hb : extractLoopBar0Placed ntid inner with
            | none => rw [hb] at hsk; cases hsk
            | some bBars0 =>
              rw [hb] at hsk; dsimp only at hsk; split_ifs at hsk with huniLT
              simp only [Option.map_eq_some_iff] at hsk
              obtain ⟨skRest, hskRest, rfl⟩ := hsk
              simp only [List.getElem?_cons_succ] at hget
              simp only [Bool.and_eq_true] at huniLT
              have hlgEq := evalInt_uniform_iter_thread (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                (t₁ := t) (t₂ := 0) (it := []) huniLT.1
              have htrEq := evalInt_uniform_iter_thread (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                (t₁ := t) (t₂ := 0) (it := []) huniLT.2
              by_cases hlg0 : evalInt (cutThreadEnv cuts L cid 0) M₀ lg = some 1
              · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg != some 1) = false := by
                  rw [hlgEq]; simp [hlg0]
                set nTrips := ((evalInt (cutThreadEnv cuts L cid 0) M₀ trips).getD (0 : ℤ)).toNat
                have htrN : ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ trips).getD (0 : ℤ)).toNat = nTrips := by
                  rw [htrEq]
                set rawLoop := ((List.range nTrips).foldl (init := ([], [])) fun (aA, cA) k =>
                  let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [place] [(0, k)] inner
                  (aA ++ bA, cA ++ bC)).1
                have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
                    (.loop 0 site place lg trips th inner :: rest)).1 =
                    rawLoop ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
                  simp [DlfSummary.evalItemsTagged, hne, htrN, rawLoop]
                set stL := rawLoop.foldl numRawStep (acc, cnts)
                obtain ⟨hcntL, _, _⟩ := foldl_range_loopBar0 cuts L cid M₀ hb nTrips acc cnts
                obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hskRest hwb hget hgb hgw stL.1 stL.2
                have hlenL : acc.length ≤ stL.1.length := numberRawActsTagged_step_len rawLoop acc cnts
                have hadd : (stL.2.lookup (barObjId 0)).getD 0 + skelRounds cuts L cid M₀ (skRest.take si') =
                    (cnts.lookup (barObjId 0)).getD 0 +
                      skelRounds cuts L cid M₀ ((Bar0SkelItemP.loop place lg trips bBars0 inner :: skRest).take (si' + 1)) := by
                  rw [hcntL]
                  simp only [skelRounds, List.take_succ_cons, List.map_cons, List.sum_cons,
                    skelItemRounds, hlg0, beq_self_eq_true, ↓reduceIte, nTrips]; omega
                rw [hadd] at hB
                dsimp only
                rw [hsplit, List.foldl_append]
                exact ⟨idxW, idxB, le_trans hlenL hgeW, hlt, hW, hB⟩
              · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg != some 1) = true := by
                  rw [hlgEq]; simp [bne, hlg0]
                have hlg0f : (evalInt (cutThreadEnv cuts L cid 0) M₀ lg == some 1) = false := beq_false_of_ne hlg0
                have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
                    (.loop 0 site place lg trips th inner :: rest)).1 =
                    (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
                  simp [DlfSummary.evalItemsTagged, hne]
                obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hskRest hwb hget hgb hgw acc cnts
                rw [hstep]
                exact ⟨idxW, idxB, hgeW, hlt, hW, by simpa [skelRounds, List.take_succ_cons, skelItemRounds, hlg0f] using hB⟩

/-! ## 2. Guard, Iteration-Shift, and Program-Order Helpers -/

private theorem evalInt_access_to_iter_noPart {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p : Nat} {it : List (Nat × Nat)} {x : SymTerm} (h : noPartVar x = true) :
    evalInt (accessValEnv cuts L cid t p it) M₀ x =
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) it) M₀ x := by
  unfold evalInt
  rw [evalVal_noPartVar (env₂ := iterListEnv (cutThreadEnv cuts L cid t) it) (fun v hv => by
    cases v with
    | accessPart => exact absurd rfl hv
    | iter d => cases hlk : it.lookup d <;> simp [accessValEnv, iterListEnv, hlk, cutThreadEnv, withCutVal, threadEnv]
    | _ => rfl) h]

/-- Shift `Var.iter 0` to `Var.iter 0 - 1` using `ZBin.sub`. -/
def shiftIter0Sub1 : SymTerm → SymTerm
  | .var (.iter 0) => .app2 (.zbin .sub .int) (.var (.iter 0)) (.const 1)
  | .app1 f a => .app1 f (shiftIter0Sub1 a)
  | .app2 f a b => .app2 f (shiftIter0Sub1 a) (shiftIter0Sub1 b)
  | .app3 f a b c => .app3 f (shiftIter0Sub1 a) (shiftIter0Sub1 b) (shiftIter0Sub1 c)
  | t => t

private theorem evalVal_shiftIter0Sub1 (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {k : Nat} (hk : 1 ≤ k) :
    ∀ {x : SymTerm}, shiftIter0Safe x = true →
      (shiftIter0Sub1 x).evalVal (iterListEnv env ((0, k) :: iters)) M₀ =
        x.evalVal (iterListEnv env ((0, k - 1) :: iters)) M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, _ => by
    cases v with
    | iter idx =>
      cases idx with
      | zero =>
        simp only [shiftIter0Sub1, SymTerm.evalVal, iterListEnv, List.lookup, beq_self_eq_true,
          Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
          ↓reduceIte, Fn2.eval, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
          Option.map_some, Option.some.injEq, Val.int.injEq]
        omega
      | succ _ => simp [shiftIter0Sub1, SymTerm.evalVal, iterListEnv, List.lookup]
    | _ => rfl
  | .app1 f a, h => by
    simp only [shiftIter0Safe] at h
    simp only [shiftIter0Sub1, SymTerm.evalVal, evalVal_shiftIter0Sub1 env M₀ iters hk h]
  | .app2 f a b, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    simp only [shiftIter0Sub1, SymTerm.evalVal,
      evalVal_shiftIter0Sub1 env M₀ iters hk h.1, evalVal_shiftIter0Sub1 env M₀ iters hk h.2]
    cases a.evalVal (iterListEnv env ((0, k - 1) :: iters)) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (iterListEnv env ((0, k - 1) :: iters)) M₀ with
      | none => rfl
      | some vb =>
        cases f with
        | initElem tr w =>
          cases va <;> cases vb <;> try rfl
        | carried _ _ _ | cutValue _ _ | readOf _ _ _ =>
          cases va <;> cases vb <;> rfl
        | _ => cases va <;> cases vb <;> rfl
  | .app3 f a b c, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    cases f <;> try simp [isNoEnvFn3] at hf
    all_goals simp only [shiftIter0Sub1, SymTerm.evalVal,
      evalVal_shiftIter0Sub1 env M₀ iters hk ha,
      evalVal_shiftIter0Sub1 env M₀ iters hk hb,
      evalVal_shiftIter0Sub1 env M₀ iters hk hc]

private theorem evalInt_shiftIter0Sub1 (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {k : Nat} (hk : 1 ≤ k) {x : SymTerm} (hx : shiftIter0Safe x = true) :
    evalInt (iterListEnv env ((0, k) :: iters)) M₀ (shiftIter0Sub1 x) =
      evalInt (iterListEnv env ((0, k - 1) :: iters)) M₀ x := by
  unfold evalInt; rw [evalVal_shiftIter0Sub1 env M₀ iters hk hx]

private theorem evalInt_pbin_and_intro {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {g₁ g₂ : SymTerm}
    (h1 : evalInt env M₀ g₁ = some 1) (h2 : evalInt env M₀ g₂ = some 1) :
    evalInt env M₀ (.app2 (.pbin .and) g₁ g₂) = some 1 := by
  unfold evalInt at h1 h2 ⊢
  cases hv1 : g₁.evalVal env M₀ with
  | none => rw [hv1] at h1; cases h1
  | some v1 =>
    cases v1 with
    | int z1 =>
      rw [hv1] at h1; simp only [Option.some.injEq] at h1; subst h1
      cases hv2 : g₂.evalVal env M₀ with
      | none => rw [hv2] at h2; cases h2
      | some v2 =>
        cases v2 with
        | int z2 =>
          rw [hv2] at h2; simp only [Option.some.injEq] at h2; subst h2
          simp [SymTerm.evalVal, hv1, hv2, Fn2.evalVal, Fn2.isData, Fn2.eval]
        | _ => rw [hv2] at h2; cases h2
    | _ => rw [hv1] at h1; cases h1

/-- Guard entailment from a top-level guard `w` to a loop-body `k = 0` guard `gWt` (at `iter 0 = 0`). -/
def guardImpliesAtIter0 (w : SymTerm) : SymTerm → Bool
  | .app2 (.pbin .and) g₁ g₂ => guardImpliesAtIter0 w g₁ && guardImpliesAtIter0 w g₂
  | .app2 (.zcmp .eq) (.var (.iter 0)) (.const 0) => true
  | g => noIterOrPartVar g && guardImplies w g

private theorem evalInt_guardImpliesAtIter0 {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p : Nat} {it : List (Nat × Nat)} {w : SymTerm}
    (hw : evalInt (accessValEnv cuts L cid t p it) M₀ w = some 1) :
    ∀ {g : SymTerm}, guardImpliesAtIter0 w g = true →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g = some 1 := by
  have fall : ∀ {g : SymTerm}, noIterOrPartVar g = true → guardImplies w g = true →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g = some 1 := by
    intro g hno himp
    have h1 := evalInt_guardImplies himp hw
    rw [evalInt_access_to_thread_noIterOrPart hno] at h1
    have h2 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g =
        evalInt (cutThreadEnv cuts L cid t) M₀ g := by
      unfold evalInt
      rw [evalVal_noIterOrPartVar (env₂ := cutThreadEnv cuts L cid t) (fun v h1 h2 => by
        cases v with
        | iter d => exact absurd rfl (h1 d)
        | accessPart => exact absurd rfl h2
        | _ => rfl) hno]
    rw [h2]; exact h1
  intro g
  induction g with
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [guardImpliesAtIter0, Bool.and_eq_true] at h
        exact evalInt_pbin_and_intro (iha h.1) (ihb h.2)
      | _ => simp only [guardImpliesAtIter0, Bool.and_eq_true] at h; exact fall h.1 h.2
    | zcmp op =>
      cases op with
      | eq =>
        cases a with
        | var v =>
          cases v with
          | iter d =>
            cases d with
            | zero =>
              cases b with
              | const c =>
                by_cases hc : c = 0
                · subst hc; simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, Fn2.evalVal, Fn2.eval, Cmp.eval]
                · have hne : guardImpliesAtIter0 w (.app2 (.zcmp .eq) (.var (.iter 0)) (.const c)) =
                      (noIterOrPartVar (.app2 (.zcmp .eq) (.var (.iter 0)) (.const c)) &&
                       guardImplies w (.app2 (.zcmp .eq) (.var (.iter 0)) (.const c))) := by
                    cases c with
                    | ofNat n =>
                      cases n with
                      | zero => exact absurd rfl hc
                      | succ _ => rfl
                    | negSucc _ => rfl
                  rw [hne, Bool.and_eq_true] at h; exact fall h.1 h.2
              | _ => simp only [guardImpliesAtIter0, Bool.and_eq_true] at h; exact fall h.1 h.2
            | succ _ => simp only [guardImpliesAtIter0, Bool.and_eq_true] at h; exact fall h.1 h.2
          | _ => simp only [guardImpliesAtIter0, Bool.and_eq_true] at h; exact fall h.1 h.2
        | _ => simp only [guardImpliesAtIter0, Bool.and_eq_true] at h; exact fall h.1 h.2
      | _ => simp only [guardImpliesAtIter0, Bool.and_eq_true] at h; exact fall h.1 h.2
    | _ => simp only [guardImpliesAtIter0, Bool.and_eq_true] at h; exact fall h.1 h.2
  | _ => intro h; simp only [guardImpliesAtIter0, Bool.and_eq_true] at h; exact fall h.1 h.2

/-- Guard entailment from an iteration-`k` guard `w` to an iteration-`(k+1)` guard `gWt`. -/
def guardImpliesShift1 (w : SymTerm) : SymTerm → Bool
  | .app2 (.pbin .and) g₁ g₂ => guardImpliesShift1 w g₁ && guardImpliesShift1 w g₂
  | .app2 (.zcmp .le) (.const 1) (.var (.iter 0)) => true
  | g => shiftIter0Safe w && (guardImplies (shiftIter0Term (-1) w) g || guardImplies (shiftIter0Sub1 w) g)

private theorem evalInt_guardImpliesShift1 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {k : Nat}
    {w : SymTerm} (hw : evalInt (iterListEnv env [(0, k)]) M₀ w = some 1) :
    ∀ {g : SymTerm}, guardImpliesShift1 w g = true →
      evalInt (iterListEnv env [(0, k + 1)]) M₀ g = some 1 := by
  have fall : ∀ {g : SymTerm}, shiftIter0Safe w = true →
      (guardImplies (shiftIter0Term (-1) w) g = true ∨ guardImplies (shiftIter0Sub1 w) g = true) →
      evalInt (iterListEnv env [(0, k + 1)]) M₀ g = some 1 := by
    intro g hsh hor
    rcases hor with h1 | h2
    · have hw1 : evalInt (iterListEnv env [(0, k + 1)]) M₀ (shiftIter0Term (-Int.ofNat 1) w) = some 1 := by
        rw [evalInt_shiftIter0Term env M₀ [] (by omega : 1 ≤ k + 1) hsh]; simpa using hw
      exact evalInt_guardImplies h1 hw1
    · have hw2 : evalInt (iterListEnv env [(0, k + 1)]) M₀ (shiftIter0Sub1 w) = some 1 := by
        rw [evalInt_shiftIter0Sub1 env M₀ [] (by omega : 1 ≤ k + 1) hsh]; simpa using hw
      exact evalInt_guardImplies h2 hw2
  intro g
  induction g with
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [guardImpliesShift1, Bool.and_eq_true] at h
        exact evalInt_pbin_and_intro (iha h.1) (ihb h.2)
      | _ => simp only [guardImpliesShift1, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2
    | zcmp op =>
      cases op with
      | le =>
        cases a with
        | const c =>
          by_cases hc : c = 1
          · subst hc
            cases b with
            | var v =>
              cases v with
              | iter d =>
                cases d with
                | zero =>
                  have hle : (1 : ℤ) ≤ ((k + 1 : Nat) : ℤ) := by omega
                  simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, Fn2.evalVal, Fn2.eval, Cmp.eval, hle]
                | succ _ => simp only [guardImpliesShift1, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2
              | _ => simp only [guardImpliesShift1, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2
            | _ => simp only [guardImpliesShift1, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2
          · have hne : guardImpliesShift1 w (.app2 (.zcmp .le) (.const c) b) =
                (shiftIter0Safe w && (guardImplies (shiftIter0Term (-1) w) (.app2 (.zcmp .le) (.const c) b) ||
                  guardImplies (shiftIter0Sub1 w) (.app2 (.zcmp .le) (.const c) b))) := by
              cases c with
              | ofNat n => cases n with | zero => rfl | succ n' => cases n' with | zero => exact absurd rfl hc | succ _ => rfl
              | negSucc _ => rfl
            rw [hne, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2
        | _ => simp only [guardImpliesShift1, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2
      | _ => simp only [guardImpliesShift1, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2
    | _ => simp only [guardImpliesShift1, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2
  | _ => intro h; simp only [guardImpliesShift1, Bool.and_eq_true, Bool.or_eq_true] at h; exact fall h.1 h.2

/-- Check if two guards contradict at the same `(t, iters)` (scanning rightmost conjuncts first). -/
def guardsContradictSameTidIter (g₁ g₂ : SymTerm) : Bool :=
  let cs₁ := (guardConjuncts g₁).reverse
  let cs₂ := (guardConjuncts g₂).reverse
  cs₁.any (fun p => noPartVar p && cs₂.any (fun q => symTermEq q (.app1 .pnot p))) ||
  cs₂.any (fun p => noPartVar p && cs₁.any (fun q => symTermEq q (.app1 .pnot p)))

/-- Check if two guards contradict at the same `t` (scanning rightmost conjuncts first). -/
def guardsContradictSameTidRev (g₁ g₂ : SymTerm) : Bool :=
  let cs₁ := (guardConjuncts g₁).reverse
  let cs₂ := (guardConjuncts g₂).reverse
  cs₁.any (fun p => noIterOrPartVar p && cs₂.any (fun q => symTermEq q (.app1 .pnot p))) ||
  cs₂.any (fun p => noIterOrPartVar p && cs₁.any (fun q => symTermEq q (.app1 .pnot p)))

theorem guardsContradictSameTidIter_sound {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p₁ p₂ : Nat} {it : List (Nat × Nat)} {g₁ g₂ : SymTerm}
    (hchk : guardsContradictSameTidIter g₁ g₂ = true)
    (h₁ : g₁.evalVal (accessValEnv cuts L cid t p₁ it) M₀ = some (.int 1))
    (h₂ : g₂.evalVal (accessValEnv cuts L cid t p₂ it) M₀ = some (.int 1)) : False := by
  have hi₁ : evalInt (accessValEnv cuts L cid t p₁ it) M₀ g₁ = some 1 := by unfold evalInt; rw [h₁]
  have hi₂ : evalInt (accessValEnv cuts L cid t p₂ it) M₀ g₂ = some 1 := by unfold evalInt; rw [h₂]
  have contra : ∀ {x : SymTerm} {e₁ e₂ : Var → Option (Val 𝕜)},
      (∀ v, v ≠ .accessPart → e₁ v = e₂ v) → noPartVar x = true →
      evalInt e₁ M₀ x = some 1 → evalInt e₂ M₀ (.app1 .pnot x) = some 1 → False := by
    intro x e₁ e₂ henv hnp hx1 hnx1
    have hval := evalVal_noPartVar (M₀ := M₀) henv hnp
    unfold evalInt at hx1 hnx1
    cases hv : x.evalVal e₁ M₀ with
    | none => rw [hv] at hx1; cases hx1
    | some v =>
      cases v with
      | int z =>
        rw [hv] at hx1; simp only [Option.some.injEq] at hx1; subst hx1
        simp only [SymTerm.evalVal, ← hval, hv, Option.bind_some, Fn1.evalVal, Fn1.eval] at hnx1
        cases hnx1
      | _ => rw [hv] at hx1; cases hx1
  unfold guardsContradictSameTidIter at hchk
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_reverse] at hchk
  rcases hchk with ⟨p, hpM, hnp, q, hqM, heq⟩ | ⟨p, hpM, hnp, q, hqM, heq⟩
  · have hq := (symTermEq_iff _ _).mp heq; subst hq
    exact contra (fun v hv => by cases v <;> first | rfl | exact absurd rfl hv) hnp
      (evalInt_guardConjuncts hi₁ p hpM) (evalInt_guardConjuncts hi₂ _ hqM)
  · have hq := (symTermEq_iff _ _).mp heq; subst hq
    exact contra (fun v hv => by cases v <;> first | rfl | exact absurd rfl hv) hnp
      (evalInt_guardConjuncts hi₂ p hpM) (evalInt_guardConjuncts hi₁ _ hqM)

private theorem guardsContradictSameTidRev_sound {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p₁ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)} {g₁ g₂ : SymTerm}
    (hchk : guardsContradictSameTidRev g₁ g₂ = true)
    (h₁ : g₁.evalVal (accessValEnv cuts L cid t p₁ it₁) M₀ = some (.int 1))
    (h₂ : g₂.evalVal (accessValEnv cuts L cid t p₂ it₂) M₀ = some (.int 1)) : False := by
  have hstd : guardsContradictSameTid g₁ g₂ = true := by
    unfold guardsContradictSameTidRev at hchk
    unfold guardsContradictSameTid
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_reverse] at hchk ⊢
    exact hchk
  exact guardsContradictSameTid_sound hstd h₁ h₂

/-- Whether `e` has an integer-only root (`add`/`sub`/`mulLo`/`min`/`max`), guaranteeing any `some v` is `.int _`. -/
def isIntRootTerm : SymTerm → Bool
  | .app2 (.ibin .add _) _ _ | .app2 (.ibin .sub _) _ _ | .app2 (.ibin .mulLo _) _ _
  | .app2 (.ibin .min _) _ _ | .app2 (.ibin .max _) _ _ => true
  | _ => false

/-- Check that `e` can only evaluate to `Val.int`, given that every `(off, w) ∈ intParams`
is bound to an integer in `L.param`. -/
def isIntRootOrParam (intParams : List (Nat × Width)) : SymTerm → Bool
  | .var (.param off w) => intParams.any (fun p => p.1 == off && p.2 == w)
  | .app3 .selp _ a b => isIntRootOrParam intParams a && isIntRootOrParam intParams b
  | e => isIntRootTerm e

/-- Extract known-integer parameter leaves and integer-root (or known-integer-param / `selp`
thereof) operands of top-level `setp` / `pnot (setp ...)` guard conjuncts. -/
def guardSetpIntLeavesWithParams (intParams : List (Nat × Width)) (g : SymTerm) : List SymTerm :=
  intParams.map (fun p => .var (.param p.1 p.2)) ++
  (guardConjuncts g).flatMap fun c =>
    match c with
    | .app2 (.setp _ _) a b =>
      (if isIntRootOrParam intParams a then [a] else []) ++
      (if isIntRootOrParam intParams b then [b] else [])
    | .app1 .pnot (.app2 (.setp _ _) a b) =>
      (if isIntRootOrParam intParams a then [a] else []) ++
      (if isIntRootOrParam intParams b then [b] else [])
    | _ => []

/-- Extract integer-root operands of top-level `setp` / `pnot (setp ...)` guard conjuncts. -/
def guardSetpIntLeaves (g : SymTerm) : List SymTerm :=
  guardSetpIntLeavesWithParams [] g

/-- Check that `e` is built from `intLeaves` and integer constants using total PTX integer ops.
Structurally recursive on `SymTerm` so kernel `decide` reduces it directly without `WellFounded.fix`. -/
def isTotalIntFrom (intLeaves : List SymTerm) : SymTerm → Bool
  | .const _ => true
  | .unknown => intLeaves.any (symTermEq .unknown)
  | .var v => intLeaves.any (symTermEq (.var v))
  | .app1 f a =>
    intLeaves.any (symTermEq (.app1 f a)) ||
    match f with
    | .cvt .. => isTotalIntFrom intLeaves a
    | _ => false
  | .app2 f a b =>
    intLeaves.any (symTermEq (.app2 f a b)) ||
    match f with
    | .ibin .div _ | .ibin .rem _ => false
    | .ibin _ _ | .shl _ | .shr _ => isTotalIntFrom intLeaves a && isTotalIntFrom intLeaves b
    | _ => false
  | .app3 f a b c => intLeaves.any (symTermEq (.app3 f a b c))

/-- Check that `e` evaluates to a 64-bit unsigned-range integer (`0 ≤ z < 2^64`) whenever `intLeaves` are integers. -/
def isW64IntExpr (intLeaves : List SymTerm) : SymTerm → Bool
  | .app2 (.ibin op t) a b =>
    (t.width == .w64) &&
    match op with
    | .div | .rem => false
    | _ => isTotalIntFrom intLeaves a && isTotalIntFrom intLeaves b
  | .app1 (.cvt _ _ _ _ .w64) a => isTotalIntFrom intLeaves a
  | _ => false

/-- General check that a loop trip-count `trips` is strictly positive (`≥ 1`) whenever `g` holds. -/
def checkLoopTripsPos (g trips : SymTerm) : Bool :=
  match trips with
  | .const c => decide (1 ≤ c)
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0) e)
      (.const 1) =>
    isW64IntExpr (guardSetpIntLeaves g) e
  | _ => false

private theorem width_pow_pos (w : Width) : (0 : ℤ) < (2 : ℤ) ^ w.bits := by
  cases w <;> decide

private theorem width_half_pow {w hw : Width} (h : w.half? = some hw) :
    (2 : ℤ) ^ hw.bits * (2 : ℤ) ^ hw.bits = (2 : ℤ) ^ w.bits ∧ (0 : ℤ) < (2 : ℤ) ^ hw.bits := by
  cases w <;> cases hw <;> simp [Width.half?] at h <;> decide

private theorem ofLanes_allInt_isInt {g : Width} :
    ∀ {fuel : Nat} {w : Width} {rs : List (Val 𝕜)} {v : Val 𝕜},
      (∀ r ∈ rs, ∃ z, r = .int z ∧ 0 ≤ z ∧ z < (2 : ℤ) ^ g.bits) →
      Val.ofLanes g fuel w rs = some v → ∃ z, v = .int z ∧ 0 ≤ z ∧ z < (2 : ℤ) ^ w.bits
  | _, w, [r], v, hall, h => by
    simp only [Val.ofLanes] at h; split_ifs at h with hwg
    subst hwg; injection h with hv; subst hv; exact hall r (List.mem_singleton.mpr rfl)
  | 0, w, [], v, _, h => by simp [Val.ofLanes] at h
  | 0, w, _ :: _ :: _, v, _, h => by simp [Val.ofLanes] at h
  | fuel + 1, w, [], v, hall, h => by
    simp only [Val.ofLanes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨hw, hhw, hrest⟩ := h
    cases hl : Val.ofLanes g fuel hw ([] : List (Val 𝕜)) with
    | none => simp [hl] at hrest
    | some vlo =>
      obtain ⟨zlo, rfl, _, _⟩ := ofLanes_allInt_isInt (fun r hr => by cases hr) hl
      simp [hl, Option.pure_def] at hrest
      obtain ⟨hpow, hpos⟩ := width_half_pow hhw
      have h1 := Int.emod_nonneg zlo (by omega : (2 : ℤ) ^ hw.bits ≠ 0)
      have h2 := Int.emod_lt_of_pos zlo hpos
      exact ⟨_, hrest.symm, by nlinarith, by nlinarith⟩
  | fuel + 1, w, a :: b :: rest, v, hall, h => by
    simp only [Val.ofLanes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨hw, hhw, hrest⟩ := h
    set ls := a :: b :: rest
    set n := ls.length / 2
    cases hl : Val.ofLanes g fuel hw (ls.take n) with
    | none => simp [hl] at hrest
    | some vlo =>
      cases hr : Val.ofLanes g fuel hw (ls.drop n) with
      | none => simp [hl, hr] at hrest
      | some vhi =>
        obtain ⟨zlo, rfl, _, _⟩ := ofLanes_allInt_isInt (fun r hrm => hall r (List.mem_of_mem_take hrm)) hl
        obtain ⟨zhi, rfl, _, _⟩ := ofLanes_allInt_isInt (fun r hrm => hall r (List.mem_of_mem_drop hrm)) hr
        simp [hl, hr, Option.pure_def] at hrest
        obtain ⟨hpow, hpos⟩ := width_half_pow hhw
        have h1 := Int.emod_nonneg zlo (by omega : (2 : ℤ) ^ hw.bits ≠ 0)
        have h2 := Int.emod_lt_of_pos zlo hpos
        have h3 := Int.emod_nonneg zhi (by omega : (2 : ℤ) ^ hw.bits ≠ 0)
        have h4 := Int.emod_lt_of_pos zhi hpos
        exact ⟨_, hrest.symm, by nlinarith, by nlinarith⟩

private theorem mapM_laneLogic_arith_isInt {op : IBin} {g : Width}
    (hop : op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .min ∨ op = .max) :
    ∀ {ps : List (Val 𝕜 × Val 𝕜)} {rs : List (Val 𝕜)},
      ps.mapM (fun p => laneLogic op g p.1 p.2) = some rs →
      ∀ r ∈ rs, ∃ z, r = .int z ∧ 0 ≤ z ∧ z < (2 : ℤ) ^ g.bits
  | [], rs, h, r, hr => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; cases hr
  | (u, v) :: ps, rs, h, r, hr => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨r0, hr0, rs', hrs', rfl⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have hpos := width_pow_pos g
      rcases hop with rfl | rfl | rfl | rfl | rfl <;>
        cases u <;> cases v <;> simp [laneLogic, floatMask, IBin.eval] at hr0
      all_goals
        (obtain ⟨w, _, rfl⟩ := hr0
         exact ⟨_, rfl, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpos⟩)
    · exact mapM_laneLogic_arith_isInt hop hrs' r hr'

private theorem laneBin_arith_isInt {op : IBin}
    (hop : op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .min ∨ op = .max)
    {w : Width} {u v r : Val 𝕜} (h : laneBin op w u v = some r) :
    ∃ z, r = .int z ∧ 0 ≤ z ∧ z < (2 : ℤ) ^ w.bits := by
  unfold laneBin at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨g, _, ls, _, ms, _, rs, hrs, hof⟩ := h
  exact ofLanes_allInt_isInt (mapM_laneLogic_arith_isInt hop hrs) hof

private theorem scratch_ibin_arith_isInt {op : IBin} {ty : ITy}
    (hop : op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .min ∨ op = .max)
    {u v res : Val 𝕜}
    (h : Scratch.run (.ibin op ty ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits ty.width) 0 [u, v] = some res) :
    ∃ z, res = .int z ∧ 0 ≤ z ∧ z < (2 : ℤ) ^ ty.width.bits := by
  have hneOr : op ≠ .or := by rcases hop with rfl | rfl | rfl | rfl | rfl <;> decide
  have he1 : (Scratch.thread [u, v]).eval (τ := Ty.bits ty.width) (Scratch.r 1) = u := by
    cases ty.width <;> rfl
  have he2 : (Scratch.thread [u, v]).eval (τ := Ty.bits ty.width) (Scratch.r 2) = v := by
    cases ty.width <;> rfl
  have hget : ∀ (r : Val 𝕜), (((Scratch.thread [u, v]).set (τ := Ty.bits ty.width) ⟨0⟩ r).next.regs.get (τ := Ty.bits ty.width) ⟨0⟩) = r := by
    intro r; cases ty.width <;> rfl
  unfold Scratch.run at h
  simp only [exec, he1, he2, hneOr, ↓reduceIte, withIntOr, withSome] at h
  cases hu : u.bits? ty.width with
  | none =>
    rw [hu] at h
    cases hl : laneBin op ty.width u v with
    | none => rw [hl] at h; cases u <;> cases v <;> simp at h
    | some lr =>
      rw [hl] at h
      have hres : lr = res := by cases u <;> cases v <;> simp [hget] at h <;> exact h
      subst hres; exact laneBin_arith_isInt hop hl
  | some x =>
    rw [hu] at h
    cases hv : v.bits? ty.width with
    | none =>
      rw [hv] at h
      cases hl : laneBin op ty.width u v with
      | none => rw [hl] at h; cases u <;> cases v <;> simp at h
      | some lr =>
        rw [hl] at h
        have hres : lr = res := by cases u <;> cases v <;> simp [hget] at h <;> exact h
        subst hres; exact laneBin_arith_isInt hop hl
    | some y =>
      rw [hv] at h; dsimp only at h
      cases hev : op.eval ty (ty.read x) (ty.read y) with
      | none => rw [hev] at h; cases u <;> cases v <;> simp at h
      | some z =>
        rw [hev] at h
        have hres : Val.int (z % 2 ^ ty.width.bits) = res := by
          cases u <;> cases v <;> simp [Thread.setInt, hget] at h <;> exact h
        have hpos := width_pow_pos ty.width
        exact ⟨_, hres.symm, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpos⟩

private theorem evalVal_isIntRootTerm {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v : Val 𝕜} (hr : isIntRootTerm x = true) (hv : x.evalVal env M₀ = some v) :
    ∃ z, v = .int z := by
  cases x with
  | app2 f a b =>
    cases f with
    | ibin op ty =>
      have hop : op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .min ∨ op = .max := by
        cases op <;> simp [isIntRootTerm] at hr ⊢
      cases ha : a.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, ha] at hv
      | some va =>
        cases hb : b.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, ha, hb] at hv
        | some vb =>
          simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some] at hv
          cases va with
          | int za =>
            cases vb with
            | int zb =>
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_eq_some_iff] at hv
              obtain ⟨z, _, rfl⟩ := hv; exact ⟨z, rfl⟩
            | num _ _ | pair _ _ => exact ⟨_, (scratch_ibin_arith_isInt hop hv).choose_spec.1⟩
          | num _ _ | pair _ _ => exact ⟨_, (scratch_ibin_arith_isInt hop hv).choose_spec.1⟩
    | _ => cases hr
  | _ => cases hr

def isW32IntRootTerm : SymTerm → Bool
  | .app2 (.ibin .add ty) _ _ | .app2 (.ibin .sub ty) _ _ | .app2 (.ibin .mulLo ty) _ _
  | .app2 (.ibin .min ty) _ _ | .app2 (.ibin .max ty) _ _ => ty.width == .w32
  | _ => false

theorem evalVal_isW32IntRootTerm {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v : Val 𝕜} (hr : isW32IntRootTerm x = true) (hv : x.evalVal env M₀ = some v) :
    ∃ z, v = .int z ∧ 0 ≤ z ∧ z < 4294967296 := by
  cases x with
  | app2 f a b =>
    cases f with
    | ibin op ty =>
      have ⟨hop, hw⟩ : (op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .min ∨ op = .max) ∧ ty.width = .w32 := by
        cases op <;> simp [isW32IntRootTerm, beq_iff_eq] at hr ⊢ <;> exact hr
      cases ha : a.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, ha] at hv
      | some va =>
        cases hb : b.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, ha, hb] at hv
        | some vb =>
          simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some] at hv
          cases va with
          | int za =>
            cases vb with
            | int zb =>
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_eq_some_iff] at hv
              obtain ⟨z, hz, rfl⟩ := hv
              rcases hop with rfl | rfl | rfl | rfl | rfl <;>
                simp only [IBin.eval, hw, Width.bits, Option.some.injEq] at hz <;>
                obtain ⟨_, _, rfl⟩ := hz
              all_goals exact ⟨_, rfl, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
            | num _ _ | pair _ _ =>
              obtain ⟨z, hz, h1, h2⟩ := scratch_ibin_arith_isInt hop hv
              rw [hw] at h2; exact ⟨z, hz, h1, h2⟩
          | num _ _ | pair _ _ =>
            obtain ⟨z, hz, h1, h2⟩ := scratch_ibin_arith_isInt hop hv
            rw [hw] at h2; exact ⟨z, hz, h1, h2⟩
    | _ => cases hr
  | _ => cases hr

private theorem evalVal_setp_args_some {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {cmp : Cmp} {ty : ITy} {a b : SymTerm} {v : Val 𝕜}
    (h : (SymTerm.app2 (.setp cmp ty) a b).evalVal env M₀ = some v) :
    (∃ va, a.evalVal env M₀ = some va) ∧ (∃ vb, b.evalVal env M₀ = some vb) := by
  cases ha : a.evalVal env M₀ with
  | none => simp [SymTerm.evalVal, ha] at h
  | some va =>
    cases hb : b.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, ha, hb] at h
    | some vb => exact ⟨⟨va, rfl⟩, ⟨vb, rfl⟩⟩

/-- Check whether guard `w` entails atomic loop guard `g` via signed 32-bit predecessor shift:
`¬(u + c₁ ≤_s32 b)` or `(u + c₁ >_s32 b)` unconditionally entails `¬(u + (c₁ - 1) <_s32 b)`
for 32-bit integer root terms `u, b` (since `b ≥ -2^31` prevents underflow of `x₁ - 1`). -/
def guardImpliesPredShift (w g : SymTerm) : Bool :=
  match w with
  | .app2 (.pbin .and) w₁ w₂ => guardImpliesPredShift w₁ g || guardImpliesPredShift w₂ g
  | .app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) u₁ (.const c₁)) b₁) =>
    match g with
    | .app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) u₂ (.const c₂)) b₂) =>
      symTermEq u₁ u₂ && symTermEq b₁ b₂ && isW32IntRootTerm u₁ && isW32IntRootTerm b₁ &&
      ((c₁ - 1) % 4294967296 == c₂ % 4294967296)
    | _ => false
  | .app2 (.setp .gt { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) u₁ (.const c₁)) b₁ =>
    match g with
    | .app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) u₂ (.const c₂)) b₂) =>
      symTermEq u₁ u₂ && symTermEq b₁ b₂ && isW32IntRootTerm u₁ && isW32IntRootTerm b₁ &&
      ((c₁ - 1) % 4294967296 == c₂ % 4294967296)
    | _ => false
  | _ => false

/-- Check that guard `w` entails loop guard `g` (via `guardImplies` or `guardImpliesPredShift`). -/
def guardImpliesLoop (w : SymTerm) : SymTerm → Bool
  | .const c => if c == 1 then true else guardImplies w (.const c)
  | .app2 (.pbin .and) g₁ g₂ =>
    if symTermEq w (.app2 (.pbin .and) g₁ g₂) then true
    else guardImpliesLoop w g₁ && guardImpliesLoop w g₂
  | g => guardImplies w g || guardImpliesPredShift w g

private theorem s32PredShift_eval {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {u b : SymTerm} {c₁ c₂ : ℤ}
    (huR : isW32IntRootTerm u = true) (hbR : isW32IntRootTerm b = true)
    (hc : (c₁ - 1) % 4294967296 = c₂ % 4294967296)
    {zu zb : ℤ}
    (hu : u.evalVal env M₀ = some (.int zu))
    (hb : b.evalVal env M₀ = some (.int zb))
    (hlt : toSigned .w32 zb < toSigned .w32 ((toSigned .w32 zu + toSigned .w32 c₁) % 4294967296)) :
    evalInt env M₀ (.app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) u (.const c₂)) b)) = some 1 := by
  obtain ⟨zu', hzu', _, _⟩ := evalVal_isW32IntRootTerm huR hu
  obtain ⟨zb', hzb', hzb0, hzb1⟩ := evalVal_isW32IntRootTerm hbR hb
  injection hzu' with hzuE; subst hzuE
  injection hzb' with hzbE; subst hzbE
  set x₁ : ℤ := (toSigned .w32 zu + toSigned .w32 c₁) % 4294967296
  set x₂ : ℤ := (toSigned .w32 zu + toSigned .w32 c₂) % 4294967296
  have hx1_0 : 0 ≤ x₁ := Int.emod_nonneg _ (by decide)
  have hx1_1 : x₁ < 4294967296 := Int.emod_lt_of_pos _ (by decide)
  have hts_mod : ∀ z : ℤ, toSigned .w32 z % 4294967296 = z % 4294967296 := fun z => by
    unfold toSigned; simp only [Width.bits]
    rw [show (2 : ℤ) ^ 32 = 4294967296 by decide]
    by_cases h : (2 : ℤ) ^ (32 - 1) ≤ z
    · simp only [h, ↓reduceIte]; exact Int.sub_emod_right z 4294967296
    · simp only [h, ↓reduceIte]
  have hx2_mod : x₂ = (x₁ - 1) % 4294967296 := by
    dsimp only [x₂, x₁]
    calc (toSigned .w32 zu + toSigned .w32 c₂) % 4294967296
        = (toSigned .w32 zu % 4294967296 + toSigned .w32 c₂ % 4294967296) % 4294967296 := Int.add_emod _ _ _
      _ = (zu % 4294967296 + c₂ % 4294967296) % 4294967296 := by rw [hts_mod zu, hts_mod c₂]
      _ = (zu % 4294967296 + (c₁ - 1) % 4294967296) % 4294967296 := by rw [← hc]
      _ = (zu + (c₁ - 1)) % 4294967296 := (Int.add_emod _ _ _).symm
      _ = ((zu + c₁) - 1) % 4294967296 := by congr 1; omega
      _ = ((zu + c₁) % 4294967296 - 1 % 4294967296) % 4294967296 := Int.sub_emod _ _ _
      _ = ((zu % 4294967296 + c₁ % 4294967296) % 4294967296 - 1 % 4294967296) % 4294967296 := by rw [Int.add_emod]
      _ = ((toSigned .w32 zu % 4294967296 + toSigned .w32 c₁ % 4294967296) % 4294967296 - 1 % 4294967296) % 4294967296 := by rw [← hts_mod zu, ← hts_mod c₁]
      _ = ((toSigned .w32 zu + toSigned .w32 c₁) % 4294967296 - 1 % 4294967296) % 4294967296 := by rw [← Int.add_emod]
      _ = (((toSigned .w32 zu + toSigned .w32 c₁) % 4294967296) % 4294967296 - 1 % 4294967296) % 4294967296 := by rw [Int.emod_emod]
      _ = ((toSigned .w32 zu + toSigned .w32 c₁) % 4294967296 - 1) % 4294967296 := (Int.sub_emod _ _ _).symm
  have hts_eq : toSigned .w32 x₂ = toSigned .w32 x₁ - 1 := by
    unfold toSigned at hlt ⊢; simp only [Width.bits] at hlt ⊢
    by_cases hx1z : x₁ = 0
    · rw [hx1z] at hx2_mod ⊢
      have hx2v : x₂ = 4294967295 := by rw [hx2_mod]; decide
      rw [hx2v]; decide
    · have hx2v : x₂ = x₁ - 1 := by rw [hx2_mod, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hx2v]; split_ifs at hlt ⊢ <;> omega
  have hnotLt : ¬(toSigned .w32 x₂ < toSigned .w32 zb) := by omega
  unfold evalInt
  simp only [SymTerm.evalVal, hu, hb, Option.bind_eq_bind, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    ITy.read, Cmp.eval, Width.bits, Fn1.evalVal, Fn1.isData, Fn1.eval, Option.map_some]
  rw [show (2 : ℤ) ^ 32 = 4294967296 by decide]
  change some (1 - if decide (toSigned .w32 x₂ < toSigned .w32 zb) = true then (1 : ℤ) else 0) = some 1
  simp [hnotLt]

private theorem evalInt_guardImpliesPredShift {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {g : SymTerm} :
    ∀ {w : SymTerm}, guardImpliesPredShift w g = true →
      evalInt env M₀ w = some 1 → evalInt env M₀ g = some 1
  | w, himp, hw => by
    unfold guardImpliesPredShift at himp
    split at himp
    · rename_i w₁ w₂
      have ⟨hw₁, hw₂⟩ : evalInt env M₀ w₁ = some 1 ∧ evalInt env M₀ w₂ = some 1 := by
        unfold evalInt at hw ⊢
        cases h1 : w₁.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, h1] at hw
        | some v1 =>
          cases h2 : w₂.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, h1, h2] at hw
          | some v2 =>
            simp only [SymTerm.evalVal, h1, h2, Option.bind_eq_bind, Option.bind_some] at hw
            cases v1 with
            | int z1 =>
              cases v2 with
              | int z2 =>
                simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                  Option.map_some] at hw
                split_ifs at hw with hc
                · simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  rw [hc.1, hc.2]; exact ⟨rfl, rfl⟩
                · simp at hw
              | num _ _ | pair _ _ =>
                simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next,
                  Thread.eval, Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set,
                  PtxSem.Semantics.upd] at hw
            | num _ _ | pair _ _ =>
              simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next,
                Thread.eval, Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set,
                PtxSem.Semantics.upd] at hw
      rcases Bool.or_eq_true_iff.mp himp with h₁ | h₂
      · exact evalInt_guardImpliesPredShift h₁ hw₁
      · exact evalInt_guardImpliesPredShift h₂ hw₂
    · rename_i u₁ c₁ b₁
      split at himp
      · rename_i u₂ c₂ b₂
        simp only [Bool.and_eq_true, symTermEq_iff, beq_iff_eq] at himp
        obtain ⟨⟨⟨⟨rfl, rfl⟩, huR⟩, hbR⟩, hc⟩ := himp
        cases hu : u₁.evalVal env M₀ with
        | none => unfold evalInt at hw; simp [SymTerm.evalVal, hu] at hw
        | some vu =>
          obtain ⟨zu, rfl, _, _⟩ := evalVal_isW32IntRootTerm huR hu
          cases hb : b₁.evalVal env M₀ with
          | none => unfold evalInt at hw; simp [SymTerm.evalVal, hu, hb] at hw
          | some vb =>
            obtain ⟨zb, rfl, _, _⟩ := evalVal_isW32IntRootTerm hbR hb
            unfold evalInt at hw
            simp only [SymTerm.evalVal, hu, hb, Option.bind_eq_bind, Option.bind_some,
              Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
              ITy.read, Cmp.eval, Width.bits, Fn1.evalVal, Fn1.isData, Fn1.eval,
              Option.map_some, Option.some.injEq] at hw
            have hlt : toSigned .w32 zb < toSigned .w32 ((toSigned .w32 zu + toSigned .w32 c₁) % 4294967296) := by
              by_contra hle
              have hle' : toSigned .w32 ((toSigned .w32 zu + toSigned .w32 c₁) % 4294967296) ≤ toSigned .w32 zb := by omega
              simp [hle'] at hw
            exact s32PredShift_eval huR hbR hc hu hb hlt
      · cases himp
    · rename_i u₁ c₁ b₁
      split at himp
      · rename_i u₂ c₂ b₂
        simp only [Bool.and_eq_true, symTermEq_iff, beq_iff_eq] at himp
        obtain ⟨⟨⟨⟨rfl, rfl⟩, huR⟩, hbR⟩, hc⟩ := himp
        cases hu : u₁.evalVal env M₀ with
        | none => unfold evalInt at hw; simp [SymTerm.evalVal, hu] at hw
        | some vu =>
          obtain ⟨zu, rfl, _, _⟩ := evalVal_isW32IntRootTerm huR hu
          cases hb : b₁.evalVal env M₀ with
          | none => unfold evalInt at hw; simp [SymTerm.evalVal, hu, hb] at hw
          | some vb =>
            obtain ⟨zb, rfl, _, _⟩ := evalVal_isW32IntRootTerm hbR hb
            unfold evalInt at hw
            simp only [SymTerm.evalVal, hu, hb, Option.bind_eq_bind, Option.bind_some,
              Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
              ITy.read, Cmp.eval, Width.bits, Option.map_some, Option.some.injEq] at hw
            have hlt : toSigned .w32 zb < toSigned .w32 ((toSigned .w32 zu + toSigned .w32 c₁) % 4294967296) := by
              by_contra hle; simp [hle] at hw
            exact s32PredShift_eval huR hbR hc hu hb hlt
      · cases himp
    · cases himp

theorem evalInt_guardImpliesLoop {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {w g : SymTerm}, guardImpliesLoop w g = true →
      evalInt env M₀ w = some 1 → evalInt env M₀ g = some 1 := by
  intro w g
  induction g with
  | app2 fg g₁ g₂ ih₁ ih₂ =>
    intro himp hw
    cases fg with
    | pbin opg =>
      cases opg with
      | and =>
        simp only [guardImpliesLoop] at himp
        split_ifs at himp with heq
        · rw [(symTermEq_iff _ _).mp heq] at hw; exact hw
        · simp only [Bool.and_eq_true] at himp
          have h1 := ih₁ himp.1 hw
          have h2 := ih₂ himp.2 hw
          unfold evalInt at h1 h2 ⊢
          cases ha : g₁.evalVal env M₀ with
          | none => rw [ha] at h1; cases h1
          | some va =>
            rw [ha] at h1
            cases va with
            | int za =>
              simp only [Option.some.injEq] at h1; subst h1
              cases hb : g₂.evalVal env M₀ with
              | none => rw [hb] at h2; cases h2
              | some vb =>
                rw [hb] at h2
                cases vb with
                | int zb =>
                  simp only [Option.some.injEq] at h2; subst h2
                  simp [SymTerm.evalVal, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval]
                | num _ _ | pair _ _ => cases h2
            | num _ _ | pair _ _ => cases h1
      | or | xor =>
        simp only [guardImpliesLoop] at himp
        rcases Bool.or_eq_true_iff.mp himp with h1 | h2
        · exact evalInt_guardImplies h1 hw
        · exact evalInt_guardImpliesPredShift h2 hw
    | _ =>
      simp only [guardImpliesLoop] at himp
      rcases Bool.or_eq_true_iff.mp himp with h1 | h2
      · exact evalInt_guardImplies h1 hw
      · exact evalInt_guardImpliesPredShift h2 hw
  | const c =>
    intro himp hw
    by_cases hc : c = 1
    · subst hc; rfl
    · have h1 : guardImplies w (.const c) = true := by simpa [guardImpliesLoop, hc] using himp
      exact evalInt_guardImplies h1 hw
  | var _ | unknown | app1 _ _ | app3 _ _ _ _ =>
    intro himp hw
    simp only [guardImpliesLoop] at himp
    rcases Bool.or_eq_true_iff.mp himp with h1 | h2
    · exact evalInt_guardImplies h1 hw
    · exact evalInt_guardImpliesPredShift h2 hw

theorem evalVal_isIntRootOrParam {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {intParams : List (Nat × Width)}
    (hp : ∀ p ∈ intParams, ∃ z, env (.param p.1 p.2) = some (.int z)) :
    ∀ {x : SymTerm} {v : Val 𝕜},
      isIntRootOrParam intParams x = true → x.evalVal env M₀ = some v → ∃ z, v = .int z := by
  intro x
  induction x with
  | var vr =>
    intro v hr hv
    cases vr with
    | param off w =>
      simp only [isIntRootOrParam, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨⟨o, w'⟩, hmem, rfl, rfl⟩ := hr
      obtain ⟨z, hz⟩ := hp _ hmem
      simp only [SymTerm.evalVal] at hv
      rw [hz] at hv; cases hv; exact ⟨z, rfl⟩
    | _ => exact evalVal_isIntRootTerm hr hv
  | app3 f c a b _ iha ihb =>
    intro v hr hv
    cases f with
    | selp =>
      simp only [isIntRootOrParam, Bool.and_eq_true] at hr
      simp only [SymTerm.evalVal] at hv
      cases hcv : c.evalVal env M₀ with
      | none => rw [hcv] at hv; cases hv
      | some vc =>
        rw [hcv] at hv; simp only [Option.bind_eq_bind, Option.bind_some] at hv
        split_ifs at hv
        · exact iha hr.1 hv
        · exact ihb hr.2 hv
    | _ => exact evalVal_isIntRootTerm hr hv
  | _ => intro v hr hv; exact evalVal_isIntRootTerm hr hv

theorem evalVal_guardSetpIntLeavesWithParams {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {intParams : List (Nat × Width)} {g : SymTerm}
    (hp : ∀ p ∈ intParams, ∃ z, env (.param p.1 p.2) = some (.int z))
    (hg : evalInt env M₀ g = some 1) :
    ∀ x ∈ guardSetpIntLeavesWithParams intParams g, ∃ z, x.evalVal env M₀ = some (.int z) := by
  intro x hx
  unfold guardSetpIntLeavesWithParams at hx
  rcases List.mem_append.mp hx with hpM | hx
  · obtain ⟨p, hpIn, rfl⟩ := List.mem_map.mp hpM
    exact hp p hpIn
  obtain ⟨c, hcM, hxc⟩ := List.mem_flatMap.mp hx
  have hc1 := evalInt_guardConjuncts hg c hcM
  unfold evalInt at hc1
  cases hcV : c.evalVal env M₀ with
  | none => rw [hcV] at hc1; cases hc1
  | some vc =>
    have fromPair : ∀ {a b : SymTerm}, (∃ va, a.evalVal env M₀ = some va) → (∃ vb, b.evalVal env M₀ = some vb) →
        x ∈ (if isIntRootOrParam intParams a then [a] else []) ++ (if isIntRootOrParam intParams b then [b] else []) →
        ∃ z, x.evalVal env M₀ = some (.int z) := by
      intro a b ⟨va, hva⟩ ⟨vb, hvb⟩ hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · split_ifs at h1 with hr
        · simp only [List.mem_singleton] at h1; subst h1
          obtain ⟨z, rfl⟩ := evalVal_isIntRootOrParam hp hr hva; exact ⟨z, hva⟩
        · cases h1
      · split_ifs at h2 with hr
        · simp only [List.mem_singleton] at h2; subst h2
          obtain ⟨z, rfl⟩ := evalVal_isIntRootOrParam hp hr hvb; exact ⟨z, hvb⟩
        · cases h2
    cases c with
    | app2 f a b =>
      cases f with
      | setp cmp ty =>
        obtain ⟨ha, hb⟩ := evalVal_setp_args_some hcV
        exact fromPair ha hb hxc
      | _ => cases hxc
    | app1 f u =>
      cases f with
      | pnot =>
        cases u with
        | app2 f2 a b =>
          cases f2 with
          | setp cmp ty =>
            cases hu : (SymTerm.app2 (.setp cmp ty) a b).evalVal env M₀ with
            | none => rw [SymTerm.evalVal, hu] at hcV; cases hcV
            | some vu =>
              obtain ⟨ha, hb⟩ := evalVal_setp_args_some hu
              exact fromPair ha hb hxc
          | _ => cases hxc
        | _ => cases hxc
      | _ => cases hxc
    | _ => cases hxc

private theorem evalVal_guardSetpIntLeaves {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {g : SymTerm}
    (hg : evalInt env M₀ g = some 1) :
    ∀ x ∈ guardSetpIntLeaves g, ∃ z, x.evalVal env M₀ = some (.int z) :=
  evalVal_guardSetpIntLeavesWithParams (fun _ h => by cases h) hg

theorem evalVal_isTotalIntFrom {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {leaves : List SymTerm}
    (hl : ∀ x ∈ leaves, ∃ z, x.evalVal env M₀ = some (.int z)) :
    ∀ {e : SymTerm}, isTotalIntFrom leaves e = true → ∃ z, e.evalVal env M₀ = some (.int z)
  | .const c, _ => ⟨c, rfl⟩
  | .unknown, h => by
    obtain ⟨x, hxM, heq⟩ := List.any_eq_true.mp h
    have hxe := (symTermEq_iff _ _).mp heq; subst hxe; exact hl _ hxM
  | .var v, h => by
    obtain ⟨x, hxM, heq⟩ := List.any_eq_true.mp h
    have hxe := (symTermEq_iff _ _).mp heq; subst hxe; exact hl _ hxM
  | .app3 f a b c, h => by
    obtain ⟨x, hxM, heq⟩ := List.any_eq_true.mp h
    have hxe := (symTermEq_iff _ _).mp heq; subst hxe; exact hl _ hxM
  | .app1 f a, h => by
    simp only [isTotalIntFrom, Bool.or_eq_true] at h
    rcases h with hmem | hrec
    · obtain ⟨x, hxM, heq⟩ := List.any_eq_true.mp hmem
      have hxe := (symTermEq_iff _ _).mp heq; subst hxe; exact hl _ hxM
    · cases f with
      | cvt ss st sd dt dw =>
        obtain ⟨za, ha⟩ := evalVal_isTotalIntFrom hl hrec
        simp only [SymTerm.evalVal, ha, Option.bind_eq_bind, Option.bind_some, Fn1.evalVal,
          Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Option.map_some]
        exact ⟨_, rfl⟩
      | _ => cases hrec
  | .app2 f a b, h => by
    simp only [isTotalIntFrom, Bool.or_eq_true] at h
    rcases h with hmem | hrec
    · obtain ⟨x, hxM, heq⟩ := List.any_eq_true.mp hmem
      have hxe := (symTermEq_iff _ _).mp heq; subst hxe; exact hl _ hxM
    · cases f with
      | ibin op ty =>
        cases op with
        | div | rem => cases hrec
        | add | sub | mulLo | mulHi | min | max | maxRelu | and | or | xor =>
          simp only [Bool.and_eq_true] at hrec
          obtain ⟨za, ha⟩ := evalVal_isTotalIntFrom hl hrec.1
          obtain ⟨zb, hb⟩ := evalVal_isTotalIntFrom hl hrec.2
          simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
            Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some]
          exact ⟨_, rfl⟩
      | shl ty =>
        simp only [Bool.and_eq_true] at hrec
        obtain ⟨za, ha⟩ := evalVal_isTotalIntFrom hl hrec.1
        obtain ⟨zb, hb⟩ := evalVal_isTotalIntFrom hl hrec.2
        simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
          Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some]
        exact ⟨_, rfl⟩
      | shr ty =>
        simp only [Bool.and_eq_true] at hrec
        obtain ⟨za, ha⟩ := evalVal_isTotalIntFrom hl hrec.1
        obtain ⟨zb, hb⟩ := evalVal_isTotalIntFrom hl hrec.2
        simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
          Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some]
        exact ⟨_, rfl⟩
      | _ => cases hrec

private theorem evalVal_isW64IntExpr {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {leaves : List SymTerm}
    (hl : ∀ x ∈ leaves, ∃ z, x.evalVal env M₀ = some (.int z))
    {e : SymTerm} (he : isW64IntExpr leaves e = true) :
    ∃ z, e.evalVal env M₀ = some (.int z) ∧ 0 ≤ z ∧ z < (2 : ℤ) ^ 64 := by
  cases e with
  | app2 f a b =>
    cases f with
    | ibin op ty =>
      cases op with
      | div | rem => simp [isW64IntExpr] at he
      | add | sub | mulLo | mulHi | min | max | maxRelu | and | or | xor =>
        simp only [isW64IntExpr, Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨hw, haOk, hbOk⟩ := he
        obtain ⟨za, ha⟩ := evalVal_isTotalIntFrom hl haOk
        obtain ⟨zb, hb⟩ := evalVal_isTotalIntFrom hl hbOk
        simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
          Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, hw, Width.bits]
        exact ⟨_, rfl, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    | _ => cases he
  | app1 f a =>
    cases f with
    | cvt ss st sd dt dw =>
      cases dw with
      | w64 =>
        simp only [isW64IntExpr] at he
        obtain ⟨za, ha⟩ := evalVal_isTotalIntFrom hl he
        simp only [SymTerm.evalVal, ha, Option.bind_eq_bind, Option.bind_some, Fn1.evalVal,
          Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Option.map_some, Width.bits]
        exact ⟨_, rfl, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      | _ => cases he
    | _ => cases he
  | _ => cases he

theorem tripsPos_of_checkLoopTripsPos {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {g trips : SymTerm} (hg : evalInt env M₀ g = some 1) (hpos : checkLoopTripsPos g trips = true) :
    0 < ((evalInt env M₀ trips).getD (0 : ℤ)).toNat := by
  unfold checkLoopTripsPos at hpos
  split at hpos
  · next c =>
    simp only [decide_eq_true_eq] at hpos
    simp only [evalInt, SymTerm.evalVal, Option.getD_some]; omega
  · next e =>
    obtain ⟨z, hz, hge0, hlt64⟩ := evalVal_isW64IntExpr (evalVal_guardSetpIntLeaves hg) hpos
    have hm : (SymTerm.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0) e).evalVal env M₀ =
        some (.int (Max.max (0 : ℤ) (toSigned .w64 z) % (2 : ℤ) ^ 64)) := by
      simp [SymTerm.evalVal, hz, Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits]
    have hts : toSigned .w64 z < (2 : ℤ) ^ 63 := by
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    set m0 : ℤ := Max.max (0 : ℤ) (toSigned .w64 z)
    have hm0Range : 0 ≤ m0 ∧ m0 < (2 : ℤ) ^ 63 := by
      have : 0 ≤ m0 := le_max_left _ _
      have : m0 < (2 : ℤ) ^ 63 := max_lt (by decide) hts
      exact ⟨‹_›, ‹_›⟩
    have hmMod : m0 % (2 : ℤ) ^ 64 = m0 := Int.emod_eq_of_lt hm0Range.1 (by omega)
    have htsm : toSigned .w64 m0 = m0 := by
      unfold toSigned; simp only [Width.bits]; split_ifs with h <;> omega
    have hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0) e) (.const 1)).evalVal env M₀ =
        some (.int ((m0 + 1) % (2 : ℤ) ^ 64)) := by
      rw [SymTerm.evalVal, hm, hmMod]
      simp [SymTerm.evalVal, Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits]
      split_ifs <;> omega
    have haddMod : (m0 + 1) % (2 : ℤ) ^ 64 = m0 + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    unfold evalInt; rw [hadd, haddMod]; simp only [Option.getD_some]; omega
  · cases hpos

def matchNotLeAddMulNeg1 : SymTerm → Option (SymTerm × SymTerm)
  | .app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) a
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 0)) (.const (-1)))) b) =>
    some (a, b)
  | .app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) x
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 0)) (.const (-1))))
        (.const c)) b) =>
    if isW32IntRootTerm x then
      some (.app2 (.ibin .add { basic := .s, width := .w32 }) x (.const c), b)
    else none
  | _ => none

/-- General check that `g` implies `iter 0 + 1 < trips` (current iteration is strictly before the last):
when `trips = max_s64(0, cvt.s64.s32 a - cvt.s64.s32 b) + 1` and `g` contains
`¬ setp.le.s32 (add.s32 a (mulLo.s32 (iter 0) (-1))) b` (up to 32-bit additive associativity/commutativity
with a constant term, and with `a, b` 32-bit integer-root, free of `iter`/`accessPart`),
evaluating at `k = max(0, toSigned32 a - toSigned32 b)` contradicts `g = 1`. -/
def checkLoopNotLastIter (g trips : SymTerm) : Bool :=
  match trips with
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
        (.app2 (.ibin .sub { basic := .s, width := .w64 })
          (.app1 (.cvt true .w32 false .w64 .w64) a)
          (.app1 (.cvt true .w32 false .w64 .w64) b)))
      (.const 1) =>
    noIterOrPartVar a && noIterOrPartVar b && isW32IntRootTerm a && isW32IntRootTerm b &&
    (guardConjuncts g).any fun c =>
      match matchNotLeAddMulNeg1 c with
      | some (a', b') => symTermEq a a' && symTermEq b b'
      | none => false
  | _ => false

private theorem toSigned_w32_eq (x : ℤ) :
    toSigned .w32 x = if 2147483648 ≤ x then x - 4294967296 else x := rfl

private theorem toSigned_w64_eq (x : ℤ) :
    toSigned .w64 x = if 9223372036854775808 ≤ x then x - 18446744073709551616 else x := rfl

private theorem toSigned_w32_range {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 4294967296) :
    -(2147483648 : ℤ) ≤ toSigned .w32 x ∧ toSigned .w32 x < 2147483648 := by
  rw [toSigned_w32_eq]; split_ifs <;> omega

private theorem toSigned_w32_mod_self (x : ℤ) :
    toSigned .w32 x % 4294967296 = x % 4294967296 := by
  rw [toSigned_w32_eq]; split_ifs
  · exact Int.sub_emod_right _ _
  · rfl

private theorem evalInt_matchNotLeAddMulNeg1 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c a b : SymTerm} {k : ℤ}
    (hiter : env (.iter 0) = some (.int k))
    (h : matchNotLeAddMulNeg1 c = some (a, b))
    (hc : evalInt env M₀ c = some 1) :
    evalInt env M₀ (.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) a
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 0)) (.const (-1)))) b)) = some 1 := by
  unfold matchNotLeAddMulNeg1 at h
  split at h
  · injection h with h; cases h; exact hc
  · next x k₀ b₀ =>
    split at h
    · rename_i hrx
      injection h with h; cases h
      set mTerm := SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 0)) (.const (-1))
      set zm : ℤ := (toSigned .w32 k * toSigned .w32 (-1)) % 4294967296
      have hm : mTerm.evalVal env M₀ = some (.int zm) := by
        simp only [mTerm, SymTerm.evalVal, hiter, Option.bind_eq_bind, Option.bind_some,
          Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
          ITy.read, Width.bits, Option.map_some]
        rfl
      have hEqVal :
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) x mTerm) (.const k₀)).evalVal env M₀ =
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) x (.const k₀)) mTerm).evalVal env M₀ := by
        cases hx : x.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, hx]
        | some vx =>
          obtain ⟨zx, rfl, _, _⟩ := evalVal_isW32IntRootTerm hrx hx
          simp only [SymTerm.evalVal, hx, hm, Option.bind_eq_bind, Option.bind_some,
            Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
            ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
          rw [show (2 : ℤ) ^ 32 = 4294967296 by decide]
          have hnorm : ∀ u v w : ℤ,
              (toSigned .w32 ((toSigned .w32 u + toSigned .w32 v) % 4294967296) + toSigned .w32 w) % 4294967296 =
              (u + v + w) % 4294967296 := fun u v w => by
            rw [Int.add_emod, toSigned_w32_mod_self, Int.emod_emod, toSigned_w32_mod_self w,
                Int.add_emod (toSigned .w32 u), toSigned_w32_mod_self u, toSigned_w32_mod_self v,
                ← Int.add_emod u v, ← Int.add_emod (u + v) w]
          rw [hnorm zx zm k₀, hnorm zx k₀ zm]
          congr 1; omega
      have hSetp : ∀ l₁ l₂ : SymTerm, l₁.evalVal env M₀ = l₂.evalVal env M₀ →
          (SymTerm.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) l₁ b)).evalVal env M₀ =
          (SymTerm.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) l₂ b)).evalVal env M₀ := by
        intro l₁ l₂ heq; simp only [SymTerm.evalVal, heq]
      unfold evalInt at hc ⊢
      rw [← hSetp _ _ hEqVal]
      exact hc
    · cases h
  · cases h

private theorem toSigned_w64_mod64 {x : ℤ} (hlo : -(4294967296 : ℤ) ≤ x) (hhi : x < 4294967296) :
    toSigned .w64 (x % 18446744073709551616) = x := by
  rw [toSigned_w64_eq]
  by_cases h0 : 0 ≤ x
  · have hm : x % 18446744073709551616 = x := Int.emod_eq_of_lt h0 (by omega)
    rw [hm]; split_ifs <;> omega
  · have hm : x % 18446744073709551616 = x + 18446744073709551616 := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm]; split_ifs <;> omega

private theorem iterSuccLt_of_checkLoopNotLastIter {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p k : Nat} {g trips : SymTerm}
    (hg : evalInt (accessValEnv cuts L cid t p [(0, k)]) M₀ g = some 1)
    (hchk : checkLoopNotLastIter g trips = true)
    (hk : k < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips).getD (0 : ℤ)).toNat) :
    k + 1 < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips).getD (0 : ℤ)).toNat := by
  unfold checkLoopNotLastIter at hchk
  split at hchk
  · next a b =>
    simp only [Bool.and_eq_true, List.any_eq_true] at hchk
    obtain ⟨⟨⟨⟨hnoA, hnoB⟩, hra⟩, hrb⟩, c, hcM, hcOk⟩ := hchk
    cases hm : matchNotLeAddMulNeg1 c with
    | none => rw [hm] at hcOk; cases hcOk
    | some ab' =>
      rcases ab' with ⟨a', b'⟩
      rw [hm] at hcOk; simp only [Bool.and_eq_true] at hcOk
      have haE := (symTermEq_iff _ _).mp hcOk.1; subst haE
      have hbE := (symTermEq_iff _ _).mp hcOk.2; subst hbE
      have hc1 := evalInt_matchNotLeAddMulNeg1 (k := (k : ℤ)) (by simp [accessValEnv]) hm (evalInt_guardConjuncts hg _ hcM)
      unfold evalInt at hc1
      set env₁ := accessValEnv cuts L cid t p [(0, k)]
      set env₀ := cutThreadEnv cuts L cid t
      cases hva : a.evalVal env₁ M₀ with
      | none => simp [SymTerm.evalVal, hva] at hc1
      | some va =>
        cases hvb : b.evalVal env₁ M₀ with
        | none => simp [SymTerm.evalVal, hva, hvb] at hc1
        | some vb =>
          obtain ⟨za, rfl, hza0, hza1⟩ := evalVal_isW32IntRootTerm hra hva
          obtain ⟨zb, rfl, hzb0, hzb1⟩ := evalVal_isW32IntRootTerm hrb hvb
          have hva₀ : a.evalVal env₀ M₀ = some (.int za) := by
            rw [← hva]; symm
            exact evalVal_noIterOrPartVar (M₀ := M₀) (fun v h1 h2 => by
              cases v with | iter d => exact absurd rfl (h1 d) | accessPart => exact absurd rfl h2 | _ => rfl) hnoA
          have hvb₀ : b.evalVal env₀ M₀ = some (.int zb) := by
            rw [← hvb]; symm
            exact evalVal_noIterOrPartVar (M₀ := M₀) (fun v h1 h2 => by
              cases v with | iter d => exact absurd rfl (h1 d) | accessPart => exact absurd rfl h2 | _ => rfl) hnoB
          set sA : ℤ := toSigned .w32 za
          set sB : ℤ := toSigned .w32 zb
          have hsAR := toSigned_w32_range hza0 hza1
          have hsBR := toSigned_w32_range hzb0 hzb1
          have hzaMod : za % 4294967296 = za := Int.emod_eq_of_lt hza0 hza1
          have hzbMod : zb % 4294967296 = zb := Int.emod_eq_of_lt hzb0 hzb1
          have hcvtA : (SymTerm.app1 (.cvt true .w32 false .w64 .w64) a).evalVal env₀ M₀ =
              some (.int (sA % 18446744073709551616)) := by
            simp only [SymTerm.evalVal, hva₀, Option.bind_eq_bind, Option.bind_some,
              Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
              Option.map_some, Width.bits, and_false, Option.some.injEq, Val.int.injEq]
            change (toSigned .w32 (za % 4294967296) % 18446744073709551616) % 18446744073709551616 = sA % 18446744073709551616
            rw [hzaMod, Int.emod_emod]
          have hcvtB : (SymTerm.app1 (.cvt true .w32 false .w64 .w64) b).evalVal env₀ M₀ =
              some (.int (sB % 18446744073709551616)) := by
            simp only [SymTerm.evalVal, hvb₀, Option.bind_eq_bind, Option.bind_some,
              Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
              Option.map_some, Width.bits, and_false, Option.some.injEq, Val.int.injEq]
            change (toSigned .w32 (zb % 4294967296) % 18446744073709551616) % 18446744073709551616 = sB % 18446744073709551616
            rw [hzbMod, Int.emod_emod]
          have htsA : toSigned .w64 (sA % 18446744073709551616) = sA := toSigned_w64_mod64 (by omega) (by omega)
          have htsB : toSigned .w64 (sB % 18446744073709551616) = sB := toSigned_w64_mod64 (by omega) (by omega)
          have htsDiff : toSigned .w64 ((sA - sB) % 18446744073709551616) = sA - sB :=
            toSigned_w64_mod64 (by omega) (by omega)
          set m0 : ℤ := Max.max (0 : ℤ) (sA - sB)
          have hm0R : 0 ≤ m0 ∧ m0 < 4294967296 := ⟨le_max_left _ _, max_lt (by decide) (by omega)⟩
          have hsubEv : (SymTerm.app2 (.ibin .sub { basic := .s, width := .w64 })
              (.app1 (.cvt true .w32 false .w64 .w64) a)
              (.app1 (.cvt true .w32 false .w64 .w64) b)).evalVal env₀ M₀ =
              some (.int ((sA - sB) % 18446744073709551616)) := by
            rw [SymTerm.evalVal, hcvtA, hcvtB]
            simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
              Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, htsA, htsB, Width.bits]
            rfl
          have hmaxEv : (SymTerm.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
              (.app2 (.ibin .sub { basic := .s, width := .w64 })
                (.app1 (.cvt true .w32 false .w64 .w64) a)
                (.app1 (.cvt true .w32 false .w64 .w64) b))).evalVal env₀ M₀ = some (.int m0) := by
            rw [SymTerm.evalVal, hsubEv]
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
              Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, htsDiff, Width.bits]
            have h0 : toSigned .w64 0 = 0 := by decide
            rw [h0]
            have hm0Mod : m0 % 18446744073709551616 = m0 := Int.emod_eq_of_lt hm0R.1 (by omega)
            exact congrArg (some ∘ Val.int) hm0Mod
          have htrEv : evalInt env₀ M₀
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
                  (.app2 (.ibin .sub { basic := .s, width := .w64 })
                    (.app1 (.cvt true .w32 false .w64 .w64) a)
                    (.app1 (.cvt true .w32 false .w64 .w64) b)))
                (.const 1)) = some (m0 + 1) := by
            unfold evalInt
            rw [SymTerm.evalVal, hmaxEv]
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
              Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits]
            have h1 : toSigned .w64 1 = 1 := by decide
            have htsM0 : toSigned .w64 m0 = m0 := by rw [toSigned_w64_eq]; split_ifs <;> omega
            rw [htsM0, h1]
            exact congrArg some (Int.emod_eq_of_lt (by omega) (by omega))
          rw [htrEv] at hk ⊢
          simp only [Option.getD_some] at hk ⊢
          by_contra hge
          have hkEq : (k : ℤ) = m0 := by omega
          have hiterEv : (SymTerm.var (.iter 0)).evalVal env₁ M₀ = some (.int (k : ℤ)) := by
            simp [SymTerm.evalVal, env₁, accessValEnv]
          have hmulEv : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w32 })
              (.var (.iter 0)) (.const (-1))).evalVal env₁ M₀ =
              some (.int ((toSigned .w32 (k : ℤ) * (-1)) % 4294967296)) := by
            rw [SymTerm.evalVal, hiterEv]
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
              Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits]
            have hneg1 : toSigned .w32 (-1) = -1 := by decide
            rw [hneg1]; rfl
          set mval : ℤ := (toSigned .w32 (k : ℤ) * (-1)) % 4294967296
          set w : ℤ := (sA + toSigned .w32 mval) % 4294967296
          have haddEv : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) a
              (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
                (.var (.iter 0)) (.const (-1)))).evalVal env₁ M₀ = some (.int w) := by
            rw [SymTerm.evalVal, hva, hmulEv]
            simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
              Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits]
            rfl
          have hw0 : 0 ≤ w := Int.emod_nonneg _ (by decide)
          have hw1 : w < 4294967296 := Int.emod_lt_of_pos _ (by decide)
          have hwMod : w % 4294967296 = (sA - (k : ℤ)) % 4294967296 := by
            dsimp only [w]
            rw [Int.emod_emod, Int.add_emod, toSigned_w32_mod_self mval]
            dsimp only [mval]
            rw [Int.emod_emod, Int.mul_emod, toSigned_w32_mod_self (k : ℤ), ← Int.mul_emod, ← Int.add_emod]
            congr 1; ring
          have hle : toSigned .w32 w ≤ sB := by
            by_cases hgt : sA > sB
            · have hkm : (k : ℤ) = sA - sB := by rw [hkEq]; exact max_eq_right (by omega)
              have hwb : w = zb := by
                have h1 : w % 4294967296 = zb % 4294967296 := by
                  rw [hwMod, hkm, show sA - (sA - sB) = sB by ring, toSigned_w32_mod_self]
                rw [Int.emod_eq_of_lt hw0 hw1, hzbMod] at h1; exact h1
              rw [hwb]
            · have hk0 : (k : ℤ) = 0 := by rw [hkEq]; exact max_eq_left (by omega)
              have hwa : w = za := by
                have h1 : w % 4294967296 = za % 4294967296 := by
                  rw [hwMod, hk0, sub_zero, toSigned_w32_mod_self]
                rw [Int.emod_eq_of_lt hw0 hw1, hzaMod] at h1; exact h1
              rw [hwa]; omega
          rw [SymTerm.evalVal, SymTerm.evalVal, haddEv, hvb] at hc1
          simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
            Bool.false_eq_true, ↓reduceIte, Fn2.eval, Fn1.evalVal, Fn1.isData, Fn1.eval,
            Option.map_some, Cmp.eval] at hc1
          have hdec : decide (toSigned .w32 w ≤ sB) = true := decide_eq_true hle
          change some (1 - (if decide (toSigned .w32 w ≤ sB) then (1 : ℤ) else 0)) = some 1 at hc1
          rw [hdec] at hc1; simp at hc1
  · cases hchk

private theorem validIters_single_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tr : SymTerm} {it : List (Nat × Nat)}
    (hv : DrfSummary.ValidIters env M₀ [(0, tr)] it) :
    ∃ k : Nat, it = [(0, k)] ∧ k < ((evalInt (iterListEnv env [(0, k)]) M₀ tr).getD (0 : ℤ)).toNat := by
  obtain ⟨hmap, hbd⟩ := hv
  cases it with
  | nil => simp at hmap
  | cons p rest =>
    cases rest with
    | cons _ _ => simp at hmap
    | nil =>
      rcases p with ⟨d, k⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      subst hmap
      obtain ⟨n, hn, hkn⟩ := hbd 0 tr k (List.mem_cons_self ..) (List.mem_cons_self ..)
      refine ⟨k, rfl, ?_⟩
      rw [hn]; simp only [Option.getD_some]; omega

/-! ## 3. General Multi-Part Disjointness Table (`checkPrecompDisjMode`) -/

/-- Map `(t * parts + p, x)` entries to `(t, x)` entries for cross-thread disjointness checks. -/
def poolDivTidZ (parts : Nat) (vs : List (Nat × ℤ)) : List (Nat × ℤ) :=
  vs.map fun (k, x) => (Nat.div k parts, x)

/-- Precomputed disjointness table supporting:
- `mode = 0`: all pairs `(k₁, x₁) ∈ vs₁, (k₂, x₂) ∈ vs₂` disjoint mod `2^32`
- `mode = 1`: `k₁ ≠ k₂ →` disjoint mod `2^32` (arbitrary `parts ≥ 1`, same-access self pairs)
- `mode = 2`: `k₁ / p₁ ≠ k₂ / p₂ →` disjoint mod `2^32` (cross-thread `t₁ ≠ t₂` for arbitrary `p₁, p₂ ≥ 1`)
- `mode ≥ 3`: `t₁ ≠ t₂ →` disjoint mod `mode` (reusing `checkPureTidModCached`). -/
def checkPrecompDisjMode (pool : List (List (Nat × ℤ)))
    (disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)) : Bool :=
  forceNatPoolRevK (pool.map poolToNat) [] fun nPool =>
    forceOptNatPairListRevK (nPool.map poolMinMaxN) [] fun mmPool =>
      forceNatPoolRevK (nPool.map sortPoolEntryN) [] fun sPool =>
        disjs.all fun (mode, idx₁, p₁, b₁, idx₂, p₂, b₂, delta) =>
          if mode == 0 then
            match mmPool[idx₁]?, mmPool[idx₂]? with
            | some mm₁, some mm₂ =>
              if checkBoundsDisj32N mm₁ mm₂ b₁ b₂ delta then true
              else
                match sPool[idx₁]?, sPool[idx₂]? with
                | some xs₁, some xs₂ => checkPureTidN false b₁ b₂ xs₁ xs₂ delta
                | _, _ => false
            | _, _ => false
          else if mode == 1 then
            match mmPool[idx₁]?, mmPool[idx₂]? with
            | some mm₁, some mm₂ =>
              if checkBoundsDisj32N mm₁ mm₂ b₁ b₂ delta then true
              else
                match sPool[idx₁]?, sPool[idx₂]? with
                | some xs₁, some xs₂ => checkPureTidN true b₁ b₂ xs₁ xs₂ delta
                | _, _ => false
            | _, _ => false
          else if mode == 2 then
            Nat.ble 1 p₁ && Nat.ble 1 p₂ &&
            match mmPool[idx₁]?, mmPool[idx₂]? with
            | some mm₁, some mm₂ =>
              if checkBoundsDisj32N mm₁ mm₂ b₁ b₂ delta then true
              else
                match sPool[idx₁]?, sPool[idx₂]? with
                | some xs₁, some xs₂ =>
                  let ys₁ := if Nat.beq p₁ 1 then xs₁ else xs₁.map (fun (k, a) => (Nat.div k p₁, a))
                  let ys₂ := if Nat.beq p₂ 1 then xs₂ else xs₂.map (fun (k, a) => (Nat.div k p₂, a))
                  checkPureTidN true b₁ b₂ ys₁ ys₂ delta
                | _, _ => false
            | _, _ => false
          else
            if delta == 0 then
              (match sPool[idx₁]?, sPool[idx₂]? with
               | some xs₁, some xs₂ => checkPureTidModN mode true b₁ b₂ xs₁ xs₂
               | _, _ => false) ||
              (match pool[idx₁]?, pool[idx₂]? with
               | some vs₁, some vs₂ => checkPureTidModCached mode (some vs₁) (some vs₂) b₁ b₂
               | _, _ => false)
            else if delta == 1 then
              (match sPool[idx₁]?, sPool[idx₂]? with
               | some xs₁, some xs₂ => checkPureTidModN mode false b₁ b₂ xs₁ xs₂
               | _, _ => false) ||
              (match pool[idx₁]?, pool[idx₂]? with
               | some vs₁, some vs₂ => checkPureTidModAllCached mode (some vs₁) (some vs₂) b₁ b₂
               | _, _ => false)
            else false

private theorem precompDisjMode_0_get {pool : List (List (Nat × ℤ))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    (h : checkPrecompDisjMode pool disjs = true) {idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat} {delta : ℤ}
    {vs₁ vs₂ : List (Nat × ℤ)}
    (hmem : (0, idx₁, p₁, b₁, idx₂, p₂, b₂, delta) ∈ disjs)
    (hp₁ : pool[idx₁]? = some vs₁) (hp₂ : pool[idx₂]? = some vs₂) :
    ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (false = true → k₁ ≠ k₂) →
      DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂ := by
  unfold checkPrecompDisjMode at h
  rw [forceNatPoolRevK_eq, forceOptNatPairListRevK_eq, forceNatPoolRevK_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  have hm := List.all_eq_true.mp h _ hmem
  simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_map, hp₁, hp₂, Option.map_some] at hm
  split_ifs at hm with hbb
  · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
  · exact checkPureTidN_sound hm

private theorem precompDisjMode_1_get {pool : List (List (Nat × ℤ))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    (h : checkPrecompDisjMode pool disjs = true) {idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat} {delta : ℤ}
    {vs₁ vs₂ : List (Nat × ℤ)}
    (hmem : (1, idx₁, p₁, b₁, idx₂, p₂, b₂, delta) ∈ disjs)
    (hp₁ : pool[idx₁]? = some vs₁) (hp₂ : pool[idx₂]? = some vs₂) :
    ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (true = true → k₁ ≠ k₂) →
      DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂ := by
  unfold checkPrecompDisjMode at h
  rw [forceNatPoolRevK_eq, forceOptNatPairListRevK_eq, forceNatPoolRevK_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  have hm := List.all_eq_true.mp h _ hmem
  simp only [show (1 == 0) = false by decide, show (1 == 1) = true by decide, Bool.false_eq_true,
    ↓reduceIte, List.getElem?_map, hp₁, hp₂, Option.map_some] at hm
  split_ifs at hm with hbb
  · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
  · exact checkPureTidN_sound hm

private theorem precompDisjMode_2_get {pool : List (List (Nat × ℤ))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    (h : checkPrecompDisjMode pool disjs = true) {idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat} {delta : ℤ}
    {vs₁ vs₂ : List (Nat × ℤ)}
    (hmem : (2, idx₁, p₁, b₁, idx₂, p₂, b₂, delta) ∈ disjs)
    (hp₁ : pool[idx₁]? = some vs₁) (hp₂ : pool[idx₂]? = some vs₂) :
    ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → k₁ / p₁ ≠ k₂ / p₂ →
      DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂ := by
  unfold checkPrecompDisjMode at h
  rw [forceNatPoolRevK_eq, forceOptNatPairListRevK_eq, forceNatPoolRevK_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  have hm := List.all_eq_true.mp h _ hmem
  simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide,
    show (2 == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    List.getElem?_map, hp₁, hp₂, Option.map_some] at hm
  have hbody := hm.2
  by_cases hbb : checkBoundsDisj32N (poolMinMaxN (poolToNat vs₁)) (poolMinMaxN (poolToNat vs₂)) b₁ b₂ delta = true
  · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
  · simp only [Bool.eq_false_iff.mpr hbb, Bool.false_eq_true, ↓reduceIte] at hbody
    intro k₁ x₁ k₂ x₂ hm₁ hm₂ hne
    have hmem₁ : (k₁ / p₁, intMod32Nat x₁) ∈
        (if Nat.beq p₁ 1 = true then sortPoolEntryN (poolToNat vs₁)
         else (sortPoolEntryN (poolToNat vs₁)).map (fun (k, a) => (Nat.div k p₁, a))) := by
      have hmS : (k₁, intMod32Nat x₁) ∈ sortPoolEntryN (poolToNat vs₁) :=
        mem_sortPoolEntryN (List.mem_map.mpr ⟨(k₁, x₁), hm₁, rfl⟩)
      by_cases hp : Nat.beq p₁ 1 = true
      · simp only [hp, ↓reduceIte]
        have hpEq : p₁ = 1 := Nat.beq_eq.mp hp; subst hpEq
        simpa [Nat.div_one] using hmS
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨(k₁, intMod32Nat x₁), hmS, rfl⟩
    have hmem₂ : (k₂ / p₂, intMod32Nat x₂) ∈
        (if Nat.beq p₂ 1 = true then sortPoolEntryN (poolToNat vs₂)
         else (sortPoolEntryN (poolToNat vs₂)).map (fun (k, a) => (Nat.div k p₂, a))) := by
      have hmS : (k₂, intMod32Nat x₂) ∈ sortPoolEntryN (poolToNat vs₂) :=
        mem_sortPoolEntryN (List.mem_map.mpr ⟨(k₂, x₂), hm₂, rfl⟩)
      by_cases hp : Nat.beq p₂ 1 = true
      · simp only [hp, ↓reduceIte]
        have hpEq : p₂ = 1 := Nat.beq_eq.mp hp; subst hpEq
        simpa [Nat.div_one] using hmS
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨(k₂, intMod32Nat x₂), hmS, rfl⟩
    exact checkPureTidN_sound_gen hbody hmem₁ hmem₂ (fun _ => hne)

private theorem precompDisjMode_mod_get {pool : List (List (Nat × ℤ))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    (h : checkPrecompDisjMode pool disjs = true) {m idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat}
    {vs₁ vs₂ : List (Nat × ℤ)} (hm3 : 3 ≤ m)
    (hmem : (m, idx₁, p₁, b₁, idx₂, p₂, b₂, 0) ∈ disjs)
    (hp₁ : pool[idx₁]? = some vs₁) (hp₂ : pool[idx₂]? = some vs₂) :
    ∀ t₁ r₁ t₂ r₂, (t₁, r₁) ∈ vs₁ → (t₂, r₂) ∈ vs₂ → (true = true → t₁ ≠ t₂) →
      ∀ a b : ℤ, a % (m : ℤ) = r₁ → b % (m : ℤ) = r₂ →
      DisjointMod 4294967296 a b₁ b b₂ := by
  unfold checkPrecompDisjMode at h
  rw [forceNatPoolRevK_eq, forceOptNatPairListRevK_eq, forceNatPoolRevK_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  have hm := List.all_eq_true.mp h _ hmem
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  have hm1 : (m == 1) = false := beq_false_of_ne (by omega)
  have hm2 : (m == 2) = false := beq_false_of_ne (by omega)
  simp only [hm0, hm1, hm2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    List.getElem?_map, hp₁, hp₂, Option.map_some, Bool.or_eq_true] at hm
  rcases hm with hfast | hslow
  · intro t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b ha hb
    exact checkPureTidModN_sound hfast t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b
      (by rw [← ha, Int.emod_emod]) (by rw [← hb, Int.emod_emod])
  · exact checkPureTidModCached_sound hslow

theorem precompDisjMode_modAll_get {pool : List (List (Nat × ℤ))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    (h : checkPrecompDisjMode pool disjs = true) {m idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat}
    {vs₁ vs₂ : List (Nat × ℤ)} (hm3 : 3 ≤ m)
    (hmem : (m, idx₁, p₁, b₁, idx₂, p₂, b₂, 1) ∈ disjs)
    (hp₁ : pool[idx₁]? = some vs₁) (hp₂ : pool[idx₂]? = some vs₂) :
    ∀ t₁ r₁ t₂ r₂, (t₁, r₁) ∈ vs₁ → (t₂, r₂) ∈ vs₂ → (false = true → t₁ ≠ t₂) →
      ∀ a b : ℤ, a % (m : ℤ) = r₁ → b % (m : ℤ) = r₂ →
      DisjointMod 4294967296 a b₁ b b₂ := by
  unfold checkPrecompDisjMode at h
  rw [forceNatPoolRevK_eq, forceOptNatPairListRevK_eq, forceNatPoolRevK_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  have hm := List.all_eq_true.mp h _ hmem
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  have hm1 : (m == 1) = false := beq_false_of_ne (by omega)
  have hm2 : (m == 2) = false := beq_false_of_ne (by omega)
  have hd0 : ((1 : ℤ) == 0) = false := by decide
  simp only [hm0, hm1, hm2, hd0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    List.getElem?_map, hp₁, hp₂, Option.map_some, Bool.or_eq_true] at hm
  rcases hm with hfast | hslow
  · intro t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b ha hb
    exact checkPureTidModN_sound hfast t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b
      (by rw [← ha, Int.emod_emod]) (by rw [← hb, Int.emod_emod])
  · exact checkPureTidModAllCached_sound hslow

/-! ## 4. General `BarLoopPairRule` & Precomputed O(1) Access Tables -/

/-- Cross-iteration (`k₁ < k₂` or `k₂ < k₁`) HB rule inside a depth-0 `bar.sync 0` loop. -/
inductive LoopCrossRule where
  | bar (delta b₁ b₂ : Nat)
  | cpBar (delta b₁ b₂ : Nat)
  deriving DecidableEq, Repr

/-- Same-thread (`t₁ = t₂`) rule for `BarSyncLoopDrf`. -/
inductive LoopSameTidRule where
  | diffGroups
  | guardContra
  | progOrder
  | selfPartDisj
  deriving DecidableEq, Repr

/-- Same-iteration (`k₁ = k₂`) rule inside a depth-0 `bar.sync 0` loop. -/
inductive LoopSameIterRule where
  | bar (dir : Bool) (bIdx : Nat)
  | cpBar (dir : Bool) (bIdx : Nat)
  | intervalDisj
  | pureTidAll
  | pureTidSelf
  | splitTid (diff : DiffTidRule) (same : LoopSameTidRule)
  deriving DecidableEq, Repr

/-- General proof-tracked pair rule for CTA-uniform `bar.sync 0` + `cp.async` kernels with loops. -/
inductive BarLoopPairRule where
  | readOnly
  | benignSameAddr
  | skelTopBar (dir : Bool) (sIdx : Nat)
  | cpSkelTopBar (dir : Bool) (sIdx : Nat)
  | beforeToLoopBar (dir : Bool) (sIdx bIdx : Nat)
  | cpTopToLoopBar (dir : Bool) (sIdx bIdx : Nat)
  | loopToAfterBar (dir : Bool) (sIdx bIdx : Nat)
  | cpLoopToAfterBar (dir : Bool) (sIdx bIdx : Nat)
  | cpLoopCross1ToAfterBar (dir : Bool) (sIdx bIdx : Nat)
  | cpTopViaLoopToAfterBar (dir : Bool) (sIdx bIdx : Nat)
  | sameLoop (sIdx : Nat) (fwd bwd : LoopCrossRule) (same : LoopSameIterRule)
  | intervalDisj
  | pureTidAll
  | pureTidSelf
  | splitTid (diff : DiffTidRule) (same : LoopSameTidRule)
  deriving DecidableEq, Repr

/-- Pre-verified per-access in-loop barrier summary (checked once per access in O(n)). -/
structure InLoopAccData where
  sIdx : Nat
  impLg : Bool
  notLast : Bool
  befBars : List (Nat × Bool × Bool)      -- `(bIdx, isCp, impBgb)` for `d = 0` before `bIdx`
  cross1Bars : List (Nat × Bool × Bool)   -- `(bIdx, isCp, impBgb)` for `d = 1` before `bIdx` at `k+1`
  aftBars : List (Nat × Bool)             -- `(bIdx, impBgb)` for `bbp < p`
  deriving Repr

/-- Pre-verified per-access barrier-loop position summary (checked once per access in O(n)). -/
structure BarLoopAccData where
  skelTopBef : List (Nat × Bool × Bool)        -- `(sIdx, isCp, impGb)`
  skelTopAft : List (Nat × Bool)               -- `(sIdx, impGb)`
  topToLoop : List (Nat × Nat × Bool × Bool × Bool)   -- `(sIdx, bIdx, isCp, impBgb, viaLoopPos)`
  afterLoop : List Nat                         -- `sIdx` with `lp < p`
  inLoop? : Option InLoopAccData
  deriving Repr

/-- Check top-level `cpIssue` → top-level `cpWait` before top-level skeleton bar `sIdx`. -/
def checkAccCpBeforeSkelTopBar (ntid : Nat) (items : List SyncItemSummary)
    (a : SharedAccessSummary) (sIdx : Nat) : Bool :=
  a.engine && a.iters.isEmpty &&
  match a.syncPath with
  | [pIss] =>
    items.any fun item =>
      match item with
      | .op _ p' gIss (.cpIssue sl sl') _ =>
        p' == pIss && symTermEq sl sl' && noIterOrPartVar gIss && guardImplies a.guard gIss &&
        items.any fun witem =>
          match witem with
          | .op _ pWt gWt (.cpWait gr) _ =>
            symTermEq gr sl && noIterOrPartVar gWt && guardImplies a.guard gWt &&
            hasTopCpWaitBeforeSkel ntid pWt gWt sl sIdx items
          | _ => false
      | _ => false
  | _ => false

/-- Check top-level `cpIssue` → loop `k = 0` `cpWait` before loop body bar `bIdx`. -/
def checkAccCpTopToLoopBar (items body : List SyncItemSummary)
    (a : SharedAccessSummary) (bIdx : Nat) : Bool :=
  a.engine && a.iters.isEmpty &&
  match a.syncPath with
  | [pIss] =>
    items.any fun item =>
      match item with
      | .op _ p' gIss (.cpIssue sl sl') _ =>
        p' == pIss && symTermEq sl sl' && noIterOrPartVar gIss && noIterOrPartVar sl &&
        guardImplies a.guard gIss &&
        body.any fun witem =>
          match witem with
          | .op _ pWt gWt (.cpWait gr) _ =>
            symTermEq gr sl && guardImpliesAtIter0 a.guard gWt &&
            hasBodyCpWaitBeforeBar0 pWt gWt sl bIdx body
          | _ => false
      | _ => false
  | _ => false

/-- Check in-loop `d = 0` `cpIssue` → same-iteration `cpWait` before body bar `bIdx`. -/
def checkAccCpLoopD0BeforeBar (body : List SyncItemSummary)
    (a : SharedAccessSummary) (pIss bIdx : Nat) : Bool :=
  a.engine &&
  body.any fun item =>
    match item with
    | .op _ p' gIss (.cpIssue sl sl') _ =>
      p' == pIss && symTermEq sl sl' && noPartVar gIss && guardImplies a.guard gIss &&
      body.any fun witem =>
        match witem with
        | .op _ pWt gWt (.cpWait gr) _ =>
          symTermEq gr sl && noPartVar gWt && guardImplies a.guard gWt &&
          hasBodyCpWaitBeforeBar0 pWt gWt sl bIdx body
        | _ => false
    | _ => false

/-- Check in-loop `d = 1` `cpIssue` → next-iteration `(k + 1)` `cpWait` before body bar `bIdx`. -/
def checkAccCpLoopD1BeforeBar (body : List SyncItemSummary)
    (a : SharedAccessSummary) (pIss bIdx : Nat) : Bool :=
  a.engine &&
  body.any fun item =>
    match item with
    | .op _ p' gIss (.cpIssue sl sl') _ =>
      p' == pIss && symTermEq sl sl' && noPartVar gIss && shiftIter0Safe sl &&
      guardImplies a.guard gIss &&
      body.any fun witem =>
        match witem with
        | .op _ pWt gWt (.cpWait gr) _ =>
          (symTermEq gr (shiftIter0Sub1 sl) || symTermEq gr (shiftIter0Term (-1) sl)) &&
          guardImpliesShift1 gIss gWt &&
          hasBodyCpWaitBeforeBar0 pWt gWt gr bIdx body
        | _ => false
    | _ => false

/-- Verify one access's precomputed `BarLoopAccData` against its group's skeleton `sk`. -/
def checkBarLoopAccData (ntid : Nat) (grp : SyncGroupSummary) (sk : List Bar0SkelItemP)
    (a : SharedAccessSummary) (d : BarLoopAccData) : Bool :=
  d.skelTopBef.all (fun (sIdx, isCp, impGb) =>
    match sk[sIdx]? with
    | some (.bar bp gb) =>
      (!impGb || guardImplies a.guard gb) &&
      if isCp then checkAccCpBeforeSkelTopBar ntid grp.items a sIdx
      else !a.engine && checkSyncPathLeBar a.syncPath bp
    | _ => false) &&
  d.skelTopAft.all (fun (sIdx, impGb) =>
    match sk[sIdx]? with
    | some (.bar bp gb) =>
      (!impGb || guardImplies a.guard gb) && checkBarLtSyncPath bp a.syncPath
    | _ => false) &&
  d.topToLoop.all (fun (sIdx, bIdx, isCp, impBgb, viaPos) =>
    match sk[sIdx]? with
    | some (.loop lp lg trips bBars body) =>
      match bBars[bIdx]? with
      | some (_, bgb) =>
        (!impBgb || guardImplies a.guard bgb) &&
        (!viaPos || (isCp && guardImpliesLoop a.guard lg && checkLoopTripsPos a.guard trips)) &&
        if isCp then checkAccCpTopToLoopBar grp.items body a bIdx
        else !a.engine &&
          match a.syncPath with
          | p :: _ => p < lp
          | [] => false
      | none => false
    | _ => false) &&
  d.afterLoop.all (fun sIdx =>
    match sk[sIdx]? with
    | some (.loop lp _ _ _ _) =>
      match a.syncPath with
      | p :: _ => lp < p
      | [] => false
    | _ => false) &&
  match d.inLoop? with
  | none => true
  | some il =>
    match sk[il.sIdx]?, a.syncPath, a.iters with
    | some (.loop lp lg trips bBars body), [lp', p], [(0, tr')] =>
      lp == lp' && symTermEq tr' trips &&
      (!il.impLg || guardImplies a.guard lg) &&
      il.befBars.all (fun (bIdx, isCp, impBgb) =>
        match bBars[bIdx]? with
        | some (bbp, bgb) =>
          (!impBgb || guardImplies a.guard bgb) &&
          if isCp then checkAccCpLoopD0BeforeBar body a p bIdx
          else !a.engine && p ≤ bbp
        | none => false) &&
      ((!il.notLast || checkLoopNotLastIter a.guard trips) &&
       il.cross1Bars.all (fun (bIdx, isCp, impBgb) =>
         match bBars[bIdx]? with
         | some (_, bgb) =>
           (!impBgb || guardImplies a.guard bgb) &&
           if isCp then checkAccCpLoopD1BeforeBar body a p bIdx
           else !a.engine
         | none => false)) &&
      il.aftBars.all (fun (bIdx, impBgb) =>
        match bBars[bIdx]? with
        | some (bbp, bgb) => (!impBgb || guardImplies a.guard bgb) && bbp < p
        | none => false)
    | _, _, _ => false

/-- Check `(g₁, g₂, sIdx)` round-prefix & item equivalence between two groups' skeletons. -/
def checkSkelPair (skels : List (Option (List Bar0SkelItemP))) (g₁ g₂ sIdx : Nat) : Bool :=
  match skels[g₁]?, skels[g₂]? with
  | some (some sk₁), some (some sk₂) =>
    match sk₁[sIdx]?, sk₂[sIdx]? with
    | some it₁, some it₂ =>
      bar0SkelPrefixSameRounds sIdx sk₁ sk₂ && bar0SkelItemSameRounds it₁ it₂
    | _, _ => false
  | _, _ => false

/-- Pre-verify all group skeletons, `skelPairs`, and per-access `barLoopAccs` in O(n) once. -/
def checkPrecompBarLoopTable (S : DrfSummary)
    (skelPairs : List (Nat × Nat × Nat))
    (barLoopAccs : List BarLoopAccData) : Bool :=
  let skels := S.sync.groups.map fun g => extractBar0SkelPlaced S.sync.ntid g.items
  barLoopAccs.length == S.sharedAccesses.length &&
  skelPairs.all (fun (g₁, g₂, sIdx) => checkSkelPair skels g₁ g₂ sIdx) &&
  (S.sharedAccesses.zip barLoopAccs).all fun (a, d) =>
    match S.sync.groups[a.group]?, skels[a.group]? with
    | some grp, some (some sk) => checkBarLoopAccData S.sync.ntid grp sk a d
    | _, _ => false

/-! ## 5. Soundness of Each General `BarLoopPairRule` HB Edge -/

private theorem progPosLt_of_lt_head {p₁ p₂ : Nat} {r₁ r₂ : List Nat} {it₁ it₂ : List (Nat × Nat)}
    (h : p₁ < p₂) : ProgramPosLt (p₁ :: r₁) it₁ (p₂ :: r₂) it₂ := by
  simp [ProgramPosLt, programPosCmp, h]

private theorem progPosLe_loop_sameIter {lp p₁ p₂ k : Nat} (h : p₁ ≤ p₂) :
    ProgramPosLe [lp, p₁] [(0, k)] [lp, p₂] [(0, k)] := by
  unfold ProgramPosLe programPosCmp
  simp only [Nat.lt_irrefl, ↓reduceIte, List.lookup, beq_self_eq_true, Option.getD_some]
  unfold programPosCmp
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · right; simp
  · left; simp [hlt]

private theorem progPosLt_loop_sameIter {lp p₁ p₂ k : Nat} (h : p₁ < p₂) :
    ProgramPosLt [lp, p₁] [(0, k)] [lp, p₂] [(0, k)] := by
  unfold ProgramPosLt programPosCmp
  simp only [Nat.lt_irrefl, ↓reduceIte, List.lookup, beq_self_eq_true, Option.getD_some]
  unfold programPosCmp; simp [h]

private theorem progPosLe_loop_ltIter {lp p₁ p₂ k₁ k₂ : Nat} (h : k₁ < k₂) :
    ProgramPosLe [lp, p₁] [(0, k₁)] [lp, p₂] [(0, k₂)] := by
  unfold ProgramPosLe programPosCmp
  left; simp [h]

private theorem sameIter_progOrder_sound {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t lp p₁ p₂ k : Nat}
    (hsame : a₁ = a₂ → (p₁ ≠ p₂ ∨ a₁.syncOrder ≠ a₂.syncOrder) → False → True)
    (hg : a₁.group = a₂.group)
    (hsp₁ : a₁.syncPath = [lp, p₁]) (hsp₂ : a₂.syncPath = [lp, p₂])
    (hord : ((!a₁.engine && (a₁.async || !a₂.async) && (p₁ < p₂ || (p₁ == p₂ && a₁.syncOrder < a₂.syncOrder))) ||
             (!a₂.engine && (a₂.async || !a₁.async) && (p₂ < p₁ || (p₂ == p₁ && a₂.syncOrder < a₁.syncOrder)))) = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t [(0, k)] a₂ t [(0, k)] := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hord
  rcases hord with ⟨⟨he₁, hp⟩, hlt | ⟨rfl, ho⟩⟩ | ⟨⟨he₂, hp⟩, hlt | ⟨rfl, ho⟩⟩
  · left; exact DrfSummary.syncBefore_of_progOrder he₁ hg rfl
      (Or.inl (by rw [hsp₁, hsp₂]; exact progPosLt_loop_sameIter hlt))
      (fun h₁ h₂ => by rcases hp with h | h <;> simp [h₁, h₂] at h)
  · left; exact DrfSummary.syncBefore_of_progOrder he₁ hg rfl
      (Or.inr ⟨by rw [hsp₁, hsp₂]; simp [programPosCmp], ho⟩)
      (fun h₁ h₂ => by rcases hp with h | h <;> simp [h₁, h₂] at h)
  · right; exact DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl
      (Or.inl (by rw [hsp₁, hsp₂]; exact progPosLt_loop_sameIter hlt))
      (fun h₂ h₁ => by rcases hp with h | h <;> simp [h₁, h₂] at h)
  · right; exact DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl
      (Or.inr ⟨by rw [hsp₁, hsp₂]; simp [programPosCmp], ho⟩)
      (fun h₂ h₁ => by rcases hp with h | h <;> simp [h₁, h₂] at h)

private theorem syncBefore_of_skelTopBar_gen
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ sIdx : Nat} {it₁ it₂ : List (Nat × Nat)}
    {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List Bar0SkelItemP} {bp₁ bp₂ : Nat} {gb₁ gb₂ : SymTerm}
    (hpart : checkGroupPartition S = true)
    (ht₁ : t₁ < S.sync.ntid) (ht₂ : t₂ < S.sync.ntid)
    (hfind₁ : S.sync.groups.find? (fun g => g.threads.contains t₁) = some grp₁)
    (hfind₂ : S.sync.groups.find? (fun g => g.threads.contains t₂) = some grp₂)
    (hsk₁ : extractBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : extractBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂)
    (hget₁ : sk₁[sIdx]? = some (.bar bp₁ gb₁)) (hget₂ : sk₂[sIdx]? = some (.bar bp₂ gb₂))
    (hpfx : bar0SkelPrefixSameRounds sIdx sk₁ sk₂ = true)
    (hsameItem : bar0SkelItemSameRounds (.bar bp₁ gb₁) (.bar bp₂ gb₂) = true)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (himp : guardImplies a₁.guard gb₁ = true ∨ guardImplies a₂.guard gb₂ = true)
    (hpos₂ : checkBarLtSyncPath bp₂ a₂.syncPath = true)
    (hbefore : (a₁.engine = false ∧ checkSyncPathLeBar a₁.syncPath bp₁ = true) ∨
               checkAccCpBeforeSkelTopBar S.sync.ntid grp₁.items a₁ sIdx = true)
    (hproxy : (a₁.async || !a₂.async) = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  have hgbEq : gb₁ = gb₂ := (symTermEq_iff _ _).mp hsameItem; subst hgbEq
  have huni : isUniformTerm gb₁ = true :=
    (extractBar0SkelPlaced_props hsk₁).1 bp₁ gb₁ (List.mem_of_getElem? hget₁)
  have hgb0 : evalInt (cutThreadEnv cuts L cid 0) M₀ gb₁ = some 1 := by
    rcases himp with h1 | h2
    · have ha1 : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by unfold evalInt; rw [hocc₁.2.2.2]
      have := evalInt_guardImplies h1 ha1
      rwa [evalInt_uniform_access_to_thread (t₂ := 0) huni] at this
    · have ha2 : evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.guard = some 1 := by unfold evalInt; rw [hocc₂.2.2.2]
      have := evalInt_guardImplies h2 ha2
      rwa [evalInt_uniform_access_to_thread (t₂ := 0) huni] at this
  have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
  have hcta₁ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
  have hcta₂ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
  obtain ⟨idx₂, _, _, hw₂'⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₂ [] []).1 sIdx bp₂ gb₁ hget₂ hgb0
  have hreq := skelRounds_take_eq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hpfx
  rcases hbefore with ⟨he₁, hle₁⟩ | hcp
  · obtain ⟨idx₁, _, hc₁, _⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).1 sIdx bp₁ gb₁ hget₁ hgb0
    exact DrfSummary.syncBefore_of_tagged_one_hop hcta₁ hc₁ rfl
      ⟨rfl, by simp [he₁, checkSyncPathLeBar_sound hle₁]⟩
      hcta₂ hw₂' (Or.inr rfl) ⟨rfl, rfl, checkBarLtSyncPath_sound hpos₂⟩
      (by simp [hreq]) hE (Or.inl (by simp [hreq]))
      (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
  · unfold checkAccCpBeforeSkelTopBar at hcp
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hcp
    obtain ⟨⟨he₁, hitEmpty⟩, hcp⟩ := hcp
    have hit₁ : it₁ = [] := validIters_nil_eq (by have hv := hocc₁.2.2.1; rwa [hitEmpty] at hv)
    cases hsp₁ : a₁.syncPath with
    | nil => rw [hsp₁] at hcp; cases hcp
    | cons pIss r₁ =>
      cases r₁ with
      | cons _ _ => rw [hsp₁] at hcp; cases hcp
      | nil =>
        rw [hsp₁] at hcp; dsimp only at hcp
        obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hcp
        cases item with
        | loop _ _ _ _ _ _ _ => cases hitemOk
        | op _ p' gIss opIss _ =>
          cases opIss with
          | cpIssue sl sl' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
            obtain ⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, himpIss⟩, hwtAny⟩ := hitemOk
            subst hpEq
            have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
            obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
            cases witem with
            | loop _ _ _ _ _ _ _ => cases hwOk
            | op _ pWt gWt opWt _ =>
              cases opWt with
              | cpWait gr =>
                simp only [Bool.and_eq_true] at hwOk
                obtain ⟨⟨⟨hgrEq, hnoWt⟩, himpWt⟩, hwb⟩ := hwOk
                have ha1 : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by unfold evalInt; rw [hocc₁.2.2.2]
                have hgIss : evalInt (cutThreadEnv cuts L cid t₁) M₀ gIss = some 1 := by
                  rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoIss]
                  exact evalInt_guardImplies himpIss ha1
                have hgWt : evalInt (cutThreadEnv cuts L cid t₁) M₀ gWt = some 1 := by
                  rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoWt]
                  exact evalInt_guardImplies himpWt ha1
                have hcpMem := evalItemsTagged_mem_top_cpIssue (t := t₁) hitemMem hgIss
                obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcpMem
                obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
                  evalItemsTagged_topCpWait_before_skelTopBar cuts L cid M₀ hsk₁ hwb hget₁ hgb0 hgWt [] []
                exact DrfSummary.syncBefore_of_tagged_two_hops htidC (idx₁ := 1) rfl rfl
                  ⟨rfl, by simp [he₁, hsp₁, hit₁]⟩
                  hcta₁ hW rfl (Or.inl ⟨0, rfl⟩) hB rfl (Nat.le_of_lt hltWB)
                  hcta₂ hw₂' (Or.inr rfl) ⟨rfl, rfl, checkBarLtSyncPath_sound hpos₂⟩
                  (le_refl _) (by simp [hreq]) hE (Or.inl rfl) (Or.inl (by simp [hreq]))
                  (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
              | _ => cases hwOk
          | _ => cases hitemOk

private theorem syncBefore_of_beforeToLoop_gen
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ sIdx bIdx : Nat} {it₁ it₂ : List (Nat × Nat)}
    {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List Bar0SkelItemP}
    {lp₁ lp₂ bbp₁ bbp₂ p₂' : Nat} {lg₁ lg₂ tr₁ tr₂ bgb₁ bgb₂ : SymTerm}
    {bBars₁ bBars₂ : List (Nat × SymTerm)} {body₁ body₂ : List SyncItemSummary}
    (hpart : checkGroupPartition S = true)
    (hno : S.sync.groups.all (fun g => DlfSummary.itemsNoExplicitWaitRound (barObjId 0) g.items) = true)
    (ht₁ : t₁ < S.sync.ntid) (ht₂ : t₂ < S.sync.ntid)
    (hfind₁ : S.sync.groups.find? (fun g => g.threads.contains t₁) = some grp₁)
    (hfind₂ : S.sync.groups.find? (fun g => g.threads.contains t₂) = some grp₂)
    (hsk₁ : extractBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : extractBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂)
    (hget₁ : sk₁[sIdx]? = some (.loop lp₁ lg₁ tr₁ bBars₁ body₁))
    (hget₂ : sk₂[sIdx]? = some (.loop lp₂ lg₂ tr₂ bBars₂ body₂))
    (hpfx : bar0SkelPrefixSameRounds sIdx sk₁ sk₂ = true)
    (hsameItem : bar0SkelItemSameRounds (.loop lp₁ lg₁ tr₁ bBars₁ body₁) (.loop lp₂ lg₂ tr₂ bBars₂ body₂) = true)
    (hb₁ : bBars₁[bIdx]? = some (bbp₁, bgb₁)) (hb₂ : bBars₂[bIdx]? = some (bbp₂, bgb₂))
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hsp₂ : a₂.syncPath = [lp₂, p₂']) (hit₂ : a₂.iters = [(0, tr₂)])
    (hlgImp : guardImplies a₂.guard lg₂ = true)
    (hbgbImp : guardImplies a₁.guard bgb₁ = true ∨ guardImplies a₂.guard bgb₂ = true)
    (hpos₂ : bbp₂ < p₂')
    (hbefore : (a₁.engine = false ∧ ∃ p₁' r₁, a₁.syncPath = p₁' :: r₁ ∧ p₁' < lp₁) ∨
               checkAccCpTopToLoopBar grp₁.items body₁ a₁ bIdx = true)
    (hproxy : (a₁.async || !a₂.async) = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  simp only [bar0SkelItemSameRounds, Bool.and_eq_true] at hsameItem
  have hlgEq : lg₁ = lg₂ := (symTermEq_iff _ _).mp hsameItem.1.1; subst hlgEq
  have htrEq : tr₁ = tr₂ := (symTermEq_iff _ _).mp hsameItem.1.2; subst htrEq
  have hbEq := hsameItem.2
  obtain ⟨huniLg, huniTr, huniBars₁, _⟩ :=
    (extractBar0SkelPlaced_props hsk₁).2 lp₁ lg₁ tr₁ bBars₁ body₁ (List.mem_of_getElem? hget₁)
  have huniBgb₁ : isUniformTerm bgb₁ = true := huniBars₁ (bbp₁, bgb₁) (List.mem_of_getElem? hb₁)
  have hbgbEq : bgb₁ = bgb₂ := by
    have h1 : barListGuardsEq bBars₁ bBars₂ = true := hbEq
    unfold barListGuardsEq at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact (symTermEq_iff _ _).mp (List.all_eq_true.mp h1.2 ((bbp₁, bgb₁), (bbp₂, bgb₂)) (zip_mem_of_getElem? hb₁ hb₂))
  subst hbgbEq
  have ha₂ : evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.guard = some 1 := by unfold evalInt; rw [hocc₂.2.2.2]
  have hlg0 : evalInt (cutThreadEnv cuts L cid 0) M₀ lg₁ = some 1 := by
    have := evalInt_guardImplies hlgImp ha₂
    rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniLg] at this
  have hbgb0 : evalInt (cutThreadEnv cuts L cid 0) M₀ bgb₁ = some 1 := by
    rcases hbgbImp with h1 | h2
    · have ha₁ : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by unfold evalInt; rw [hocc₁.2.2.2]
      have := evalInt_guardImplies h1 ha₁
      rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₁] at this
    · have := evalInt_guardImplies h2 ha₂
      rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₁] at this
  have hv₂ := hocc₂.2.2.1; rw [hit₂] at hv₂
  obtain ⟨k₂, rfl, hk₂⟩ := validIters_single_eq hv₂
  rw [evalInt_uniform_iter_thread (t₂ := 0) huniTr] at hk₂
  have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
  have hcta₁ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
  have hcta₂ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
  obtain ⟨idx₂, _, _, hw₂⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₂ [] []).2.1
    sIdx lp₂ k₂ bIdx bbp₂ lg₁ tr₁ bgb₁ bBars₂ body₂ hget₂ hlg0 hk₂ hb₂ hbgb0
  have hreqSk := skelRounds_take_eq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hpfx
  have hreqB := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hbEq
  have hreqBT := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (barListGuardsEq_take (k := bIdx) hbEq)
  rcases hbefore with ⟨he₁, p₁', r₁, hsp₁, hlt₁⟩ | hcp
  · obtain ⟨idx₁, _, hc₁, _⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.1
      sIdx lp₁ k₂ bIdx bbp₁ lg₁ tr₁ bgb₁ bBars₁ body₁ hget₁ hlg0 hk₂ hb₁ hbgb0
    exact DrfSummary.syncBefore_of_tagged_one_hop hcta₁ hc₁ rfl
      ⟨rfl, by simp [he₁, hsp₁]; left; exact progPosLt_of_lt_head hlt₁⟩
      hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_loop_sameIter hpos₂⟩
      (by simp [hreqSk, hreqB, hreqBT]) hE (Or.inl (by simp [hreqSk, hreqB, hreqBT]))
      (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
  · unfold checkAccCpTopToLoopBar at hcp
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hcp
    obtain ⟨⟨he₁, hitEmpty⟩, hcp⟩ := hcp
    have hit₁ : it₁ = [] := validIters_nil_eq (by have hv := hocc₁.2.2.1; rwa [hitEmpty] at hv)
    cases hsp₁ : a₁.syncPath with
    | nil => rw [hsp₁] at hcp; cases hcp
    | cons pIss r₁ =>
      cases r₁ with
      | cons _ _ => rw [hsp₁] at hcp; cases hcp
      | nil =>
        rw [hsp₁] at hcp; dsimp only at hcp
        obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hcp
        cases item with
        | loop _ _ _ _ _ _ _ => cases hitemOk
        | op _ p' gIss opIss _ =>
          cases opIss with
          | cpIssue sl sl' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
            obtain ⟨⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, hnoSl⟩, himpIss⟩, hwtAny⟩ := hitemOk
            subst hpEq
            have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
            obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
            cases witem with
            | loop _ _ _ _ _ _ _ => cases hwOk
            | op _ pWt gWt opWt _ =>
              cases opWt with
              | cpWait gr =>
                simp only [Bool.and_eq_true] at hwOk
                obtain ⟨⟨hgrEq, himpWt⟩, hwb⟩ := hwOk
                have ha₁ : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by unfold evalInt; rw [hocc₁.2.2.2]
                have hgIss : evalInt (cutThreadEnv cuts L cid t₁) M₀ gIss = some 1 := by
                  rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoIss]
                  exact evalInt_guardImplies himpIss ha₁
                have hgWt0 : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, 0)]) M₀ gWt = some 1 :=
                  evalInt_guardImpliesAtIter0 ha₁ himpWt
                have hcpMem := evalItemsTagged_mem_top_cpIssue (t := t₁) hitemMem hgIss
                obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcpMem
                have h0lt : 0 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr₁).getD (0 : ℤ)).toNat := by omega
                obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
                  (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.2
                    sIdx lp₁ 0 pWt bIdx bbp₁ lg₁ tr₁ gWt sl bgb₁ bBars₁ body₁ hget₁ hwb hlg0 h0lt hb₁ hbgb0 hgWt0
                have hslIter : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, 0)]) M₀ sl =
                    evalInt (cutThreadEnv cuts L cid t₁) M₀ sl := by
                  unfold evalInt
                  rw [evalVal_noIterOrPartVar (𝕜 := 𝕜) (env₂ := cutThreadEnv cuts L cid t₁) (fun v h1 h2 => by
                    cases v with | iter d => exact absurd rfl (h1 d) | accessPart => exact absurd rfl h2 | _ => rfl) hnoSl]
                rw [hslIter] at hW
                have hleR : ((skelRounds cuts L cid M₀ (sk₁.take sIdx) + 0 * barListRounds cuts L cid M₀ bBars₁ +
                    barListRounds cuts L cid M₀ (bBars₁.take bIdx) : Nat) : ℤ) ≤
                    ((skelRounds cuts L cid M₀ (sk₂.take sIdx) + k₂ * barListRounds cuts L cid M₀ bBars₂ +
                    barListRounds cuts L cid M₀ (bBars₂.take bIdx) : Nat) : ℤ) := by
                  rw [hreqSk, hreqB, hreqBT]; norm_cast; omega
                exact DrfSummary.syncBefore_of_tagged_two_hops htidC (idx₁ := 1) rfl rfl
                  ⟨rfl, by simp [he₁, hsp₁, hit₁]⟩
                  hcta₁ hW rfl (Or.inl ⟨0, rfl⟩) hB rfl (Nat.le_of_lt hltWB)
                  hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_loop_sameIter hpos₂⟩
                  (le_refl _) (by simpa using hleR) hE (Or.inl rfl)
                  (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₂, htLt⟩⟩))
                  (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
              | _ => cases hwOk
          | _ => cases hitemOk

private theorem syncBefore_of_loopToAfter_gen
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ sIdx bIdx : Nat} {it₁ it₂ : List (Nat × Nat)}
    {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List Bar0SkelItemP}
    {lp₁ lp₂ bbp₁ bbp₂ p₁' p₂' : Nat} {r₂ : List Nat} {lg₁ lg₂ tr₁ tr₂ bgb₁ bgb₂ : SymTerm}
    {bBars₁ bBars₂ : List (Nat × SymTerm)} {body₁ body₂ : List SyncItemSummary}
    (hpart : checkGroupPartition S = true)
    (ht₁ : t₁ < S.sync.ntid) (ht₂ : t₂ < S.sync.ntid)
    (hfind₁ : S.sync.groups.find? (fun g => g.threads.contains t₁) = some grp₁)
    (hfind₂ : S.sync.groups.find? (fun g => g.threads.contains t₂) = some grp₂)
    (hsk₁ : extractBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : extractBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂)
    (hget₁ : sk₁[sIdx]? = some (.loop lp₁ lg₁ tr₁ bBars₁ body₁))
    (hget₂ : sk₂[sIdx]? = some (.loop lp₂ lg₂ tr₂ bBars₂ body₂))
    (hpfx : bar0SkelPrefixSameRounds sIdx sk₁ sk₂ = true)
    (hsameItem : bar0SkelItemSameRounds (.loop lp₁ lg₁ tr₁ bBars₁ body₁) (.loop lp₂ lg₂ tr₂ bBars₂ body₂) = true)
    (hb₁ : bBars₁[bIdx]? = some (bbp₁, bgb₁)) (hb₂ : bBars₂[bIdx]? = some (bbp₂, bgb₂))
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hsp₁ : a₁.syncPath = [lp₁, p₁']) (hit₁ : a₁.iters = [(0, tr₁)])
    (hsp₂ : a₂.syncPath = p₂' :: r₂) (hpos₂ : lp₂ < p₂')
    (hlgImp : guardImplies a₁.guard lg₁ = true)
    (hbgbImp : guardImplies a₁.guard bgb₁ = true)
    (hbefore : (a₁.engine = false ∧ p₁' ≤ bbp₁) ∨ checkAccCpLoopD0BeforeBar body₁ a₁ p₁' bIdx = true)
    (hproxy : (a₁.async || !a₂.async) = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  simp only [bar0SkelItemSameRounds, Bool.and_eq_true] at hsameItem
  have hlgEq : lg₁ = lg₂ := (symTermEq_iff _ _).mp hsameItem.1.1; subst hlgEq
  have htrEq : tr₁ = tr₂ := (symTermEq_iff _ _).mp hsameItem.1.2; subst htrEq
  have hbEq := hsameItem.2
  obtain ⟨huniLg, huniTr, huniBars₁, lsite₁, th₁, hloopMem₁⟩ :=
    (extractBar0SkelPlaced_props hsk₁).2 lp₁ lg₁ tr₁ bBars₁ body₁ (List.mem_of_getElem? hget₁)
  have huniBgb₁ : isUniformTerm bgb₁ = true := huniBars₁ (bbp₁, bgb₁) (List.mem_of_getElem? hb₁)
  have hbgbEq : bgb₁ = bgb₂ := by
    have h1 : barListGuardsEq bBars₁ bBars₂ = true := hbEq
    unfold barListGuardsEq at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact (symTermEq_iff _ _).mp (List.all_eq_true.mp h1.2 ((bbp₁, bgb₁), (bbp₂, bgb₂)) (zip_mem_of_getElem? hb₁ hb₂))
  subst hbgbEq
  have ha₁ : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by unfold evalInt; rw [hocc₁.2.2.2]
  have hlg0 : evalInt (cutThreadEnv cuts L cid 0) M₀ lg₁ = some 1 := by
    have := evalInt_guardImplies hlgImp ha₁
    rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniLg] at this
  have hbgb0 : evalInt (cutThreadEnv cuts L cid 0) M₀ bgb₁ = some 1 := by
    have := evalInt_guardImplies hbgbImp ha₁
    rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₁] at this
  have hv₁ := hocc₁.2.2.1; rw [hit₁] at hv₁
  obtain ⟨k₁, rfl, hk₁i⟩ := validIters_single_eq hv₁
  have hk₁ : k₁ < ((evalInt (cutThreadEnv cuts L cid t₁) M₀ tr₁).getD (0 : ℤ)).toNat := by
    rwa [evalInt_uniform_iter_thread (t₂ := t₁) huniTr] at hk₁i
  have hk₁0 : k₁ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr₁).getD (0 : ℤ)).toNat := by
    rwa [evalInt_uniform_thread_congr (t₂ := 0) huniTr] at hk₁
  have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
  have hcta₁ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
  have hcta₂ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
  obtain ⟨idx₂, _, _, hw₂⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₂ [] []).2.1
    sIdx lp₂ k₁ bIdx bbp₂ lg₁ tr₁ bgb₁ bBars₂ body₂ hget₂ hlg0 hk₁0 hb₂ hbgb0
  have hreqSk := skelRounds_take_eq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hpfx
  have hreqB := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hbEq
  have hreqBT := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (barListGuardsEq_take (k := bIdx) hbEq)
  rcases hbefore with ⟨he₁, hle₁⟩ | hcp
  · obtain ⟨idx₁, _, hc₁, _⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.1
      sIdx lp₁ k₁ bIdx bbp₁ lg₁ tr₁ bgb₁ bBars₁ body₁ hget₁ hlg0 hk₁0 hb₁ hbgb0
    exact DrfSummary.syncBefore_of_tagged_one_hop hcta₁ hc₁ rfl
      ⟨rfl, by simp [he₁, hsp₁]; exact progPosLe_loop_sameIter hle₁⟩
      hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_of_lt_head hpos₂⟩
      (by simp [hreqSk, hreqB, hreqBT]) hE (Or.inl (by simp [hreqSk, hreqB, hreqBT]))
      (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
  · unfold checkAccCpLoopD0BeforeBar at hcp
    simp only [Bool.and_eq_true] at hcp
    obtain ⟨he₁, hissAny⟩ := hcp
    obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
    cases item with
    | loop _ _ _ _ _ _ _ => cases hitemOk
    | op _ p' gIss opIss _ =>
      cases opIss with
      | cpIssue sl sl' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
        obtain ⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, himpIss⟩, hwtAny⟩ := hitemOk
        subst hpEq
        have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
        obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
        cases witem with
        | loop _ _ _ _ _ _ _ => cases hwOk
        | op _ pWt gWt opWt _ =>
          cases opWt with
          | cpWait gr =>
            simp only [Bool.and_eq_true] at hwOk
            obtain ⟨⟨⟨hgrEq, hnoWt⟩, himpWt⟩, hwb⟩ := hwOk
            have hlg₁ : evalInt (cutThreadEnv cuts L cid t₁) M₀ lg₁ = some 1 := by
              rw [evalInt_uniform_thread_congr (t₂ := 0) huniLg]; exact hlg0
            have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁)]) M₀ gIss = some 1 := by
              rw [← evalInt_access_to_iter_noPart (p := p₁) hnoIss]
              exact evalInt_guardImplies himpIss ha₁
            have hgWt : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁)]) M₀ gWt = some 1 := by
              rw [← evalInt_access_to_iter_noPart (p := p₁) hnoWt]
              exact evalInt_guardImplies himpWt ha₁
            have hcpMem := evalItemsTagged_mem_loop_cpIssue (t := t₁) hloopMem₁ hitemMem hlg₁ hk₁ hgIss
            obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcpMem
            obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
              (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.2
                sIdx lp₁ k₁ pWt bIdx bbp₁ lg₁ tr₁ gWt sl bgb₁ bBars₁ body₁ hget₁ hwb hlg0 hk₁0 hb₁ hbgb0 hgWt
            exact DrfSummary.syncBefore_of_tagged_two_hops htidC (idx₁ := 1) rfl rfl
              ⟨rfl, by simp [he₁, hsp₁]⟩
              hcta₁ hW rfl (Or.inl ⟨0, rfl⟩) hB rfl (Nat.le_of_lt hltWB)
              hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_of_lt_head hpos₂⟩
              (le_refl _) (by simp [hreqSk, hreqB, hreqBT]) hE (Or.inl rfl) (Or.inl (by simp [hreqSk, hreqB, hreqBT]))
              (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
          | _ => cases hwOk
      | _ => cases hitemOk

private theorem syncBefore_of_cpLoopCross1ToAfter_gen
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ sIdx bIdx : Nat} {it₁ it₂ : List (Nat × Nat)}
    {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List Bar0SkelItemP}
    {lp₁ lp₂ bbp₁ bbp₂ p₁' p₂' : Nat} {r₂ : List Nat} {lg₁ lg₂ tr₁ tr₂ bgb₁ bgb₂ : SymTerm}
    {bBars₁ bBars₂ : List (Nat × SymTerm)} {body₁ body₂ : List SyncItemSummary}
    (hpart : checkGroupPartition S = true)
    (ht₁ : t₁ < S.sync.ntid) (ht₂ : t₂ < S.sync.ntid)
    (hfind₁ : S.sync.groups.find? (fun g => g.threads.contains t₁) = some grp₁)
    (hfind₂ : S.sync.groups.find? (fun g => g.threads.contains t₂) = some grp₂)
    (hsk₁ : extractBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : extractBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂)
    (hget₁ : sk₁[sIdx]? = some (.loop lp₁ lg₁ tr₁ bBars₁ body₁))
    (hget₂ : sk₂[sIdx]? = some (.loop lp₂ lg₂ tr₂ bBars₂ body₂))
    (hpfx : bar0SkelPrefixSameRounds sIdx sk₁ sk₂ = true)
    (hsameItem : bar0SkelItemSameRounds (.loop lp₁ lg₁ tr₁ bBars₁ body₁) (.loop lp₂ lg₂ tr₂ bBars₂ body₂) = true)
    (hb₁ : bBars₁[bIdx]? = some (bbp₁, bgb₁)) (hb₂ : bBars₂[bIdx]? = some (bbp₂, bgb₂))
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hsp₁ : a₁.syncPath = [lp₁, p₁']) (hit₁ : a₁.iters = [(0, tr₁)])
    (hsp₂ : a₂.syncPath = p₂' :: r₂) (hpos₂ : lp₂ < p₂')
    (hlgImp : guardImplies a₁.guard lg₁ = true)
    (hbgbImp : guardImplies a₁.guard bgb₁ = true)
    (hnotLast : checkLoopNotLastIter a₁.guard tr₁ = true)
    (hcp : checkAccCpLoopD1BeforeBar body₁ a₁ p₁' bIdx = true)
    (hproxy : (a₁.async || !a₂.async) = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  simp only [bar0SkelItemSameRounds, Bool.and_eq_true] at hsameItem
  have hlgEq : lg₁ = lg₂ := (symTermEq_iff _ _).mp hsameItem.1.1; subst hlgEq
  have htrEq : tr₁ = tr₂ := (symTermEq_iff _ _).mp hsameItem.1.2; subst htrEq
  have hbEq := hsameItem.2
  obtain ⟨huniLg, huniTr, huniBars₁, lsite₁, th₁, hloopMem₁⟩ :=
    (extractBar0SkelPlaced_props hsk₁).2 lp₁ lg₁ tr₁ bBars₁ body₁ (List.mem_of_getElem? hget₁)
  have huniBgb₁ : isUniformTerm bgb₁ = true := huniBars₁ (bbp₁, bgb₁) (List.mem_of_getElem? hb₁)
  have hbgbEq : bgb₁ = bgb₂ := by
    have h1 : barListGuardsEq bBars₁ bBars₂ = true := hbEq
    unfold barListGuardsEq at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact (symTermEq_iff _ _).mp (List.all_eq_true.mp h1.2 ((bbp₁, bgb₁), (bbp₂, bgb₂)) (zip_mem_of_getElem? hb₁ hb₂))
  subst hbgbEq
  have ha₁ : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by unfold evalInt; rw [hocc₁.2.2.2]
  have hlg0 : evalInt (cutThreadEnv cuts L cid 0) M₀ lg₁ = some 1 := by
    have := evalInt_guardImplies hlgImp ha₁
    rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniLg] at this
  have hbgb0 : evalInt (cutThreadEnv cuts L cid 0) M₀ bgb₁ = some 1 := by
    have := evalInt_guardImplies hbgbImp ha₁
    rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₁] at this
  have hv₁ := hocc₁.2.2.1; rw [hit₁] at hv₁
  obtain ⟨k₁, rfl, hk₁i⟩ := validIters_single_eq hv₁
  have hk₁ : k₁ < ((evalInt (cutThreadEnv cuts L cid t₁) M₀ tr₁).getD (0 : ℤ)).toNat := by
    rwa [evalInt_uniform_iter_thread (t₂ := t₁) huniTr] at hk₁i
  have hk1s : k₁ + 1 < ((evalInt (cutThreadEnv cuts L cid t₁) M₀ tr₁).getD (0 : ℤ)).toNat :=
    iterSuccLt_of_checkLoopNotLastIter ha₁ hnotLast hk₁
  have hk1s0 : k₁ + 1 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr₁).getD (0 : ℤ)).toNat := by
    rwa [evalInt_uniform_thread_congr (t₂ := 0) huniTr] at hk1s
  have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
  have hcta₁ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
  have hcta₂ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
  obtain ⟨idx₂, _, _, hw₂⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₂ [] []).2.1
    sIdx lp₂ (k₁ + 1) bIdx bbp₂ lg₁ tr₁ bgb₁ bBars₂ body₂ hget₂ hlg0 hk1s0 hb₂ hbgb0
  have hreqSk := skelRounds_take_eq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hpfx
  have hreqB := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hbEq
  have hreqBT := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (barListGuardsEq_take (k := bIdx) hbEq)
  unfold checkAccCpLoopD1BeforeBar at hcp
  simp only [Bool.and_eq_true] at hcp
  obtain ⟨he₁, hissAny⟩ := hcp
  obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
  cases item with
  | loop _ _ _ _ _ _ _ => cases hitemOk
  | op _ p' gIss opIss _ =>
    cases opIss with
    | cpIssue sl sl' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
      obtain ⟨⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, hshSl⟩, himpIss⟩, hwtAny⟩ := hitemOk
      subst hpEq
      have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
      obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
      cases witem with
      | loop _ _ _ _ _ _ _ => cases hwOk
      | op _ pWt gWt opWt _ =>
        cases opWt with
        | cpWait gr =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hwOk
          obtain ⟨⟨hgrSh, himpWt⟩, hwb⟩ := hwOk
          have hlg₁ : evalInt (cutThreadEnv cuts L cid t₁) M₀ lg₁ = some 1 := by
            rw [evalInt_uniform_thread_congr (t₂ := 0) huniLg]; exact hlg0
          have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁)]) M₀ gIss = some 1 := by
            rw [← evalInt_access_to_iter_noPart (p := p₁) hnoIss]
            exact evalInt_guardImplies himpIss ha₁
          have hgWt : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁ + 1)]) M₀ gWt = some 1 :=
            evalInt_guardImpliesShift1 hgIss himpWt
          have hcpMem := evalItemsTagged_mem_loop_cpIssue (t := t₁) hloopMem₁ hitemMem hlg₁ hk₁ hgIss
          obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcpMem
          obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
            (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.2
              sIdx lp₁ (k₁ + 1) pWt bIdx bbp₁ lg₁ tr₁ gWt gr bgb₁ bBars₁ body₁ hget₁ hwb hlg0 hk1s0 hb₁ hbgb0 hgWt
          have hgrEqSl : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁ + 1)]) M₀ gr =
              evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁)]) M₀ sl := by
            rcases hgrSh with hsub | hadd
            · have hge := (symTermEq_iff _ _).mp hsub; subst hge
              rw [evalInt_shiftIter0Sub1 (cutThreadEnv cuts L cid t₁) M₀ [] (by omega) hshSl]; simp
            · have hge := (symTermEq_iff _ _).mp hadd; subst hge
              change evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁ + 1)]) M₀ (shiftIter0Term (-Int.ofNat 1) sl) = _
              rw [evalInt_shiftIter0Term (cutThreadEnv cuts L cid t₁) M₀ [] (by omega : 1 ≤ k₁ + 1) hshSl]; simp
          rw [hgrEqSl] at hW
          exact DrfSummary.syncBefore_of_tagged_two_hops htidC (idx₁ := 1) rfl rfl
            ⟨rfl, by simp [he₁, hsp₁]⟩
            hcta₁ hW rfl (Or.inl ⟨0, rfl⟩) hB rfl (Nat.le_of_lt hltWB)
            hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_of_lt_head hpos₂⟩
            (le_refl _) (by simp [hreqSk, hreqB, hreqBT]) hE (Or.inl rfl) (Or.inl (by simp [hreqSk, hreqB, hreqBT]))
            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
        | _ => cases hwOk
    | _ => cases hitemOk

private theorem syncBefore_of_cpTopViaLoopToAfter_gen
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ sIdx bIdx : Nat} {it₁ it₂ : List (Nat × Nat)}
    {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List Bar0SkelItemP}
    {lp₁ lp₂ bbp₁ bbp₂ p₂' : Nat} {r₂ : List Nat} {lg₁ lg₂ tr₁ tr₂ bgb₁ bgb₂ : SymTerm}
    {bBars₁ bBars₂ : List (Nat × SymTerm)} {body₁ body₂ : List SyncItemSummary}
    (hpart : checkGroupPartition S = true)
    (ht₁ : t₁ < S.sync.ntid) (ht₂ : t₂ < S.sync.ntid)
    (hfind₁ : S.sync.groups.find? (fun g => g.threads.contains t₁) = some grp₁)
    (hfind₂ : S.sync.groups.find? (fun g => g.threads.contains t₂) = some grp₂)
    (hsk₁ : extractBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : extractBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂)
    (hget₁ : sk₁[sIdx]? = some (.loop lp₁ lg₁ tr₁ bBars₁ body₁))
    (hget₂ : sk₂[sIdx]? = some (.loop lp₂ lg₂ tr₂ bBars₂ body₂))
    (hpfx : bar0SkelPrefixSameRounds sIdx sk₁ sk₂ = true)
    (hsameItem : bar0SkelItemSameRounds (.loop lp₁ lg₁ tr₁ bBars₁ body₁) (.loop lp₂ lg₂ tr₂ bBars₂ body₂) = true)
    (hb₁ : bBars₁[bIdx]? = some (bbp₁, bgb₁)) (hb₂ : bBars₂[bIdx]? = some (bbp₂, bgb₂))
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hsp₂ : a₂.syncPath = p₂' :: r₂) (hpos₂ : lp₂ < p₂')
    (hlgImp : guardImpliesLoop a₁.guard lg₁ = true)
    (hbgbImp : guardImplies a₁.guard bgb₁ = true)
    (htrPos : checkLoopTripsPos a₁.guard tr₁ = true)
    (hcp : checkAccCpTopToLoopBar grp₁.items body₁ a₁ bIdx = true)
    (hproxy : (a₁.async || !a₂.async) = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  simp only [bar0SkelItemSameRounds, Bool.and_eq_true] at hsameItem
  have hlgEq : lg₁ = lg₂ := (symTermEq_iff _ _).mp hsameItem.1.1; subst hlgEq
  have htrEq : tr₁ = tr₂ := (symTermEq_iff _ _).mp hsameItem.1.2; subst htrEq
  have hbEq := hsameItem.2
  obtain ⟨huniLg, huniTr, huniBars₁, _⟩ :=
    (extractBar0SkelPlaced_props hsk₁).2 lp₁ lg₁ tr₁ bBars₁ body₁ (List.mem_of_getElem? hget₁)
  have huniBgb₁ : isUniformTerm bgb₁ = true := huniBars₁ (bbp₁, bgb₁) (List.mem_of_getElem? hb₁)
  have hbgbEq : bgb₁ = bgb₂ := by
    have h1 : barListGuardsEq bBars₁ bBars₂ = true := hbEq
    unfold barListGuardsEq at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact (symTermEq_iff _ _).mp (List.all_eq_true.mp h1.2 ((bbp₁, bgb₁), (bbp₂, bgb₂)) (zip_mem_of_getElem? hb₁ hb₂))
  subst hbgbEq
  have ha₁ : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by unfold evalInt; rw [hocc₁.2.2.2]
  have hlg0 : evalInt (cutThreadEnv cuts L cid 0) M₀ lg₁ = some 1 := by
    have := evalInt_guardImpliesLoop hlgImp ha₁
    rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniLg] at this
  have hbgb0 : evalInt (cutThreadEnv cuts L cid 0) M₀ bgb₁ = some 1 := by
    have := evalInt_guardImplies hbgbImp ha₁
    rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₁] at this
  have h0lt : 0 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr₁).getD (0 : ℤ)).toNat := by
    have := tripsPos_of_checkLoopTripsPos ha₁ htrPos
    rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniTr] at this
  have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
  have hcta₁ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
  have hcta₂ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
  obtain ⟨idx₂, _, _, hw₂⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₂ [] []).2.1
    sIdx lp₂ 0 bIdx bbp₂ lg₁ tr₁ bgb₁ bBars₂ body₂ hget₂ hlg0 h0lt hb₂ hbgb0
  have hreqSk := skelRounds_take_eq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hpfx
  have hreqB := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hbEq
  have hreqBT := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (barListGuardsEq_take (k := bIdx) hbEq)
  unfold checkAccCpTopToLoopBar at hcp
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hcp
  obtain ⟨⟨he₁, hitEmpty⟩, hcp⟩ := hcp
  have hit₁ : it₁ = [] := validIters_nil_eq (by have hv := hocc₁.2.2.1; rwa [hitEmpty] at hv)
  cases hsp₁ : a₁.syncPath with
  | nil => rw [hsp₁] at hcp; cases hcp
  | cons pIss r₁ =>
    cases r₁ with
    | cons _ _ => rw [hsp₁] at hcp; cases hcp
    | nil =>
      rw [hsp₁] at hcp
      obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hcp
      cases item with
      | loop _ _ _ _ _ _ _ => cases hitemOk
      | op _ p' gIss opIss _ =>
        cases opIss with
        | cpIssue sl sl' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
          obtain ⟨⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, hnoSl⟩, himpIss⟩, hwtAny⟩ := hitemOk
          subst hpEq
          have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
          obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
          cases witem with
          | loop _ _ _ _ _ _ _ => cases hwOk
          | op _ pWt gWt opWt _ =>
            cases opWt with
            | cpWait gr =>
              simp only [Bool.and_eq_true] at hwOk
              obtain ⟨⟨_, himpWt⟩, hwb⟩ := hwOk
              have hgIss : evalInt (cutThreadEnv cuts L cid t₁) M₀ gIss = some 1 := by
                rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoIss]
                exact evalInt_guardImplies himpIss ha₁
              have hgWt0 : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, 0)]) M₀ gWt = some 1 :=
                evalInt_guardImpliesAtIter0 ha₁ himpWt
              have hcpMem := evalItemsTagged_mem_top_cpIssue (t := t₁) hitemMem hgIss
              obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcpMem
              obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
                (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.2
                  sIdx lp₁ 0 pWt bIdx bbp₁ lg₁ tr₁ gWt sl bgb₁ bBars₁ body₁ hget₁ hwb hlg0 h0lt hb₁ hbgb0 hgWt0
              have hslIter : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, 0)]) M₀ sl =
                  evalInt (cutThreadEnv cuts L cid t₁) M₀ sl := by
                unfold evalInt
                rw [evalVal_noIterOrPartVar (𝕜 := 𝕜) (env₂ := cutThreadEnv cuts L cid t₁) (fun v h1 h2 => by
                  cases v with | iter d => exact absurd rfl (h1 d) | accessPart => exact absurd rfl h2 | _ => rfl) hnoSl]
              rw [hslIter] at hW
              exact DrfSummary.syncBefore_of_tagged_two_hops htidC (idx₁ := 1) rfl rfl
                ⟨rfl, by simp [he₁, hsp₁, hit₁]⟩
                hcta₁ hW rfl (Or.inl ⟨0, rfl⟩) hB rfl (Nat.le_of_lt hltWB)
                hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_of_lt_head hpos₂⟩
                (le_refl _) (by simp [hreqSk, hreqB, hreqBT]) hE (Or.inl rfl) (Or.inl (by simp [hreqSk, hreqB, hreqBT]))
                (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
            | _ => cases hwOk
        | _ => cases hitemOk

private theorem syncBefore_of_sameLoop_bar_gen
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ sIdx delta b₁ b₂ k₁ k₂ : Nat}
    {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List Bar0SkelItemP}
    {lp₁ lp₂ bbp₁ bbp₂ p₁' p₂' : Nat} {lg₁ lg₂ tr₁ tr₂ bgb₁ bgb₂ : SymTerm}
    {bBars₁ bBars₂ : List (Nat × SymTerm)} {body₁ body₂ : List SyncItemSummary}
    (hpart : checkGroupPartition S = true)
    (hno : S.sync.groups.all (fun g => DlfSummary.itemsNoExplicitWaitRound (barObjId 0) g.items) = true)
    (ht₁ : t₁ < S.sync.ntid) (ht₂ : t₂ < S.sync.ntid)
    (hfind₁ : S.sync.groups.find? (fun g => g.threads.contains t₁) = some grp₁)
    (hfind₂ : S.sync.groups.find? (fun g => g.threads.contains t₂) = some grp₂)
    (hsk₁ : extractBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : extractBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂)
    (hget₁ : sk₁[sIdx]? = some (.loop lp₁ lg₁ tr₁ bBars₁ body₁))
    (hget₂ : sk₂[sIdx]? = some (.loop lp₂ lg₂ tr₂ bBars₂ body₂))
    (hpfx : bar0SkelPrefixSameRounds sIdx sk₁ sk₂ = true)
    (hsameItem : bar0SkelItemSameRounds (.loop lp₁ lg₁ tr₁ bBars₁ body₁) (.loop lp₂ lg₂ tr₂ bBars₂ body₂) = true)
    (hb₁ : bBars₁[b₁]? = some (bbp₁, bgb₁)) (hb₂ : bBars₂[b₂]? = some (bbp₂, bgb₂))
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ [(0, k₁)])
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ [(0, k₂)])
    (hsp₁ : a₁.syncPath = [lp₁, p₁']) (hit₁ : a₁.iters = [(0, tr₁)])
    (hsp₂ : a₂.syncPath = [lp₂, p₂']) (hit₂ : a₂.iters = [(0, tr₂)])
    (hlgImp : guardImplies a₁.guard lg₁ = true ∨ guardImplies a₂.guard lg₂ = true)
    (hbgb₁Imp : guardImplies a₁.guard bgb₁ = true ∨ guardImplies a₂.guard bgb₁ = true)
    (hbgb₂Imp : guardImplies a₁.guard bgb₂ = true ∨ guardImplies a₂.guard bgb₂ = true)
    (hpos₂ : bbp₂ < p₂')
    (hkCond : (delta = 0 ∧ (k₁ < k₂ ∨ (k₁ = k₂ ∧ b₁ ≤ b₂))) ∨ (delta = 1 ∧ k₁ < k₂ ∧ b₁ ≤ b₂))
    (hbefore : (delta = 0 ∧ ((a₁.engine = false ∧ p₁' ≤ bbp₁) ∨ checkAccCpLoopD0BeforeBar body₁ a₁ p₁' b₁ = true)) ∨
               (delta = 1 ∧ (a₁.engine = false ∨ checkAccCpLoopD1BeforeBar body₁ a₁ p₁' b₁ = true)))
    (hproxy : (a₁.async || !a₂.async) = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ [(0, k₁)] a₂ t₂ [(0, k₂)] := by
  simp only [bar0SkelItemSameRounds, Bool.and_eq_true] at hsameItem
  have hlgEq : lg₁ = lg₂ := (symTermEq_iff _ _).mp hsameItem.1.1; subst hlgEq
  have htrEq : tr₁ = tr₂ := (symTermEq_iff _ _).mp hsameItem.1.2; subst htrEq
  have hbEq := hsameItem.2
  obtain ⟨huniLg, huniTr, huniBars₁, lsite₁, th₁, hloopMem₁⟩ :=
    (extractBar0SkelPlaced_props hsk₁).2 lp₁ lg₁ tr₁ bBars₁ body₁ (List.mem_of_getElem? hget₁)
  obtain ⟨_, _, huniBars₂, _⟩ :=
    (extractBar0SkelPlaced_props hsk₂).2 lp₂ lg₁ tr₁ bBars₂ body₂ (List.mem_of_getElem? hget₂)
  have huniBgb₁ : isUniformTerm bgb₁ = true := huniBars₁ (bbp₁, bgb₁) (List.mem_of_getElem? hb₁)
  have huniBgb₂ : isUniformTerm bgb₂ = true := huniBars₂ (bbp₂, bgb₂) (List.mem_of_getElem? hb₂)
  have ha₁ : evalInt (accessValEnv cuts L cid t₁ p₁ [(0, k₁)]) M₀ a₁.guard = some 1 := by unfold evalInt; rw [hocc₁.2.2.2]
  have ha₂ : evalInt (accessValEnv cuts L cid t₂ p₂ [(0, k₂)]) M₀ a₂.guard = some 1 := by unfold evalInt; rw [hocc₂.2.2.2]
  have hlg0 : evalInt (cutThreadEnv cuts L cid 0) M₀ lg₁ = some 1 := by
    rcases hlgImp with h1 | h2
    · have := evalInt_guardImplies h1 ha₁; rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniLg] at this
    · have := evalInt_guardImplies h2 ha₂; rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniLg] at this
  have hbgb₁0 : evalInt (cutThreadEnv cuts L cid 0) M₀ bgb₁ = some 1 := by
    rcases hbgb₁Imp with h1 | h2
    · have := evalInt_guardImplies h1 ha₁; rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₁] at this
    · have := evalInt_guardImplies h2 ha₂; rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₁] at this
  have hbgb₂0 : evalInt (cutThreadEnv cuts L cid 0) M₀ bgb₂ = some 1 := by
    rcases hbgb₂Imp with h1 | h2
    · have := evalInt_guardImplies h1 ha₁; rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₂] at this
    · have := evalInt_guardImplies h2 ha₂; rwa [evalInt_uniform_access_to_thread (t₂ := 0) huniBgb₂] at this
  have hk₁ : k₁ < ((evalInt (cutThreadEnv cuts L cid t₁) M₀ tr₁).getD (0 : ℤ)).toNat := by
    have hv₁ := hocc₁.2.2.1; rw [hit₁] at hv₁
    obtain ⟨k₁', hkEq, hlt⟩ := validIters_single_eq hv₁
    injection hkEq with h0 _; injection h0 with _ hke; subst hke
    rwa [evalInt_uniform_iter_thread (t₂ := t₁) huniTr] at hlt
  have hk₂ : k₂ < ((evalInt (cutThreadEnv cuts L cid t₂) M₀ tr₁).getD (0 : ℤ)).toNat := by
    have hv₂ := hocc₂.2.2.1; rw [hit₂] at hv₂
    obtain ⟨k₂', hkEq, hlt⟩ := validIters_single_eq hv₂
    injection hkEq with h0 _; injection h0 with _ hke; subst hke
    rwa [evalInt_uniform_iter_thread (t₂ := t₂) huniTr] at hlt
  have hk₁0 : k₁ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr₁).getD (0 : ℤ)).toNat := by
    rwa [evalInt_uniform_thread_congr (t₂ := 0) huniTr] at hk₁
  have hk₂0 : k₂ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr₁).getD (0 : ℤ)).toNat := by
    rwa [evalInt_uniform_thread_congr (t₂ := 0) huniTr] at hk₂
  have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
  have hcta₁ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
  have hcta₂ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
  obtain ⟨idx₂, _, _, hw₂⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₂ [] []).2.1
    sIdx lp₂ k₂ b₂ bbp₂ lg₁ tr₁ bgb₂ bBars₂ body₂ hget₂ hlg0 hk₂0 hb₂ hbgb₂0
  have hreqSk := skelRounds_take_eq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hpfx
  have hreqB := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hbEq
  have hreqBT₁ := barListRounds_eq_of_guardsEq (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (barListGuardsEq_take (k := b₁) hbEq)
  have hlg₁ : evalInt (cutThreadEnv cuts L cid t₁) M₀ lg₁ = some 1 := by
    rw [evalInt_uniform_thread_congr (t₂ := 0) huniLg]; exact hlg0
  rcases hbefore with ⟨rfl, hbef0⟩ | ⟨rfl, hbef1⟩
  · -- delta = 0
    have hroundLe : (skelRounds cuts L cid M₀ (sk₁.take sIdx) + k₁ * barListRounds cuts L cid M₀ bBars₁ +
        barListRounds cuts L cid M₀ (bBars₁.take b₁)) ≤
        (skelRounds cuts L cid M₀ (sk₂.take sIdx) + k₂ * barListRounds cuts L cid M₀ bBars₂ +
        barListRounds cuts L cid M₀ (bBars₂.take b₂)) := by
      rw [hreqSk, hreqB, hreqBT₁]
      rcases hkCond with ⟨_, hlt | ⟨rfl, hble⟩⟩ | ⟨h01, _⟩
      · have hltB := barListRounds_take_lt (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hb₁ hbgb₁0
        rw [hreqB, hreqBT₁] at hltB
        have hmul : (k₁ + 1) * barListRounds cuts L cid M₀ bBars₂ ≤ k₂ * barListRounds cuts L cid M₀ bBars₂ :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at hmul; omega
      · have hmo := barListRounds_take_mono (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) bBars₂ hble
        omega
      · cases h01
    rcases hbef0 with ⟨he₁, hle₁⟩ | hcp
    · obtain ⟨idx₁, _, hc₁, _⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.1
        sIdx lp₁ k₁ b₁ bbp₁ lg₁ tr₁ bgb₁ bBars₁ body₁ hget₁ hlg0 hk₁0 hb₁ hbgb₁0
      exact DrfSummary.syncBefore_of_tagged_one_hop hcta₁ hc₁ rfl
        ⟨rfl, by simp [he₁, hsp₁]; exact progPosLe_loop_sameIter hle₁⟩
        hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_loop_sameIter hpos₂⟩
        (by simp; exact_mod_cast hroundLe) hE
        (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₂, htLt⟩⟩))
        (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
    · unfold checkAccCpLoopD0BeforeBar at hcp
      simp only [Bool.and_eq_true] at hcp
      obtain ⟨he₁, hissAny⟩ := hcp
      obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
      cases item with
      | loop _ _ _ _ _ _ _ => cases hitemOk
      | op _ p' gIss opIss _ =>
        cases opIss with
        | cpIssue sl sl' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
          obtain ⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, himpIss⟩, hwtAny⟩ := hitemOk
          subst hpEq
          have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
          obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
          cases witem with
          | loop _ _ _ _ _ _ _ => cases hwOk
          | op _ pWt gWt opWt _ =>
            cases opWt with
            | cpWait gr =>
              simp only [Bool.and_eq_true] at hwOk
              obtain ⟨⟨⟨hgrEq, hnoWt⟩, himpWt⟩, hwb⟩ := hwOk
              have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁)]) M₀ gIss = some 1 := by
                rw [← evalInt_access_to_iter_noPart (p := p₁) hnoIss]
                exact evalInt_guardImplies himpIss ha₁
              have hgWt : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁)]) M₀ gWt = some 1 := by
                rw [← evalInt_access_to_iter_noPart (p := p₁) hnoWt]
                exact evalInt_guardImplies himpWt ha₁
              have hcpMem := evalItemsTagged_mem_loop_cpIssue (t := t₁) hloopMem₁ hitemMem hlg₁ hk₁ hgIss
              obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcpMem
              obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
                (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.2
                  sIdx lp₁ k₁ pWt b₁ bbp₁ lg₁ tr₁ gWt sl bgb₁ bBars₁ body₁ hget₁ hwb hlg0 hk₁0 hb₁ hbgb₁0 hgWt
              exact DrfSummary.syncBefore_of_tagged_two_hops htidC (idx₁ := 1) rfl rfl
                ⟨rfl, by simp [he₁, hsp₁]⟩
                hcta₁ hW rfl (Or.inl ⟨0, rfl⟩) hB rfl (Nat.le_of_lt hltWB)
                hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_loop_sameIter hpos₂⟩
                (le_refl _) (by simp; exact_mod_cast hroundLe) hE (Or.inl rfl)
                (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₂, htLt⟩⟩))
                (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
            | _ => cases hwOk
        | _ => cases hitemOk
  · -- delta = 1 (`k₁ < k₂` and `b₁ ≤ b₂`, so `k₁ + 1 ≤ k₂ < trips`)
    have hk12 : k₁ < k₂ ∧ b₁ ≤ b₂ := by
      rcases hkCond with ⟨h10, _⟩ | ⟨_, h⟩
      · cases h10
      · exact h
    have hk1s0 : k₁ + 1 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr₁).getD (0 : ℤ)).toNat := by omega
    have hroundLe : (skelRounds cuts L cid M₀ (sk₁.take sIdx) + (k₁ + 1) * barListRounds cuts L cid M₀ bBars₁ +
        barListRounds cuts L cid M₀ (bBars₁.take b₁)) ≤
        (skelRounds cuts L cid M₀ (sk₂.take sIdx) + k₂ * barListRounds cuts L cid M₀ bBars₂ +
        barListRounds cuts L cid M₀ (bBars₂.take b₂)) := by
      rw [hreqSk, hreqB, hreqBT₁]
      have hmul : (k₁ + 1) * barListRounds cuts L cid M₀ bBars₂ ≤ k₂ * barListRounds cuts L cid M₀ bBars₂ :=
        Nat.mul_le_mul_right _ hk12.1
      have hmo := barListRounds_take_mono (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) bBars₂ hk12.2
      omega
    rcases hbef1 with he₁ | hcp
    · obtain ⟨idx₁, _, hc₁, _⟩ := (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.1
        sIdx lp₁ (k₁ + 1) b₁ bbp₁ lg₁ tr₁ bgb₁ bBars₁ body₁ hget₁ hlg0 hk1s0 hb₁ hbgb₁0
      exact DrfSummary.syncBefore_of_tagged_one_hop hcta₁ hc₁ rfl
        ⟨rfl, by simp [he₁, hsp₁]; exact progPosLe_loop_ltIter (by omega)⟩
        hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_loop_sameIter hpos₂⟩
        (by simp; exact_mod_cast hroundLe) hE
        (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₂, htLt⟩⟩))
        (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
    · unfold checkAccCpLoopD1BeforeBar at hcp
      simp only [Bool.and_eq_true] at hcp
      obtain ⟨he₁, hissAny⟩ := hcp
      obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
      cases item with
      | loop _ _ _ _ _ _ _ => cases hitemOk
      | op _ p' gIss opIss _ =>
        cases opIss with
        | cpIssue sl sl' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
          obtain ⟨⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, hshSl⟩, himpIss⟩, hwtAny⟩ := hitemOk
          subst hpEq
          have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
          obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
          cases witem with
          | loop _ _ _ _ _ _ _ => cases hwOk
          | op _ pWt gWt opWt _ =>
            cases opWt with
            | cpWait gr =>
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hwOk
              obtain ⟨⟨hgrSh, himpWt⟩, hwb⟩ := hwOk
              have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁)]) M₀ gIss = some 1 := by
                rw [← evalInt_access_to_iter_noPart (p := p₁) hnoIss]
                exact evalInt_guardImplies himpIss ha₁
              have hgWt : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁ + 1)]) M₀ gWt = some 1 :=
                evalInt_guardImpliesShift1 hgIss himpWt
              have hcpMem := evalItemsTagged_mem_loop_cpIssue (t := t₁) hloopMem₁ hitemMem hlg₁ hk₁ hgIss
              obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcpMem
              obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
                (evalItemsTagged_bar0Skel_foldl cuts L cid M₀ hsk₁ [] []).2.2
                  sIdx lp₁ (k₁ + 1) pWt b₁ bbp₁ lg₁ tr₁ gWt gr bgb₁ bBars₁ body₁ hget₁ hwb hlg0 hk1s0 hb₁ hbgb₁0 hgWt
              have hgrEqSl : evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁ + 1)]) M₀ gr =
                  evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁)]) M₀ sl := by
                rcases hgrSh with hsub | hadd
                · have hge := (symTermEq_iff _ _).mp hsub; subst hge
                  rw [evalInt_shiftIter0Sub1 (cutThreadEnv cuts L cid t₁) M₀ [] (by omega) hshSl]; simp
                · have hge := (symTermEq_iff _ _).mp hadd; subst hge
                  change evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) [(0, k₁ + 1)]) M₀ (shiftIter0Term (-Int.ofNat 1) sl) = _
                  rw [evalInt_shiftIter0Term (cutThreadEnv cuts L cid t₁) M₀ [] (by omega : 1 ≤ k₁ + 1) hshSl]; simp
              rw [hgrEqSl] at hW
              exact DrfSummary.syncBefore_of_tagged_two_hops htidC (idx₁ := 1) rfl rfl
                ⟨rfl, by simp [he₁, hsp₁]⟩
                hcta₁ hW rfl (Or.inl ⟨0, rfl⟩) hB rfl (Nat.le_of_lt hltWB)
                hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, by rw [hsp₂]; exact progPosLt_loop_sameIter hpos₂⟩
                (le_refl _) (by simp; exact_mod_cast hroundLe) hE (Or.inl rfl)
                (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₂, htLt⟩⟩))
                (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
            | _ => cases hwOk
        | _ => cases hitemOk

/-! ## 6. O(1) Bundled Row Replay & Master `TrackedSharedDRF` Theorems -/

/-- Bundled per-access row for O(1) upper-triangular replay over `BarLoopPairRule`. -/
structure BarLoopRow where
  acc : SharedAccessSummary
  bl : BarLoopAccData
  iv? : Option (ℤ × ℤ)
  pureRef? : Option (ℤ × Nat)
  modIdxs : List (Nat × Nat)

def zipBarLoopRows : List SharedAccessSummary →
    List BarLoopAccData →
    List (Option (ℤ × ℤ)) →
    List (Option (ℤ × Nat)) →
    List (List (Nat × Nat)) → List BarLoopRow
  | a :: as, bl :: bls, iv :: ivs, p :: ps, m :: ms =>
    { acc := a, bl, iv? := iv, pureRef? := p, modIdxs := m } :: zipBarLoopRows as bls ivs ps ms
  | _, _, _, _, _ => []

private theorem zipBarLoopRows_getElem? :
    ∀ {accs : List SharedAccessSummary} {bls : List BarLoopAccData}
      {ivs : List (Option (ℤ × ℤ))} {ps : List (Option (ℤ × Nat))} {ms : List (List (Nat × Nat))}
      {i : Nat} {a : SharedAccessSummary},
      bls.length = accs.length → ivs.length = accs.length → ps.length = accs.length → ms.length = accs.length →
      accs[i]? = some a →
      ∃ row, (zipBarLoopRows accs bls ivs ps ms)[i]? = some row ∧
        row.acc = a ∧ bls[i]? = some row.bl ∧ ivs[i]? = some row.iv? ∧
        ps[i]? = some row.pureRef? ∧ ms[i]? = some row.modIdxs
  | [], _, _, _, _, _, _, _, _, _, _, ha => by simp at ha
  | a₀ :: as, bls, ivs, ps, ms, i, a, hbl, hiv, hp, hm, ha => by
    cases bls with
    | nil => simp at hbl
    | cons bl₀ bls' =>
      cases ivs with
      | nil => simp at hiv
      | cons iv₀ ivs' =>
        cases ps with
        | nil => simp at hp
        | cons p₀ ps' =>
          cases ms with
          | nil => simp at hm
          | cons m₀ ms' =>
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
              exact ⟨{ acc := a₀, bl := bl₀, iv? := iv₀, pureRef? := p₀, modIdxs := m₀ },
                rfl, rfl, rfl, rfl, rfl, rfl⟩
            | succ i' =>
              simp only [List.length_cons, Nat.succ.injEq] at hbl hiv hp hm
              simp only [zipBarLoopRows, List.getElem?_cons_succ] at ha ⊢
              exact zipBarLoopRows_getElem? hbl hiv hp hm ha

def checkBarLoopRow (f : BarLoopRow → BarLoopRow → BarLoopPairRule → Bool) (x : BarLoopRow) :
    List BarLoopRow → List BarLoopPairRule → Bool
  | [], [] => true
  | y :: ys, r :: rs => f x y r && checkBarLoopRow f x ys rs
  | _, _ => false

def checkBarLoopUpperRows (f : Bool → BarLoopRow → BarLoopRow → BarLoopPairRule → Bool) :
    List BarLoopRow → List (List BarLoopPairRule) → Bool
  | [], [] => true
  | x :: xs, (r0 :: rs) :: rows =>
    f true x x r0 && checkBarLoopRow (f false) x xs rs && checkBarLoopUpperRows f xs rows
  | _, _ => false

private theorem checkBarLoopRow_sound {f : BarLoopRow → BarLoopRow → BarLoopPairRule → Bool} {x : BarLoopRow} :
    ∀ {ys : List BarLoopRow} {rs : List BarLoopPairRule},
      checkBarLoopRow f x ys rs = true →
      ∀ {k : Nat} {y : BarLoopRow}, ys[k]? = some y → ∃ r, f x y r = true
  | [], [], _, _, _, hy => by simp at hy
  | [], _ :: _, h, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _ => by cases h
  | y₀ :: ys, r₀ :: rs, h, k, y, hy => by
    simp only [checkBarLoopRow, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy; exact ⟨r₀, h.1⟩
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hy; exact checkBarLoopRow_sound h.2 hy

private theorem checkBarLoopUpperRows_sound {f : Bool → BarLoopRow → BarLoopRow → BarLoopPairRule → Bool} :
    ∀ {xs : List BarLoopRow} {rows : List (List BarLoopPairRule)},
      checkBarLoopUpperRows f xs rows = true →
      ∀ {i j : Nat} {x y : BarLoopRow}, i ≤ j → xs[i]? = some x → xs[j]? = some y →
        ∃ r, f (i == j) x y r = true
  | [], [], _, _, _, _, _, _, hx, _ => by simp at hx
  | [], _ :: _, h, _, _, _, _, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _, _, _, _, _ => by cases h
  | _ :: _, [] :: _, h, _, _, _, _, _, _, _ => by cases h
  | x₀ :: xs, (r₀ :: rs) :: rows, h, i, j, x, y, hij, hx, hy => by
    simp only [checkBarLoopUpperRows, Bool.and_eq_true] at h
    obtain ⟨⟨hdiag, hrow⟩, hrest⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy; exact ⟨r₀, hdiag⟩
      | succ j' => simp only [List.getElem?_cons_succ] at hy; exact checkBarLoopRow_sound hrow hy
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hx hy
        have hbeq : ((i' + 1) == (j' + 1)) = (i' == j') := by by_cases h : i' = j' <;> simp [h]
        rw [hbeq]
        exact checkBarLoopUpperRows_sound hrest (by omega) hx hy

private def checkLoopCrossOne (il₁ il₂ : InLoopAccData) : LoopCrossRule → Bool
  | .bar delta b₁ b₂ =>
    if delta == 0 then
      match il₁.befBars.find? (fun e => e.1 == b₁ && !e.2.1), il₂.aftBars.find? (fun e => e.1 == b₂) with
      | some (_, _, imp₁), some (_, imp₂) => imp₁ && imp₂
      | _, _ => false
    else if delta == 1 then
      decide (b₁ ≤ b₂) &&
      match il₁.cross1Bars.find? (fun e => e.1 == b₁ && !e.2.1), il₂.aftBars.find? (fun e => e.1 == b₂) with
      | some (_, _, imp₁), some (_, imp₂) => imp₁ && imp₂
      | _, _ => false
    else false
  | .cpBar delta b₁ b₂ =>
    if delta == 0 then
      match il₁.befBars.find? (fun e => e.1 == b₁ && e.2.1), il₂.aftBars.find? (fun e => e.1 == b₂) with
      | some (_, _, imp₁), some (_, imp₂) => imp₁ && imp₂
      | _, _ => false
    else if delta == 1 then
      decide (b₁ ≤ b₂) &&
      match il₁.cross1Bars.find? (fun e => e.1 == b₁ && e.2.1), il₂.aftBars.find? (fun e => e.1 == b₂) with
      | some (_, _, imp₁), some (_, imp₂) => imp₁ && imp₂
      | _, _ => false
    else false

private def checkLoopSameTidRule (S : DrfSummary) (inLoop isSame : Bool)
    (pool : List (List (Nat × ℤ))) (idx₁? : Option (Nat × Nat))
    (a₁ a₂ : SharedAccessSummary) : LoopSameTidRule → Bool
  | .diffGroups =>
    match idx₁? with
    | some (p₁, idx₁) =>
      match pool[idx₁]? with
      | some vs₁ => vs₁.all (fun p => !pureTidAllowed a₂.guard (Nat.div p.1 p₁))
      | none => false
    | none => (activeTids S.ntid a₁.guard).all (fun t => !pureTidAllowed a₂.guard t)
  | .guardContra =>
    if inLoop then guardsContradictSameTidIter a₁.guard a₂.guard
    else guardsContradictSameTidRev a₁.guard a₂.guard
  | .progOrder =>
    if inLoop then
      a₁.group == a₂.group &&
      match a₁.syncPath, a₂.syncPath with
      | [_, p₁], [_, p₂] =>
        (!a₁.engine && (a₁.async || !a₂.async) && (p₁ < p₂ || (p₁ == p₂ && a₁.syncOrder < a₂.syncOrder))) ||
        (!a₂.engine && (a₂.async || !a₁.async) && (p₂ < p₁ || (p₂ == p₁ && a₂.syncOrder < a₁.syncOrder)))
      | _, _ => false
    else checkStaticProgOrder isSame a₁ a₂
  | .selfPartDisj =>
    isSame && (inLoop || a₁.iters.isEmpty) && checkSelfPartDisj a₁

private def checkSplitTidRow (S : DrfSummary) (inLoop isSame : Bool)
    (pool : List (List (Nat × ℤ)))
    (mmPool : List (Option (Nat × Nat)))
    (disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ))
    (x y : BarLoopRow) (diff : DiffTidRule) (same : LoopSameTidRule) : Bool :=
  match diff with
  | .pureTid =>
    match x.pureRef?, y.pureRef? with
    | some (o₁, idx₁), some (o₂, idx₂) =>
      let delta := (o₂ - o₁) % 4294967296
      ((match mmPool[idx₁]?, mmPool[idx₂]? with
        | some mm₁, some mm₂ => checkBoundsDisj32N mm₁ mm₂ x.acc.bytes y.acc.bytes delta
        | _, _ => false) ||
       disjs.contains (2, idx₁, x.acc.parts, x.acc.bytes, idx₂, y.acc.parts, y.acc.bytes, delta)) &&
      checkLoopSameTidRule S inLoop isSame pool (some (x.acc.parts, idx₁)) x.acc y.acc same
    | _, _ => false
  | .pureTidMod m =>
    decide (3 ≤ m) &&
    match x.modIdxs.find? (·.1 == m), y.modIdxs.find? (·.1 == m) with
    | some (_, idx₁), some (_, idx₂) =>
      disjs.contains (m, idx₁, 1, x.acc.bytes, idx₂, 1, y.acc.bytes, 0) &&
      checkLoopSameTidRule S inLoop isSame pool (some (1, idx₁)) x.acc y.acc same
    | _, _ => false

/-- O(1) pair checker over pre-verified `BarLoopRow`s. -/
def checkBarLoopPairRowRule (S : DrfSummary)
    (skelPairs : List (Nat × Nat × Nat))
    (pool : List (List (Nat × ℤ)))
    (mmPool : List (Option (Nat × Nat)))
    (disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ))
    (isSame : Bool) (x y : BarLoopRow) : BarLoopPairRule → Bool
  | .readOnly => !(x.acc.write || y.acc.write)
  | .benignSameAddr => checkBenignSameAddr x.acc y.acc
  | .skelTopBar true sIdx =>
    (x.acc.async || !y.acc.async) && skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    match x.bl.skelTopBef.find? (fun e => e.1 == sIdx && !e.2.1), y.bl.skelTopAft.find? (·.1 == sIdx) with
    | some (_, _, imp₁), some (_, imp₂) => imp₁ || imp₂
    | _, _ => false
  | .skelTopBar false sIdx =>
    (y.acc.async || !x.acc.async) && skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    match y.bl.skelTopBef.find? (fun e => e.1 == sIdx && !e.2.1), x.bl.skelTopAft.find? (·.1 == sIdx) with
    | some (_, _, imp₁), some (_, imp₂) => imp₁ || imp₂
    | _, _ => false
  | .cpSkelTopBar true sIdx =>
    (x.acc.async || !y.acc.async) && skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    match x.bl.skelTopBef.find? (fun e => e.1 == sIdx && e.2.1), y.bl.skelTopAft.find? (·.1 == sIdx) with
    | some (_, _, imp₁), some (_, imp₂) => imp₁ || imp₂
    | _, _ => false
  | .cpSkelTopBar false sIdx =>
    (y.acc.async || !x.acc.async) && skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    match y.bl.skelTopBef.find? (fun e => e.1 == sIdx && e.2.1), x.bl.skelTopAft.find? (·.1 == sIdx) with
    | some (_, _, imp₁), some (_, imp₂) => imp₁ || imp₂
    | _, _ => false
  | .beforeToLoopBar true sIdx bIdx =>
    (x.acc.async || !y.acc.async) && skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    match x.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && !e.2.2.1), y.bl.inLoop? with
    | some (_, _, _, imp₁, _), some il₂ =>
      il₂.sIdx == sIdx && il₂.impLg &&
      match il₂.aftBars.find? (·.1 == bIdx) with
      | some (_, imp₂) => imp₁ || imp₂
      | none => false
    | _, _ => false
  | .beforeToLoopBar false sIdx bIdx =>
    (y.acc.async || !x.acc.async) && skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    match y.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && !e.2.2.1), x.bl.inLoop? with
    | some (_, _, _, imp₁, _), some il₂ =>
      il₂.sIdx == sIdx && il₂.impLg &&
      match il₂.aftBars.find? (·.1 == bIdx) with
      | some (_, imp₂) => imp₁ || imp₂
      | none => false
    | _, _ => false
  | .cpTopToLoopBar true sIdx bIdx =>
    (x.acc.async || !y.acc.async) && skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    match x.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && e.2.2.1), y.bl.inLoop? with
    | some (_, _, _, imp₁, _), some il₂ =>
      il₂.sIdx == sIdx && il₂.impLg &&
      match il₂.aftBars.find? (·.1 == bIdx) with
      | some (_, imp₂) => imp₁ || imp₂
      | none => false
    | _, _ => false
  | .cpTopToLoopBar false sIdx bIdx =>
    (y.acc.async || !x.acc.async) && skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    match y.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && e.2.2.1), x.bl.inLoop? with
    | some (_, _, _, imp₁, _), some il₂ =>
      il₂.sIdx == sIdx && il₂.impLg &&
      match il₂.aftBars.find? (·.1 == bIdx) with
      | some (_, imp₂) => imp₁ || imp₂
      | none => false
    | _, _ => false
  | .loopToAfterBar true sIdx bIdx =>
    (x.acc.async || !y.acc.async) && skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    y.bl.afterLoop.contains sIdx &&
    match x.bl.inLoop? with
    | some il₁ =>
      il₁.sIdx == sIdx && il₁.impLg &&
      match il₁.befBars.find? (fun e => e.1 == bIdx && !e.2.1) with
      | some (_, _, imp₁) => imp₁
      | none => false
    | none => false
  | .loopToAfterBar false sIdx bIdx =>
    (y.acc.async || !x.acc.async) && skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    x.bl.afterLoop.contains sIdx &&
    match y.bl.inLoop? with
    | some il₁ =>
      il₁.sIdx == sIdx && il₁.impLg &&
      match il₁.befBars.find? (fun e => e.1 == bIdx && !e.2.1) with
      | some (_, _, imp₁) => imp₁
      | none => false
    | none => false
  | .cpLoopToAfterBar true sIdx bIdx =>
    (x.acc.async || !y.acc.async) && skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    y.bl.afterLoop.contains sIdx &&
    match x.bl.inLoop? with
    | some il₁ =>
      il₁.sIdx == sIdx && il₁.impLg &&
      match il₁.befBars.find? (fun e => e.1 == bIdx && e.2.1) with
      | some (_, _, imp₁) => imp₁
      | none => false
    | none => false
  | .cpLoopToAfterBar false sIdx bIdx =>
    (y.acc.async || !x.acc.async) && skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    x.bl.afterLoop.contains sIdx &&
    match y.bl.inLoop? with
    | some il₁ =>
      il₁.sIdx == sIdx && il₁.impLg &&
      match il₁.befBars.find? (fun e => e.1 == bIdx && e.2.1) with
      | some (_, _, imp₁) => imp₁
      | none => false
    | none => false
  | .cpLoopCross1ToAfterBar true sIdx bIdx =>
    (x.acc.async || !y.acc.async) && skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    y.bl.afterLoop.contains sIdx &&
    match x.bl.inLoop? with
    | some il₁ =>
      il₁.sIdx == sIdx && il₁.impLg && il₁.notLast &&
      match il₁.cross1Bars.find? (fun e => e.1 == bIdx && e.2.1) with
      | some (_, _, imp₁) => imp₁
      | none => false
    | none => false
  | .cpLoopCross1ToAfterBar false sIdx bIdx =>
    (y.acc.async || !x.acc.async) && skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    x.bl.afterLoop.contains sIdx &&
    match y.bl.inLoop? with
    | some il₁ =>
      il₁.sIdx == sIdx && il₁.impLg && il₁.notLast &&
      match il₁.cross1Bars.find? (fun e => e.1 == bIdx && e.2.1) with
      | some (_, _, imp₁) => imp₁
      | none => false
    | none => false
  | .cpTopViaLoopToAfterBar true sIdx bIdx =>
    (x.acc.async || !y.acc.async) && skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    y.bl.afterLoop.contains sIdx &&
    match x.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && e.2.2.1) with
    | some (_, _, _, imp₁, viaPos) => imp₁ && viaPos
    | none => false
  | .cpTopViaLoopToAfterBar false sIdx bIdx =>
    (y.acc.async || !x.acc.async) && skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    x.bl.afterLoop.contains sIdx &&
    match y.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && e.2.2.1) with
    | some (_, _, _, imp₁, viaPos) => imp₁ && viaPos
    | none => false
  | .sameLoop sIdx fwd bwd same =>
    (x.acc.async == y.acc.async) &&
    skelPairs.contains (x.acc.group, y.acc.group, sIdx) &&
    skelPairs.contains (y.acc.group, x.acc.group, sIdx) &&
    match x.bl.inLoop?, y.bl.inLoop? with
    | some il₁, some il₂ =>
      il₁.sIdx == sIdx && il₂.sIdx == sIdx && (il₁.impLg || il₂.impLg) &&
      checkLoopCrossOne il₁ il₂ fwd &&
      checkLoopCrossOne il₂ il₁ bwd &&
      match same with
      | .bar true bIdx =>
        match il₁.befBars.find? (fun e => e.1 == bIdx && !e.2.1), il₂.aftBars.find? (·.1 == bIdx) with
        | some (_, _, imp₁), some (_, imp₂) => imp₁ && imp₂
        | _, _ => false
      | .bar false bIdx =>
        match il₂.befBars.find? (fun e => e.1 == bIdx && !e.2.1), il₁.aftBars.find? (·.1 == bIdx) with
        | some (_, _, imp₁), some (_, imp₂) => imp₁ && imp₂
        | _, _ => false
      | .cpBar true bIdx =>
        match il₁.befBars.find? (fun e => e.1 == bIdx && e.2.1), il₂.aftBars.find? (·.1 == bIdx) with
        | some (_, _, imp₁), some (_, imp₂) => imp₁ && imp₂
        | _, _ => false
      | .cpBar false bIdx =>
        match il₂.befBars.find? (fun e => e.1 == bIdx && e.2.1), il₁.aftBars.find? (·.1 == bIdx) with
        | some (_, _, imp₁), some (_, imp₂) => imp₁ && imp₂
        | _, _ => false
      | .intervalDisj =>
        match x.iv?, y.iv? with
        | some iv₁, some iv₂ => checkIntervalDisjCached (some iv₁) (some iv₂) x.acc.bytes y.acc.bytes
        | _, _ => false
      | .pureTidAll =>
        match x.pureRef?, y.pureRef? with
        | some (o₁, idx₁), some (o₂, idx₂) =>
          let delta := (o₂ - o₁) % 4294967296
          (match mmPool[idx₁]?, mmPool[idx₂]? with
           | some mm₁, some mm₂ => checkBoundsDisj32N mm₁ mm₂ x.acc.bytes y.acc.bytes delta
           | _, _ => false) ||
          disjs.contains (0, idx₁, x.acc.parts, x.acc.bytes, idx₂, y.acc.parts, y.acc.bytes, delta)
        | _, _ => false
      | .pureTidSelf =>
        isSame &&
        match x.pureRef? with
        | some (_, idx₁) => disjs.contains (1, idx₁, x.acc.parts, x.acc.bytes, idx₁, x.acc.parts, x.acc.bytes, 0)
        | none => false
      | .splitTid diff sm => checkSplitTidRow S true isSame pool mmPool disjs x y diff sm
    | _, _ => false
  | .intervalDisj =>
    match x.iv?, y.iv? with
    | some iv₁, some iv₂ => checkIntervalDisjCached (some iv₁) (some iv₂) x.acc.bytes y.acc.bytes
    | _, _ => false
  | .pureTidAll =>
    match x.pureRef?, y.pureRef? with
    | some (o₁, idx₁), some (o₂, idx₂) =>
      let delta := (o₂ - o₁) % 4294967296
      (match mmPool[idx₁]?, mmPool[idx₂]? with
       | some mm₁, some mm₂ => checkBoundsDisj32N mm₁ mm₂ x.acc.bytes y.acc.bytes delta
       | _, _ => false) ||
      disjs.contains (0, idx₁, x.acc.parts, x.acc.bytes, idx₂, y.acc.parts, y.acc.bytes, delta)
    | _, _ => false
  | .pureTidSelf =>
    isSame && x.acc.iters.isEmpty &&
    match x.pureRef? with
    | some (_, idx₁) => disjs.contains (1, idx₁, x.acc.parts, x.acc.bytes, idx₁, x.acc.parts, x.acc.bytes, 0)
    | none => false
  | .splitTid diff sm => checkSplitTidRow S false isSame pool mmPool disjs x y diff sm

/-- Check every upper-triangular pair via O(1) `checkBarLoopUpperRows` on pre-verified tables. -/
def DrfSummary.checkBarLoopPairRows (S : DrfSummary)
    (skelPairs : List (Nat × Nat × Nat))
    (barLoopAccs : List BarLoopAccData)
    (ivs : List (Option (ℤ × ℤ)))
    (pool : List (List (Nat × ℤ)))
    (pureRefs : List (Option (ℤ × Nat)))
    (modIdxs : List (List (Nat × Nat)))
    (disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ))
    (ruleRows : List (List BarLoopPairRule)) : Bool :=
  checkGroupPartition S &&
  S.sync.groups.all (fun g => DlfSummary.itemsNoExplicitWaitRound (barObjId 0) g.items) &&
  forceOptNatPairListRevK (pool.map (fun vs => poolMinMaxN (poolToNat vs))) [] fun mmPool =>
    checkBarLoopUpperRows (checkBarLoopPairRowRule S skelPairs pool mmPool disjs)
      (zipBarLoopRows S.sharedAccesses barLoopAccs ivs pureRefs modIdxs) ruleRows

private theorem skel_of_precomp {S : DrfSummary}
    {skelPairs : List (Nat × Nat × Nat)} {barLoopAccs : List BarLoopAccData}
    (hbl : checkPrecompBarLoopTable S skelPairs barLoopAccs = true)
    {i : Nat} {a : SharedAccessSummary} {d : BarLoopAccData} {grp : SyncGroupSummary}
    (ha : S.sharedAccesses[i]? = some a) (hd : barLoopAccs[i]? = some d)
    (hg : S.sync.groups[a.group]? = some grp) :
    ∃ sk, extractBar0SkelPlaced S.sync.ntid grp.items = some sk ∧
      checkBarLoopAccData S.sync.ntid grp sk a d = true := by
  unfold checkPrecompBarLoopTable at hbl
  simp only [Bool.and_eq_true] at hbl
  have hm := List.all_eq_true.mp hbl.2 (a, d) (zip_mem_of_getElem? ha hd)
  simp only [hg, List.getElem?_map, Option.map_some] at hm
  cases hsk : extractBar0SkelPlaced S.sync.ntid grp.items with
  | none => rw [hsk] at hm; cases hm
  | some sk => rw [hsk] at hm; exact ⟨sk, rfl, hm⟩

private theorem skelPair_of_precomp {S : DrfSummary}
    {skelPairs : List (Nat × Nat × Nat)} {barLoopAccs : List BarLoopAccData}
    (hbl : checkPrecompBarLoopTable S skelPairs barLoopAccs = true)
    {g₁ g₂ sIdx : Nat} {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List Bar0SkelItemP}
    (hmem : (g₁, g₂, sIdx) ∈ skelPairs)
    (hg₁ : S.sync.groups[g₁]? = some grp₁) (hg₂ : S.sync.groups[g₂]? = some grp₂)
    (hsk₁ : extractBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : extractBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂) :
    ∃ it₁ it₂, sk₁[sIdx]? = some it₁ ∧ sk₂[sIdx]? = some it₂ ∧
      bar0SkelPrefixSameRounds sIdx sk₁ sk₂ = true ∧ bar0SkelItemSameRounds it₁ it₂ = true := by
  unfold checkPrecompBarLoopTable at hbl
  simp only [Bool.and_eq_true] at hbl
  have hm := List.all_eq_true.mp hbl.1.2 (g₁, g₂, sIdx) hmem
  unfold checkSkelPair at hm
  simp only [List.getElem?_map, hg₁, hg₂, Option.map_some, hsk₁, hsk₂] at hm
  cases h1 : sk₁[sIdx]? with
  | none => rw [h1] at hm; cases hm
  | some it₁ =>
    cases h2 : sk₂[sIdx]? with
    | none => rw [h1, h2] at hm; cases hm
    | some it₂ =>
      rw [h1, h2] at hm; simp only [Bool.and_eq_true] at hm
      exact ⟨it₁, it₂, rfl, rfl, hm.1, hm.2⟩

private theorem evalTidList_mem_bl {f : Nat → Option ℤ} :
    ∀ {ts : List Nat} {vs : List (Nat × ℤ)},
      evalTidList f ts = some vs → ∀ t ∈ ts, ∃ z, f t = some z ∧ (t, z) ∈ vs
  | [], _, _, _, h => by cases h
  | t₀ :: ts, vs, h, t, ht => by
    simp only [evalTidList] at h
    cases hf : f t₀ with
    | none => rw [hf] at h; cases h
    | some z₀ =>
      cases hr : evalTidList f ts with
      | none => rw [hf, hr] at h; cases h
      | some rest =>
        rw [hf, hr] at h; simp only [Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact ⟨z₀, hf, List.mem_cons_self ..⟩
        · obtain ⟨z, hfz, hzv⟩ := evalTidList_mem_bl hr t hmem
          exact ⟨z, hfz, List.mem_cons_of_mem _ hzv⟩

private theorem DrfSummary.trackedSharedDRF_of_barLoopRows_gen {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {skelPairs : List (Nat × Nat × Nat)}
    {barLoopAccs : List BarLoopAccData}
    {ivs : List (Option (ℤ × ℤ))}
    {pool : List (List (Nat × ℤ))}
    {pureRefs : List (Option (ℤ × Nat))}
    {modReps : List (Nat × ℤ × Nat × Nat)}
    {modIdxs : List (List (Nat × Nat))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    {ruleRows : List (List BarLoopPairRule)}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hbl : checkPrecompBarLoopTable S skelPairs barLoopAccs = true)
    (hiv : IntervalsSpec (𝕜 := 𝕜) S ivs)
    (hpure : PureAddrsSpec (𝕜 := 𝕜) S pool pureRefs)
    (hmod : checkPrecompModAddrs S pool modReps modIdxs = true)
    (hdisj : checkPrecompDisjMode pool disjs = true)
    (hchk : S.checkBarLoopPairRows skelPairs barLoopAccs ivs pool pureRefs modIdxs disjs ruleRows = true) :
    S.TrackedSharedDRF ms params binding Safe := by
  unfold DrfSummary.checkBarLoopPairRows at hchk
  rw [forceOptNatPairListRevK_eq] at hchk
  simp only [List.reverse_nil, List.nil_append, Bool.and_eq_true] at hchk
  obtain ⟨⟨hpart, hno⟩, hrows⟩ := hchk
  have hntid : S.ntid = S.sync.ntid := by
    unfold checkGroupPartition at hpart; simp only [Bool.and_eq_true, beq_iff_eq] at hpart; exact hpart.1.1.1
  have hblLen : barLoopAccs.length = S.sharedAccesses.length := by
    unfold checkPrecompBarLoopTable at hbl; simp only [Bool.and_eq_true, beq_iff_eq] at hbl; exact hbl.1.1
  have hivLen : ivs.length = S.sharedAccesses.length := hiv.1
  have hpLen : pureRefs.length = S.sharedAccesses.length := hpure.1
  have hmLen : modIdxs.length = S.sharedAccesses.length := by
    unfold checkPrecompModAddrs at hmod; simp only [Bool.and_eq_true, beq_iff_eq] at hmod; exact hmod.1.2
  apply DrfSummary.trackedSharedDRF_of_upper
  intro i hi j hj hij
  unfold DrfSummary.TrackedPairSafe
  have hnoExt := (dynamicCopyWg_false_of_checkGroupPartition hpart).2
  simp only [hnoExt, Bool.false_eq_true, ↓reduceIte]
  cases ha₁ : S.sharedAccesses[i]? with
  | none => have := List.getElem?_eq_none_iff.mp ha₁; omega
  | some a₁ =>
    cases ha₂ : S.sharedAccesses[j]? with
    | none => have := List.getElem?_eq_none_iff.mp ha₂; omega
    | some a₂ =>
      obtain ⟨row₁, hrow₁, hacc₁, hbl₁g, hiv₁g, hp₁g, hm₁g⟩ := zipBarLoopRows_getElem? hblLen hivLen hpLen hmLen ha₁
      obtain ⟨row₂, hrow₂, hacc₂, hbl₂g, hiv₂g, hp₂g, hm₂g⟩ := zipBarLoopRows_getElem? hblLen hivLen hpLen hmLen ha₂
      obtain ⟨rule, h2⟩ := checkBarLoopUpperRows_sound hrows hij hrow₁ hrow₂
      have ha₁Mem : a₁ ∈ S.sharedAccesses := List.mem_of_getElem? ha₁
      have ha₂Mem : a₂ ∈ S.sharedAccesses := List.mem_of_getElem? ha₂
      have hsame : i = j → a₁ = a₂ := fun heq => by subst heq; rw [ha₁] at ha₂; exact Option.some.inj ha₂
      intro hw L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
      obtain ⟨hE, hN, hG1, _⟩ := hdlf L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
      obtain ⟨ht₁, grp₁, hg₁, hfind₁⟩ := find?_group_of_active hpart ha₁Mem hocc₁
      obtain ⟨ht₂, grp₂, hg₂, hfind₂⟩ := find?_group_of_active hpart ha₂Mem hocc₂
      obtain ⟨sk₁, hsk₁, hblOk₁⟩ := skel_of_precomp hbl ha₁ hbl₁g hg₁
      obtain ⟨sk₂, hsk₂, hblOk₂⟩ := skel_of_precomp hbl ha₂ hbl₂g hg₂
      -- Shared helper for `checkSplitTidRow` (used in both top-level and `sameLoop` same-iter)
      have handleSplit : ∀ (inLoop : Bool) (diff : DiffTidRule) (sm : LoopSameTidRule),
          (inLoop = true → ∃ k, it₁ = [(0, k)] ∧ it₂ = [(0, k)] ∧
            (a₁.group = a₂.group → ∃ lp p₁' p₂', a₁.syncPath = [lp, p₁'] ∧ a₂.syncPath = [lp, p₂'])) →
          checkSplitTidRow S inLoop (i == j) pool (pool.map (fun vs => poolMinMaxN (poolToNat vs))) disjs row₁ row₂ diff sm = true →
          S.SyncHbOrdered L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ ∨
          ∀ addr₁ addr₂,
            evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
            evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
            DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
            BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
              (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
        intro inLoop diff sm hin hsp
        unfold checkSplitTidRow at hsp
        rw [hacc₁, hacc₂] at hsp
        have handleSameSm : ∀ (idx₁? : Option (Nat × Nat)),
            (∀ p₁m idx₁, idx₁? = some (p₁m, idx₁) →
              ∃ vs₁, pool[idx₁]? = some vs₁ ∧ ∃ k₁ z₁, (k₁, z₁) ∈ vs₁ ∧ k₁ / p₁m = t₁) →
            t₁ = t₂ →
            checkLoopSameTidRule S inLoop (i == j) pool idx₁? a₁ a₂ sm = true →
            S.SyncHbOrdered L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ ∨
            ∀ addr₁ addr₂,
              evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
              evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
              DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
              BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
                (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
          intro idx₁? hidx hteq hsm
          subst hteq
          cases sm with
          | diffGroups =>
            unfold checkLoopSameTidRule at hsm
            cases idx₁? with
            | none =>
              have hm₁ := mem_activeTids_of_active hocc₁
              have ha₂p : pureTidAllowed a₂.guard t₁ = true := (List.mem_filter.mp (mem_activeTids_of_active hocc₂)).2
              have hnot := List.all_eq_true.mp hsm t₁ hm₁
              simp [ha₂p] at hnot
            | some pi =>
              rcases pi with ⟨p₁m, idx₁⟩
              obtain ⟨vs₁, hpool₁, k₁, z₁, hm₁, hdiv⟩ := hidx p₁m idx₁ rfl
              dsimp only at hsm
              rw [hpool₁] at hsm
              have ha₂p : pureTidAllowed a₂.guard t₁ = true := (List.mem_filter.mp (mem_activeTids_of_active hocc₂)).2
              have hnot := List.all_eq_true.mp hsm (k₁, z₁) hm₁
              change (!pureTidAllowed a₂.guard (k₁ / p₁m)) = true at hnot
              rw [hdiv] at hnot; simp [ha₂p] at hnot
          | guardContra =>
            unfold checkLoopSameTidRule at hsm
            cases inLoop with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hsm
              exact absurd (guardsContradictSameTidRev_sound hsm hocc₁.2.2.2 hocc₂.2.2.2) id
            | true =>
              simp only [↓reduceIte] at hsm
              obtain ⟨k, hit1, hit2, _⟩ := hin rfl
              subst hit1; subst hit2
              exact absurd (guardsContradictSameTidIter_sound hsm hocc₁.2.2.2 hocc₂.2.2.2) id
          | progOrder =>
            unfold checkLoopSameTidRule at hsm
            cases inLoop with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hsm
              exact Or.inl (syncHbOrdered_of_progOrder hsame hocc₁ hocc₂ hne hsm)
            | true =>
              simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsm
              obtain ⟨k, hit1, hit2, hlpFn⟩ := hin rfl
              obtain ⟨lp, p₁', p₂', hsp₁, hsp₂⟩ := hlpFn hsm.1
              subst hit1; subst hit2
              rw [hsp₁, hsp₂] at hsm
              exact Or.inl (sameIter_progOrder_sound (fun _ _ _ => trivial) hsm.1 hsp₁ hsp₂ hsm.2)
          | selfPartDisj =>
            unfold checkLoopSameTidRule at hsm
            simp only [Bool.and_eq_true, beq_iff_eq] at hsm
            obtain ⟨⟨hij, hitOk⟩, hspd⟩ := hsm
            have haEq : a₁ = a₂ := hsame hij
            subst hij; subst haEq
            have hitE : it₁ = it₂ := by
              cases inLoop with
              | true =>
                obtain ⟨k, hit1, hit2, _⟩ := hin rfl
                rw [hit1, hit2]
              | false =>
                simp only [Bool.false_or, List.isEmpty_iff] at hitOk
                have hv₁ := hocc₁.2.2.1; rw [hitOk] at hv₁
                have hv₂ := hocc₂.2.2.1; rw [hitOk] at hv₂
                rw [validIters_nil_eq hv₁, validIters_nil_eq hv₂]
            subst hitE
            have hpNe : p₁ ≠ p₂ := fun hp => hne (by simp [hp])
            right; intro addr₁ addr₂ he1 he2
            exact Or.inl (disjointMod_of_checkSelfPartDisj hspd hocc₁ hocc₂ hpNe he1 he2)
        cases diff with
        | pureTid =>
          cases ho₁ : row₁.pureRef? with
          | none => rw [ho₁] at hsp; cases hsp
          | some pr₁ =>
            cases ho₂ : row₂.pureRef? with
            | none => rw [ho₁, ho₂] at hsp; cases hsp
            | some pr₂ =>
              rcases pr₁ with ⟨o₁, idx₁⟩; rcases pr₂ with ⟨o₂, idx₂⟩
              rw [ho₁, ho₂] at hsp; simp only [Bool.and_eq_true] at hsp
              obtain ⟨hdiff, hsm⟩ := hsp
              rw [ho₁] at hp₁g; rw [ho₂] at hp₂g
              obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpure.2 ha₁ hp₁g
              obtain ⟨core₂, vs₂, hsp₂, hpool₂, hev₂⟩ := hpure.2 ha₂ hp₂g
              have hdiv₁ : (t₁ * a₁.parts + p₁) / a₁.parts = t₁ := by
                have hp1Lt := hocc₁.2.1; have hpos : 0 < a₁.parts := by omega
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp1Lt, Nat.zero_add]
              have hdiv₂ : (t₂ * a₂.parts + p₂) / a₂.parts = t₂ := by
                have hp2Lt := hocc₂.2.1; have hpos : 0 < a₂.parts := by omega
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp2Lt, Nat.zero_add]
              by_cases hteq : t₁ = t₂
              · apply handleSameSm (some (a₁.parts, idx₁)) _ hteq hsm
                intro p₁m idx₁' heq
                injection heq with hpair; injection hpair with hpEq hiEq; subst hpEq; subst hiEq
                obtain ⟨z₁, _, hm₁⟩ := hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁
                exact ⟨vs₁, hpool₁, t₁ * a₁.parts + p₁, z₁, hm₁, hdiv₁⟩
              · have hdivNe : (t₁ * a₁.parts + p₁) / a₁.parts ≠ (t₂ * a₂.parts + p₂) / a₂.parts := by
                  rw [hdiv₁, hdiv₂]; exact hteq
                have hcached : ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → k₁ / a₁.parts ≠ k₂ / a₂.parts →
                    DisjointMod 4294967296 x₁ a₁.bytes
                      (if ((o₂ - o₁) % 4294967296) == 0 then x₂ else (x₂ + (o₂ - o₁) % 4294967296) % 4294967296) a₂.bytes := by
                  simp only [Bool.or_eq_true, List.getElem?_map, hpool₁, hpool₂, Option.map_some] at hdiff
                  rcases hdiff with hbb | hmem
                  · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
                  · exact precompDisjMode_2_get hdisj (List.contains_iff_mem.mp hmem) hpool₁ hpool₂
                obtain ⟨z₁, hz₁, hm₁⟩ := hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁
                obtain ⟨z₂, hz₂, hm₂⟩ := hev₂ L cid M₀ cuts t₂ p₂ it₂ hocc₂
                right; intro addr₁ addr₂ he1 he2
                refine Or.inl (disj_of_pureTidSplit (diffOnly := false)
                  (vs₁ := [(t₁ * a₁.parts + p₁, z₁)]) (vs₂ := [(t₂ * a₂.parts + p₂, z₂)])
                  hocc₁ hocc₂ (fun h => by cases h) hsp₁ hsp₂
                  ⟨z₁, hz₁, List.mem_singleton.mpr rfl⟩ ⟨z₂, hz₂, List.mem_singleton.mpr rfl⟩
                  (fun k₁ x₁ k₂ x₂ h1 h2 _ => by
                    simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
                    obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
                    exact hcached _ _ _ _ hm₁ hm₂ hdivNe)
                  addr₁ addr₂ he1 he2)
        | pureTidMod m =>
          dsimp only at hsp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
          obtain ⟨hm3, hsp⟩ := hsp
          cases hf₁ : row₁.modIdxs.find? (·.1 == m) with
          | none => rw [hf₁] at hsp; cases hsp
          | some p₁m =>
            cases hf₂ : row₂.modIdxs.find? (·.1 == m) with
            | none => rw [hf₁, hf₂] at hsp; cases hsp
            | some p₂m =>
              rw [hf₁, hf₂] at hsp
              have hm₁Mem := List.mem_of_find?_eq_some hf₁
              have hm₂Mem := List.mem_of_find?_eq_some hf₂
              have hm₁Eq : p₁m.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf₁)
              have hm₂Eq : p₂m.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf₂)
              rcases p₁m with ⟨m₁, idx₁⟩; rcases p₂m with ⟨m₂, idx₂⟩
              simp only at hm₁Eq hm₂Eq; subst hm₁Eq; subst hm₂Eq
              simp only [Bool.and_eq_true] at hsp
              obtain ⟨hdiff, hsm⟩ := hsp
              obtain ⟨off₁, core₁, vs₁, hm1Pos, hdvd, hsp₁, hpool₁, hev₁⟩ := precompModAddrs_get hmod ha₁ hm₁g hm₁Mem
              obtain ⟨off₂, core₂, vs₂, _, _, hsp₂, hpool₂, hev₂⟩ := precompModAddrs_get hmod ha₂ hm₂g hm₂Mem
              by_cases hteq : t₁ = t₂
              · apply handleSameSm (some (1, idx₁)) _ hteq hsm
                intro p₁' idx₁' heq
                injection heq with hpair; injection hpair with hpEq hiEq; subst hpEq; subst hiEq
                obtain ⟨z₁, _, hm₁⟩ := evalTidList_mem_bl hev₁ t₁ (mem_activeTids_of_active hocc₁)
                exact ⟨vs₁, hpool₁, t₁, z₁, hm₁, Nat.div_one t₁⟩
              · have hcached := precompDisjMode_mod_get hdisj hm3 (List.contains_iff_mem.mp hdiff) hpool₁ hpool₂
                right; intro addr₁ addr₂ he1 he2
                exact Or.inl (disj_of_pureTidModSplit_sem hocc₁ hocc₂ (fun _ => hteq) hm1Pos hdvd
                  hsp₁ hsp₂ hev₁ hev₂ hcached addr₁ addr₂ he1 he2)
      -- Helper to unpack `checkBarLoopAccData` conjuncts cleanly
      unfold checkBarLoopAccData at hblOk₁ hblOk₂
      simp only [Bool.and_eq_true] at hblOk₁ hblOk₂
      have hblP₁ := hblOk₁
      have hblP₂ := hblOk₂
      -- Now dispatch on `rule`
      cases rule with
      | readOnly =>
        simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.not_eq_true', Bool.or_eq_false_iff] at h2
        rcases hw with h | h <;> simp [h] at h2
      | benignSameAddr =>
        simp only [checkBarLoopPairRowRule, hacc₁, hacc₂] at h2
        right; intro addr₁ addr₂ hev₁ hev₂
        exact Or.inr (benign_of_checkBenignSameAddr h2 addr₁ addr₂ hev₁ hev₂)
      | skelTopBar dir sIdx =>
        cases dir
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨hproxy, hsp⟩, hmatch⟩ := h2
          cases hf1 : row₂.bl.skelTopBef.find? (fun e => e.1 == sIdx && !e.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            cases hf2 : row₁.bl.skelTopAft.find? (·.1 == sIdx) with
            | none => rw [hf1, hf2] at hmatch; cases hmatch
            | some e2 =>
              rw [hf1, hf2] at hmatch
              have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1 he2
              rcases e1 with ⟨s1, cp1, imp1⟩; rcases e2 with ⟨s2, imp2⟩
              dsimp only at he1 he2; obtain ⟨rfl, rfl⟩ := he1; subst he2
              obtain ⟨it₂, it₁, hget₂, hget₁, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₂ hg₁ hsk₂ hsk₁
              have h1 := List.all_eq_true.mp hblP₂.1.1.1.1 _ (List.mem_of_find?_eq_some hf1)
              have h2a := List.all_eq_true.mp hblP₁.1.1.1.2 _ (List.mem_of_find?_eq_some hf2)
              rw [hget₂] at h1; rw [hget₁] at h2a
              cases it₂ with
              | loop _ _ _ _ _ => cases h1
              | bar bp₂ gb₂ =>
                cases it₁ with
                | loop _ _ _ _ _ => cases h2a
                | bar bp₁ gb₁ =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte] at h1 h2a hmatch
                  have himp : guardImplies a₂.guard gb₂ = true ∨ guardImplies a₁.guard gb₁ = true := by
                    rcases hmatch with rfl | rfl
                    · left; simpa using h1.1
                    · right; simpa using h2a.1
                  exact Or.inl (Or.inr (syncBefore_of_skelTopBar_gen hpart ht₂ ht₁ hfind₂ hfind₁ hsk₂ hsk₁
                    hget₂ hget₁ hpfx hsi hocc₂ hocc₁ himp h2a.2 (Or.inl h1.2) hproxy hE hN hG1))
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨hproxy, hsp⟩, hmatch⟩ := h2
          cases hf1 : row₁.bl.skelTopBef.find? (fun e => e.1 == sIdx && !e.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            cases hf2 : row₂.bl.skelTopAft.find? (·.1 == sIdx) with
            | none => rw [hf1, hf2] at hmatch; cases hmatch
            | some e2 =>
              rw [hf1, hf2] at hmatch
              have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1 he2
              rcases e1 with ⟨s1, cp1, imp1⟩; rcases e2 with ⟨s2, imp2⟩
              dsimp only at he1 he2; obtain ⟨rfl, rfl⟩ := he1; subst he2
              obtain ⟨it₁, it₂, hget₁, hget₂, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₁ hg₂ hsk₁ hsk₂
              have h1 := List.all_eq_true.mp hblP₁.1.1.1.1 _ (List.mem_of_find?_eq_some hf1)
              have h2a := List.all_eq_true.mp hblP₂.1.1.1.2 _ (List.mem_of_find?_eq_some hf2)
              rw [hget₁] at h1; rw [hget₂] at h2a
              cases it₁ with
              | loop _ _ _ _ _ => cases h1
              | bar bp₁ gb₁ =>
                cases it₂ with
                | loop _ _ _ _ _ => cases h2a
                | bar bp₂ gb₂ =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte] at h1 h2a hmatch
                  have himp : guardImplies a₁.guard gb₁ = true ∨ guardImplies a₂.guard gb₂ = true := by
                    rcases hmatch with rfl | rfl
                    · left; simpa using h1.1
                    · right; simpa using h2a.1
                  exact Or.inl (Or.inl (syncBefore_of_skelTopBar_gen hpart ht₁ ht₂ hfind₁ hfind₂ hsk₁ hsk₂
                    hget₁ hget₂ hpfx hsi hocc₁ hocc₂ himp h2a.2 (Or.inl h1.2) hproxy hE hN hG1))
      | cpSkelTopBar dir sIdx =>
        cases dir
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨hproxy, hsp⟩, hmatch⟩ := h2
          cases hf1 : row₂.bl.skelTopBef.find? (fun e => e.1 == sIdx && e.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            cases hf2 : row₁.bl.skelTopAft.find? (·.1 == sIdx) with
            | none => rw [hf1, hf2] at hmatch; cases hmatch
            | some e2 =>
              rw [hf1, hf2] at hmatch
              have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
              simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
              rcases e1 with ⟨s1, cp1, imp1⟩; rcases e2 with ⟨s2, imp2⟩
              dsimp only at he1 he2; obtain ⟨rfl, rfl⟩ := he1; subst he2
              obtain ⟨it₂, it₁, hget₂, hget₁, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₂ hg₁ hsk₂ hsk₁
              have h1 := List.all_eq_true.mp hblP₂.1.1.1.1 _ (List.mem_of_find?_eq_some hf1)
              have h2a := List.all_eq_true.mp hblP₁.1.1.1.2 _ (List.mem_of_find?_eq_some hf2)
              rw [hget₂] at h1; rw [hget₁] at h2a
              cases it₂ with
              | loop _ _ _ _ _ => cases h1
              | bar bp₂ gb₂ =>
                cases it₁ with
                | loop _ _ _ _ _ => cases h2a
                | bar bp₁ gb₁ =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true, ↓reduceIte] at h1 h2a hmatch
                  have himp : guardImplies a₂.guard gb₂ = true ∨ guardImplies a₁.guard gb₁ = true := by
                    rcases hmatch with rfl | rfl
                    · left; simpa using h1.1
                    · right; simpa using h2a.1
                  exact Or.inl (Or.inr (syncBefore_of_skelTopBar_gen hpart ht₂ ht₁ hfind₂ hfind₁ hsk₂ hsk₁
                    hget₂ hget₁ hpfx hsi hocc₂ hocc₁ himp h2a.2 (Or.inr h1.2) hproxy hE hN hG1))
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨hproxy, hsp⟩, hmatch⟩ := h2
          cases hf1 : row₁.bl.skelTopBef.find? (fun e => e.1 == sIdx && e.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            cases hf2 : row₂.bl.skelTopAft.find? (·.1 == sIdx) with
            | none => rw [hf1, hf2] at hmatch; cases hmatch
            | some e2 =>
              rw [hf1, hf2] at hmatch
              have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
              simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
              rcases e1 with ⟨s1, cp1, imp1⟩; rcases e2 with ⟨s2, imp2⟩
              dsimp only at he1 he2; obtain ⟨rfl, rfl⟩ := he1; subst he2
              obtain ⟨it₁, it₂, hget₁, hget₂, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₁ hg₂ hsk₁ hsk₂
              have h1 := List.all_eq_true.mp hblP₁.1.1.1.1 _ (List.mem_of_find?_eq_some hf1)
              have h2a := List.all_eq_true.mp hblP₂.1.1.1.2 _ (List.mem_of_find?_eq_some hf2)
              rw [hget₁] at h1; rw [hget₂] at h2a
              cases it₁ with
              | loop _ _ _ _ _ => cases h1
              | bar bp₁ gb₁ =>
                cases it₂ with
                | loop _ _ _ _ _ => cases h2a
                | bar bp₂ gb₂ =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true, ↓reduceIte] at h1 h2a hmatch
                  have himp : guardImplies a₁.guard gb₁ = true ∨ guardImplies a₂.guard gb₂ = true := by
                    rcases hmatch with rfl | rfl
                    · left; simpa using h1.1
                    · right; simpa using h2a.1
                  exact Or.inl (Or.inl (syncBefore_of_skelTopBar_gen hpart ht₁ ht₂ hfind₁ hfind₂ hsk₁ hsk₂
                    hget₁ hget₂ hpfx hsi hocc₁ hocc₂ himp h2a.2 (Or.inr h1.2) hproxy hE hN hG1))
      | beforeToLoopBar dir sIdx bIdx =>
        cases dir
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨hproxy, hsp⟩, hmatch⟩ := h2
          cases hf1 : row₂.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && !e.2.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            cases hil : row₁.bl.inLoop? with
            | none => rw [hf1, hil] at hmatch; cases hmatch
            | some il₁ =>
              rw [hf1, hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              obtain ⟨⟨hsEq, himpLg⟩, hm2⟩ := hmatch; subst hsEq
              cases hf2 : il₁.aftBars.find? (·.1 == bIdx) with
              | none => rw [hf2] at hm2; cases hm2
              | some e2 =>
                rw [hf2] at hm2
                have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1 he2
                rcases e1 with ⟨s1, b1, cp1, imp1, via1⟩; rcases e2 with ⟨b2, imp2⟩
                dsimp only at he1 he2; obtain ⟨⟨hs1, hb1⟩, hcp1⟩ := he1; subst s1; subst b1; subst cp1; subst b2
                obtain ⟨it₂, it₁, hget₂, hget₁, hpfx, hsi⟩ :=
                  skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₂ hg₁ hsk₂ hsk₁
                have h1 := List.all_eq_true.mp hblP₂.1.1.2 _ (List.mem_of_find?_eq_some hf1)
                have h2l := hblP₁.2; rw [hil] at h2l; dsimp only at h2l
                rw [hget₂] at h1; rw [hget₁] at h2l
                cases it₂ with
                | bar _ _ => cases h1
                | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                  cases it₁ with
                  | bar _ _ => cases h2l
                  | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                    cases hsp₁ : a₁.syncPath with
                    | nil => rw [hsp₁] at h2l; cases h2l
                    | cons lp₁' r₁ =>
                      cases r₁ with
                      | nil => rw [hsp₁] at h2l; cases h2l
                      | cons p₁' r₁' =>
                        cases r₁' with
                        | cons _ _ => rw [hsp₁] at h2l; cases h2l
                        | nil =>
                          cases hit₁ : a₁.iters with
                          | nil => rw [hsp₁, hit₁] at h2l; cases h2l
                          | cons ip₁ ir₁ =>
                            rcases ip₁ with ⟨d₁, tr₁'⟩
                            cases d₁ with
                            | succ _ => rw [hsp₁, hit₁] at h2l; cases h2l
                            | zero =>
                              cases ir₁ with
                              | cons _ _ => rw [hsp₁, hit₁] at h2l; cases h2l
                              | nil =>
                                rw [hsp₁, hit₁] at h2l
                                simp only [Bool.and_eq_true, beq_iff_eq] at h2l
                                obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, _⟩, _⟩, haftOk⟩ := h2l
                                subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                                have haftE := List.all_eq_true.mp haftOk _ (List.mem_of_find?_eq_some hf2)
                                dsimp only at h1 haftE
                                cases hb₂ : bBars₂[bIdx]? with
                                | none => rw [hb₂] at h1; cases h1
                                | some bb₂ =>
                                  cases hb₁ : bBars₁[bIdx]? with
                                  | none => rw [hb₁] at haftE; cases haftE
                                  | some bb₁ =>
                                    rcases bb₂ with ⟨bbp₂, bgb₂⟩; rcases bb₁ with ⟨bbp₁, bgb₁⟩
                                    rw [hb₂] at h1; rw [hb₁] at haftE
                                    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                                      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 haftE hm2 hlgOk
                                    have hlgImp' : guardImplies a₁.guard lg₁ = true := by simpa [himpLg] using hlgOk
                                    have hbgbImp : guardImplies a₂.guard bgb₂ = true ∨ guardImplies a₁.guard bgb₁ = true := by
                                      rcases hm2 with rfl | rfl
                                      · left; simpa using h1.1.1
                                      · right; simpa using haftE.1
                                    cases hsp₂ : a₂.syncPath with
                                    | nil => rw [hsp₂] at h1; simp at h1
                                    | cons p₂' r₂ =>
                                      rw [hsp₂] at h1; simp only [decide_eq_true_eq] at h1
                                      exact Or.inl (Or.inr (syncBefore_of_beforeToLoop_gen hpart hno ht₂ ht₁ hfind₂ hfind₁
                                        hsk₂ hsk₁ hget₂ hget₁ hpfx hsi hb₂ hb₁ hocc₂ hocc₁ hsp₁ hit₁
                                        hlgImp' hbgbImp haftE.2 (Or.inl ⟨h1.2.1, p₂', r₂, hsp₂, h1.2.2⟩) hproxy hE hN hG1))
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨hproxy, hsp⟩, hmatch⟩ := h2
          cases hf1 : row₁.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && !e.2.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            cases hil : row₂.bl.inLoop? with
            | none => rw [hf1, hil] at hmatch; cases hmatch
            | some il₂ =>
              rw [hf1, hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              obtain ⟨⟨hsEq, himpLg⟩, hm2⟩ := hmatch; subst hsEq
              cases hf2 : il₂.aftBars.find? (·.1 == bIdx) with
              | none => rw [hf2] at hm2; cases hm2
              | some e2 =>
                rw [hf2] at hm2
                have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1 he2
                rcases e1 with ⟨s1, b1, cp1, imp1, via1⟩; rcases e2 with ⟨b2, imp2⟩
                dsimp only at he1 he2; obtain ⟨⟨hs1, hb1⟩, hcp1⟩ := he1; subst s1; subst b1; subst cp1; subst b2
                obtain ⟨it₁, it₂, hget₁, hget₂, hpfx, hsi⟩ :=
                  skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₁ hg₂ hsk₁ hsk₂
                have h1 := List.all_eq_true.mp hblP₁.1.1.2 _ (List.mem_of_find?_eq_some hf1)
                have h2l := hblP₂.2; rw [hil] at h2l; dsimp only at h2l
                rw [hget₁] at h1; rw [hget₂] at h2l
                cases it₁ with
                | bar _ _ => cases h1
                | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                  cases it₂ with
                  | bar _ _ => cases h2l
                  | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                    cases hsp₂ : a₂.syncPath with
                    | nil => rw [hsp₂] at h2l; cases h2l
                    | cons lp₂' r₂ =>
                      cases r₂ with
                      | nil => rw [hsp₂] at h2l; cases h2l
                      | cons p₂' r₂' =>
                        cases r₂' with
                        | cons _ _ => rw [hsp₂] at h2l; cases h2l
                        | nil =>
                          cases hit₂ : a₂.iters with
                          | nil => rw [hsp₂, hit₂] at h2l; cases h2l
                          | cons ip₂ ir₂ =>
                            rcases ip₂ with ⟨d₂, tr₂'⟩
                            cases d₂ with
                            | succ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                            | zero =>
                              cases ir₂ with
                              | cons _ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                              | nil =>
                                rw [hsp₂, hit₂] at h2l
                                simp only [Bool.and_eq_true, beq_iff_eq] at h2l
                                obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, _⟩, _⟩, haftOk⟩ := h2l
                                subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                                have haftE := List.all_eq_true.mp haftOk _ (List.mem_of_find?_eq_some hf2)
                                dsimp only at h1 haftE
                                cases hb₁ : bBars₁[bIdx]? with
                                | none => rw [hb₁] at h1; cases h1
                                | some bb₁ =>
                                  cases hb₂ : bBars₂[bIdx]? with
                                  | none => rw [hb₂] at haftE; cases haftE
                                  | some bb₂ =>
                                    rcases bb₁ with ⟨bbp₁, bgb₁⟩; rcases bb₂ with ⟨bbp₂, bgb₂⟩
                                    rw [hb₁] at h1; rw [hb₂] at haftE
                                    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                                      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 haftE hm2 hlgOk
                                    have hlgImp' : guardImplies a₂.guard lg₂ = true := by simpa [himpLg] using hlgOk
                                    have hbgbImp : guardImplies a₁.guard bgb₁ = true ∨ guardImplies a₂.guard bgb₂ = true := by
                                      rcases hm2 with rfl | rfl
                                      · left; simpa using h1.1.1
                                      · right; simpa using haftE.1
                                    cases hsp₁ : a₁.syncPath with
                                    | nil => rw [hsp₁] at h1; simp at h1
                                    | cons p₁' r₁ =>
                                      rw [hsp₁] at h1; simp only [decide_eq_true_eq] at h1
                                      exact Or.inl (Or.inl (syncBefore_of_beforeToLoop_gen hpart hno ht₁ ht₂ hfind₁ hfind₂
                                        hsk₁ hsk₂ hget₁ hget₂ hpfx hsi hb₁ hb₂ hocc₁ hocc₂ hsp₂ hit₂
                                        hlgImp' hbgbImp haftE.2 (Or.inl ⟨h1.2.1, p₁', r₁, hsp₁, h1.2.2⟩) hproxy hE hN hG1))
      | cpTopToLoopBar dir sIdx bIdx =>
        cases dir
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨hproxy, hsp⟩, hmatch⟩ := h2
          cases hf1 : row₂.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && e.2.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            cases hil : row₁.bl.inLoop? with
            | none => rw [hf1, hil] at hmatch; cases hmatch
            | some il₁ =>
              rw [hf1, hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              obtain ⟨⟨hsEq, himpLg⟩, hm2⟩ := hmatch; subst hsEq
              cases hf2 : il₁.aftBars.find? (·.1 == bIdx) with
              | none => rw [hf2] at hm2; cases hm2
              | some e2 =>
                rw [hf2] at hm2
                have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
                rcases e1 with ⟨s1, b1, cp1, imp1, via1⟩; rcases e2 with ⟨b2, imp2⟩
                dsimp only at he1 he2; obtain ⟨⟨hs1, hb1⟩, hcp1⟩ := he1; subst s1; subst b1; subst cp1; subst b2
                obtain ⟨it₂, it₁, hget₂, hget₁, hpfx, hsi⟩ :=
                  skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₂ hg₁ hsk₂ hsk₁
                have h1 := List.all_eq_true.mp hblP₂.1.1.2 _ (List.mem_of_find?_eq_some hf1)
                have h2l := hblP₁.2; rw [hil] at h2l; dsimp only at h2l
                rw [hget₂] at h1; rw [hget₁] at h2l
                cases it₂ with
                | bar _ _ => cases h1
                | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                  cases it₁ with
                  | bar _ _ => cases h2l
                  | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                    cases hsp₁ : a₁.syncPath with
                    | nil => rw [hsp₁] at h2l; cases h2l
                    | cons lp₁' r₁ =>
                      cases r₁ with
                      | nil => rw [hsp₁] at h2l; cases h2l
                      | cons p₁' r₁' =>
                        cases r₁' with
                        | cons _ _ => rw [hsp₁] at h2l; cases h2l
                        | nil =>
                          cases hit₁ : a₁.iters with
                          | nil => rw [hsp₁, hit₁] at h2l; cases h2l
                          | cons ip₁ ir₁ =>
                            rcases ip₁ with ⟨d₁, tr₁'⟩
                            cases d₁ with
                            | succ _ => rw [hsp₁, hit₁] at h2l; cases h2l
                            | zero =>
                              cases ir₁ with
                              | cons _ _ => rw [hsp₁, hit₁] at h2l; cases h2l
                              | nil =>
                                rw [hsp₁, hit₁] at h2l
                                simp only [Bool.and_eq_true, beq_iff_eq] at h2l
                                obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, _⟩, _⟩, haftOk⟩ := h2l
                                subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                                have haftE := List.all_eq_true.mp haftOk _ (List.mem_of_find?_eq_some hf2)
                                dsimp only at h1 haftE
                                cases hb₂ : bBars₂[bIdx]? with
                                | none => rw [hb₂] at h1; cases h1
                                | some bb₂ =>
                                  cases hb₁ : bBars₁[bIdx]? with
                                  | none => rw [hb₁] at haftE; cases haftE
                                  | some bb₁ =>
                                    rcases bb₂ with ⟨bbp₂, bgb₂⟩; rcases bb₁ with ⟨bbp₁, bgb₁⟩
                                    rw [hb₂] at h1; rw [hb₁] at haftE
                                    simp only [Bool.and_eq_true, Bool.or_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 haftE hm2 hlgOk
                                    have hlgImp' : guardImplies a₁.guard lg₁ = true := by simpa [himpLg] using hlgOk
                                    have hbgbImp : guardImplies a₂.guard bgb₂ = true ∨ guardImplies a₁.guard bgb₁ = true := by
                                      rcases hm2 with rfl | rfl
                                      · left; simpa using h1.1.1
                                      · right; simpa using haftE.1
                                    exact Or.inl (Or.inr (syncBefore_of_beforeToLoop_gen hpart hno ht₂ ht₁ hfind₂ hfind₁
                                      hsk₂ hsk₁ hget₂ hget₁ hpfx hsi hb₂ hb₁ hocc₂ hocc₁ hsp₁ hit₁
                                      hlgImp' hbgbImp haftE.2 (Or.inr h1.2) hproxy hE hN hG1))
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨hproxy, hsp⟩, hmatch⟩ := h2
          cases hf1 : row₁.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && e.2.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            cases hil : row₂.bl.inLoop? with
            | none => rw [hf1, hil] at hmatch; cases hmatch
            | some il₂ =>
              rw [hf1, hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              obtain ⟨⟨hsEq, himpLg⟩, hm2⟩ := hmatch; subst hsEq
              cases hf2 : il₂.aftBars.find? (·.1 == bIdx) with
              | none => rw [hf2] at hm2; cases hm2
              | some e2 =>
                rw [hf2] at hm2
                have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
                rcases e1 with ⟨s1, b1, cp1, imp1, via1⟩; rcases e2 with ⟨b2, imp2⟩
                dsimp only at he1 he2; obtain ⟨⟨hs1, hb1⟩, hcp1⟩ := he1; subst s1; subst b1; subst cp1; subst b2
                obtain ⟨it₁, it₂, hget₁, hget₂, hpfx, hsi⟩ :=
                  skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₁ hg₂ hsk₁ hsk₂
                have h1 := List.all_eq_true.mp hblP₁.1.1.2 _ (List.mem_of_find?_eq_some hf1)
                have h2l := hblP₂.2; rw [hil] at h2l; dsimp only at h2l
                rw [hget₁] at h1; rw [hget₂] at h2l
                cases it₁ with
                | bar _ _ => cases h1
                | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                  cases it₂ with
                  | bar _ _ => cases h2l
                  | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                    cases hsp₂ : a₂.syncPath with
                    | nil => rw [hsp₂] at h2l; cases h2l
                    | cons lp₂' r₂ =>
                      cases r₂ with
                      | nil => rw [hsp₂] at h2l; cases h2l
                      | cons p₂' r₂' =>
                        cases r₂' with
                        | cons _ _ => rw [hsp₂] at h2l; cases h2l
                        | nil =>
                          cases hit₂ : a₂.iters with
                          | nil => rw [hsp₂, hit₂] at h2l; cases h2l
                          | cons ip₂ ir₂ =>
                            rcases ip₂ with ⟨d₂, tr₂'⟩
                            cases d₂ with
                            | succ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                            | zero =>
                              cases ir₂ with
                              | cons _ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                              | nil =>
                                rw [hsp₂, hit₂] at h2l
                                simp only [Bool.and_eq_true, beq_iff_eq] at h2l
                                obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, _⟩, _⟩, haftOk⟩ := h2l
                                subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                                have haftE := List.all_eq_true.mp haftOk _ (List.mem_of_find?_eq_some hf2)
                                dsimp only at h1 haftE
                                cases hb₁ : bBars₁[bIdx]? with
                                | none => rw [hb₁] at h1; cases h1
                                | some bb₁ =>
                                  cases hb₂ : bBars₂[bIdx]? with
                                  | none => rw [hb₂] at haftE; cases haftE
                                  | some bb₂ =>
                                    rcases bb₁ with ⟨bbp₁, bgb₁⟩; rcases bb₂ with ⟨bbp₂, bgb₂⟩
                                    rw [hb₁] at h1; rw [hb₂] at haftE
                                    simp only [Bool.and_eq_true, Bool.or_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 haftE hm2 hlgOk
                                    have hlgImp' : guardImplies a₂.guard lg₂ = true := by simpa [himpLg] using hlgOk
                                    have hbgbImp : guardImplies a₁.guard bgb₁ = true ∨ guardImplies a₂.guard bgb₂ = true := by
                                      rcases hm2 with rfl | rfl
                                      · left; simpa using h1.1.1
                                      · right; simpa using haftE.1
                                    exact Or.inl (Or.inl (syncBefore_of_beforeToLoop_gen hpart hno ht₁ ht₂ hfind₁ hfind₂
                                      hsk₁ hsk₂ hget₁ hget₂ hpfx hsi hb₁ hb₂ hocc₁ hocc₂ hsp₂ hit₂
                                      hlgImp' hbgbImp haftE.2 (Or.inr h1.2) hproxy hE hN hG1))
      | loopToAfterBar dir sIdx bIdx =>
        cases dir
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨hproxy, hsp⟩, haftL⟩, hmatch⟩ := h2
          cases hil : row₂.bl.inLoop? with
          | none => rw [hil] at hmatch; cases hmatch
          | some il₂ =>
            rw [hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨hsEq, himpLg⟩, hm2⟩ := hmatch; subst hsEq
            cases hf1 : il₂.befBars.find? (fun e => e.1 == bIdx && !e.2.1) with
            | none => rw [hf1] at hm2; cases hm2
            | some e1 =>
              rw [hf1] at hm2
              have he1 := List.find?_some hf1
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1
              rcases e1 with ⟨b1, cp1, imp1⟩
              dsimp only at he1 hm2; obtain ⟨hb1, hcp1⟩ := he1; subst b1; subst cp1; subst hm2
              obtain ⟨it₂, it₁, hget₂, hget₁, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₂ hg₁ hsk₂ hsk₁
              have haL := List.all_eq_true.mp hblP₁.1.2 il₂.sIdx (List.contains_iff_mem.mp haftL)
              have h2l := hblP₂.2; rw [hil] at h2l; dsimp only at h2l
              rw [hget₂] at h2l; rw [hget₁] at haL
              cases it₂ with
              | bar _ _ => cases h2l
              | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                cases it₁ with
                | bar _ _ => cases haL
                | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                  cases hsp₂ : a₂.syncPath with
                  | nil => rw [hsp₂] at h2l; cases h2l
                  | cons lp₂' r₂ =>
                    cases r₂ with
                    | nil => rw [hsp₂] at h2l; cases h2l
                    | cons p₂' r₂' =>
                      cases r₂' with
                      | cons _ _ => rw [hsp₂] at h2l; cases h2l
                      | nil =>
                        cases hit₂ : a₂.iters with
                        | nil => rw [hsp₂, hit₂] at h2l; cases h2l
                        | cons ip₂ ir₂ =>
                          rcases ip₂ with ⟨d₂, tr₂'⟩
                          cases d₂ with
                          | succ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                          | zero =>
                            cases ir₂ with
                            | cons _ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                            | nil =>
                              rw [hsp₂, hit₂] at h2l
                              simp only [Bool.and_eq_true, beq_iff_eq] at h2l
                              obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, hbefOk⟩, _⟩, _⟩ := h2l
                              subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                              have hbefE := List.all_eq_true.mp hbefOk _ (List.mem_of_find?_eq_some hf1)
                              cases hb₂ : bBars₂[bIdx]? with
                              | none => rw [hb₂] at hbefE; cases hbefE
                              | some bb₂ =>
                                rcases bb₂ with ⟨bbp₂, bgb₂⟩
                                rw [hb₂] at hbefE
                                simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbefE hlgOk
                                have hblen : bBars₂.length = bBars₁.length := by
                                  simp only [bar0SkelItemSameRounds, barListGuardsEq, Bool.and_eq_true, beq_iff_eq] at hsi; exact hsi.2.1
                                have hb₁lt : bIdx < bBars₁.length := by have := (List.getElem?_eq_some_iff.mp hb₂).1; omega
                                obtain ⟨⟨bbp₁, bgb₁⟩, hb₁⟩ : ∃ bb, bBars₁[bIdx]? = some bb := ⟨bBars₁[bIdx]'hb₁lt, List.getElem?_eq_getElem hb₁lt⟩
                                cases hsp₁ : a₁.syncPath with
                                | nil => rw [hsp₁] at haL; cases haL
                                | cons p₁' r₁ =>
                                  rw [hsp₁] at haL; simp only [decide_eq_true_eq] at haL
                                  exact Or.inl (Or.inr (syncBefore_of_loopToAfter_gen hpart ht₂ ht₁ hfind₂ hfind₁
                                    hsk₂ hsk₁ hget₂ hget₁ hpfx hsi hb₂ hb₁ hocc₂ hocc₁ hsp₂ hit₂ hsp₁ haL
                                    (by simpa [himpLg] using hlgOk) (by simpa using hbefE.1) (Or.inl hbefE.2) hproxy hE hN hG1))
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨hproxy, hsp⟩, haftL⟩, hmatch⟩ := h2
          cases hil : row₁.bl.inLoop? with
          | none => rw [hil] at hmatch; cases hmatch
          | some il₁ =>
            rw [hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨hsEq, himpLg⟩, hm2⟩ := hmatch; subst hsEq
            cases hf1 : il₁.befBars.find? (fun e => e.1 == bIdx && !e.2.1) with
            | none => rw [hf1] at hm2; cases hm2
            | some e1 =>
              rw [hf1] at hm2
              have he1 := List.find?_some hf1
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1
              rcases e1 with ⟨b1, cp1, imp1⟩
              dsimp only at he1 hm2; obtain ⟨hb1, hcp1⟩ := he1; subst b1; subst cp1; subst hm2
              obtain ⟨it₁, it₂, hget₁, hget₂, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₁ hg₂ hsk₁ hsk₂
              have haL := List.all_eq_true.mp hblP₂.1.2 il₁.sIdx (List.contains_iff_mem.mp haftL)
              have h1l := hblP₁.2; rw [hil] at h1l; dsimp only at h1l
              rw [hget₁] at h1l; rw [hget₂] at haL
              cases it₁ with
              | bar _ _ => cases h1l
              | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                cases it₂ with
                | bar _ _ => cases haL
                | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                  cases hsp₁ : a₁.syncPath with
                  | nil => rw [hsp₁] at h1l; cases h1l
                  | cons lp₁' r₁ =>
                    cases r₁ with
                    | nil => rw [hsp₁] at h1l; cases h1l
                    | cons p₁' r₁' =>
                      cases r₁' with
                      | cons _ _ => rw [hsp₁] at h1l; cases h1l
                      | nil =>
                        cases hit₁ : a₁.iters with
                        | nil => rw [hsp₁, hit₁] at h1l; cases h1l
                        | cons ip₁ ir₁ =>
                          rcases ip₁ with ⟨d₁, tr₁'⟩
                          cases d₁ with
                          | succ _ => rw [hsp₁, hit₁] at h1l; cases h1l
                          | zero =>
                            cases ir₁ with
                            | cons _ _ => rw [hsp₁, hit₁] at h1l; cases h1l
                            | nil =>
                              rw [hsp₁, hit₁] at h1l
                              simp only [Bool.and_eq_true, beq_iff_eq] at h1l
                              obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, hbefOk⟩, _⟩, _⟩ := h1l
                              subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                              have hbefE := List.all_eq_true.mp hbefOk _ (List.mem_of_find?_eq_some hf1)
                              cases hb₁ : bBars₁[bIdx]? with
                              | none => rw [hb₁] at hbefE; cases hbefE
                              | some bb₁ =>
                                rcases bb₁ with ⟨bbp₁, bgb₁⟩
                                rw [hb₁] at hbefE
                                simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbefE hlgOk
                                have hblen : bBars₁.length = bBars₂.length := by
                                  simp only [bar0SkelItemSameRounds, barListGuardsEq, Bool.and_eq_true, beq_iff_eq] at hsi; exact hsi.2.1
                                have hb₂lt : bIdx < bBars₂.length := by have := (List.getElem?_eq_some_iff.mp hb₁).1; omega
                                obtain ⟨⟨bbp₂, bgb₂⟩, hb₂⟩ : ∃ bb, bBars₂[bIdx]? = some bb := ⟨bBars₂[bIdx]'hb₂lt, List.getElem?_eq_getElem hb₂lt⟩
                                cases hsp₂ : a₂.syncPath with
                                | nil => rw [hsp₂] at haL; cases haL
                                | cons p₂' r₂ =>
                                  rw [hsp₂] at haL; simp only [decide_eq_true_eq] at haL
                                  exact Or.inl (Or.inl (syncBefore_of_loopToAfter_gen hpart ht₁ ht₂ hfind₁ hfind₂
                                    hsk₁ hsk₂ hget₁ hget₂ hpfx hsi hb₁ hb₂ hocc₁ hocc₂ hsp₁ hit₁ hsp₂ haL
                                    (by simpa [himpLg] using hlgOk) (by simpa using hbefE.1) (Or.inl hbefE.2) hproxy hE hN hG1))
      | cpLoopToAfterBar dir sIdx bIdx =>
        cases dir
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨hproxy, hsp⟩, haftL⟩, hmatch⟩ := h2
          cases hil : row₂.bl.inLoop? with
          | none => rw [hil] at hmatch; cases hmatch
          | some il₂ =>
            rw [hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨hsEq, himpLg⟩, hm2⟩ := hmatch; subst hsEq
            cases hf1 : il₂.befBars.find? (fun e => e.1 == bIdx && e.2.1) with
            | none => rw [hf1] at hm2; cases hm2
            | some e1 =>
              rw [hf1] at hm2
              have he1 := List.find?_some hf1
              simp only [Bool.and_eq_true, beq_iff_eq] at he1
              rcases e1 with ⟨b1, cp1, imp1⟩
              dsimp only at he1 hm2; obtain ⟨hb1, hcp1⟩ := he1; subst b1; subst cp1; subst hm2
              obtain ⟨it₂, it₁, hget₂, hget₁, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₂ hg₁ hsk₂ hsk₁
              have haL := List.all_eq_true.mp hblP₁.1.2 il₂.sIdx (List.contains_iff_mem.mp haftL)
              have h2l := hblP₂.2; rw [hil] at h2l; dsimp only at h2l
              rw [hget₂] at h2l; rw [hget₁] at haL
              cases it₂ with
              | bar _ _ => cases h2l
              | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                cases it₁ with
                | bar _ _ => cases haL
                | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                  cases hsp₂ : a₂.syncPath with
                  | nil => rw [hsp₂] at h2l; cases h2l
                  | cons lp₂' r₂ =>
                    cases r₂ with
                    | nil => rw [hsp₂] at h2l; cases h2l
                    | cons p₂' r₂' =>
                      cases r₂' with
                      | cons _ _ => rw [hsp₂] at h2l; cases h2l
                      | nil =>
                        cases hit₂ : a₂.iters with
                        | nil => rw [hsp₂, hit₂] at h2l; cases h2l
                        | cons ip₂ ir₂ =>
                          rcases ip₂ with ⟨d₂, tr₂'⟩
                          cases d₂ with
                          | succ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                          | zero =>
                            cases ir₂ with
                            | cons _ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                            | nil =>
                              rw [hsp₂, hit₂] at h2l
                              simp only [Bool.and_eq_true, beq_iff_eq] at h2l
                              obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, hbefOk⟩, _⟩, _⟩ := h2l
                              subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                              have hbefE := List.all_eq_true.mp hbefOk _ (List.mem_of_find?_eq_some hf1)
                              cases hb₂ : bBars₂[bIdx]? with
                              | none => rw [hb₂] at hbefE; cases hbefE
                              | some bb₂ =>
                                rcases bb₂ with ⟨bbp₂, bgb₂⟩
                                rw [hb₂] at hbefE
                                simp only [Bool.and_eq_true, ↓reduceIte] at hbefE hlgOk
                                have hblen : bBars₂.length = bBars₁.length := by
                                  simp only [bar0SkelItemSameRounds, barListGuardsEq, Bool.and_eq_true, beq_iff_eq] at hsi; exact hsi.2.1
                                have hb₁lt : bIdx < bBars₁.length := by have := (List.getElem?_eq_some_iff.mp hb₂).1; omega
                                obtain ⟨⟨bbp₁, bgb₁⟩, hb₁⟩ : ∃ bb, bBars₁[bIdx]? = some bb := ⟨bBars₁[bIdx]'hb₁lt, List.getElem?_eq_getElem hb₁lt⟩
                                cases hsp₁ : a₁.syncPath with
                                | nil => rw [hsp₁] at haL; cases haL
                                | cons p₁' r₁ =>
                                  rw [hsp₁] at haL; simp only [decide_eq_true_eq] at haL
                                  exact Or.inl (Or.inr (syncBefore_of_loopToAfter_gen hpart ht₂ ht₁ hfind₂ hfind₁
                                    hsk₂ hsk₁ hget₂ hget₁ hpfx hsi hb₂ hb₁ hocc₂ hocc₁ hsp₂ hit₂ hsp₁ haL
                                    (by simpa [himpLg] using hlgOk) (by simpa using hbefE.1) (Or.inr hbefE.2) hproxy hE hN hG1))
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨hproxy, hsp⟩, haftL⟩, hmatch⟩ := h2
          cases hil : row₁.bl.inLoop? with
          | none => rw [hil] at hmatch; cases hmatch
          | some il₁ =>
            rw [hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨hsEq, himpLg⟩, hm2⟩ := hmatch; subst hsEq
            cases hf1 : il₁.befBars.find? (fun e => e.1 == bIdx && e.2.1) with
            | none => rw [hf1] at hm2; cases hm2
            | some e1 =>
              rw [hf1] at hm2
              have he1 := List.find?_some hf1
              simp only [Bool.and_eq_true, beq_iff_eq] at he1
              rcases e1 with ⟨b1, cp1, imp1⟩
              dsimp only at he1 hm2; obtain ⟨hb1, hcp1⟩ := he1; subst b1; subst cp1; subst hm2
              obtain ⟨it₁, it₂, hget₁, hget₂, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₁ hg₂ hsk₁ hsk₂
              have haL := List.all_eq_true.mp hblP₂.1.2 il₁.sIdx (List.contains_iff_mem.mp haftL)
              have h1l := hblP₁.2; rw [hil] at h1l; dsimp only at h1l
              rw [hget₁] at h1l; rw [hget₂] at haL
              cases it₁ with
              | bar _ _ => cases h1l
              | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                cases it₂ with
                | bar _ _ => cases haL
                | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                  cases hsp₁ : a₁.syncPath with
                  | nil => rw [hsp₁] at h1l; cases h1l
                  | cons lp₁' r₁ =>
                    cases r₁ with
                    | nil => rw [hsp₁] at h1l; cases h1l
                    | cons p₁' r₁' =>
                      cases r₁' with
                      | cons _ _ => rw [hsp₁] at h1l; cases h1l
                      | nil =>
                        cases hit₁ : a₁.iters with
                        | nil => rw [hsp₁, hit₁] at h1l; cases h1l
                        | cons ip₁ ir₁ =>
                          rcases ip₁ with ⟨d₁, tr₁'⟩
                          cases d₁ with
                          | succ _ => rw [hsp₁, hit₁] at h1l; cases h1l
                          | zero =>
                            cases ir₁ with
                            | cons _ _ => rw [hsp₁, hit₁] at h1l; cases h1l
                            | nil =>
                              rw [hsp₁, hit₁] at h1l
                              simp only [Bool.and_eq_true, beq_iff_eq] at h1l
                              obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, hbefOk⟩, _⟩, _⟩ := h1l
                              subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                              have hbefE := List.all_eq_true.mp hbefOk _ (List.mem_of_find?_eq_some hf1)
                              cases hb₁ : bBars₁[bIdx]? with
                              | none => rw [hb₁] at hbefE; cases hbefE
                              | some bb₁ =>
                                rcases bb₁ with ⟨bbp₁, bgb₁⟩
                                rw [hb₁] at hbefE
                                simp only [Bool.and_eq_true, ↓reduceIte] at hbefE hlgOk
                                have hblen : bBars₁.length = bBars₂.length := by
                                  simp only [bar0SkelItemSameRounds, barListGuardsEq, Bool.and_eq_true, beq_iff_eq] at hsi; exact hsi.2.1
                                have hb₂lt : bIdx < bBars₂.length := by have := (List.getElem?_eq_some_iff.mp hb₁).1; omega
                                obtain ⟨⟨bbp₂, bgb₂⟩, hb₂⟩ : ∃ bb, bBars₂[bIdx]? = some bb := ⟨bBars₂[bIdx]'hb₂lt, List.getElem?_eq_getElem hb₂lt⟩
                                cases hsp₂ : a₂.syncPath with
                                | nil => rw [hsp₂] at haL; cases haL
                                | cons p₂' r₂ =>
                                  rw [hsp₂] at haL; simp only [decide_eq_true_eq] at haL
                                  exact Or.inl (Or.inl (syncBefore_of_loopToAfter_gen hpart ht₁ ht₂ hfind₁ hfind₂
                                    hsk₁ hsk₂ hget₁ hget₂ hpfx hsi hb₁ hb₂ hocc₁ hocc₂ hsp₁ hit₁ hsp₂ haL
                                    (by simpa [himpLg] using hlgOk) (by simpa using hbefE.1) (Or.inr hbefE.2) hproxy hE hN hG1))
      | cpLoopCross1ToAfterBar dir sIdx bIdx =>
        cases dir
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨hproxy, hsp⟩, haftL⟩, hmatch⟩ := h2
          cases hil : row₂.bl.inLoop? with
          | none => rw [hil] at hmatch; cases hmatch
          | some il₂ =>
            rw [hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨⟨hsEq, himpLg⟩, hnl⟩, hm2⟩ := hmatch; subst hsEq
            cases hf1 : il₂.cross1Bars.find? (fun e => e.1 == bIdx && e.2.1) with
            | none => rw [hf1] at hm2; cases hm2
            | some e1 =>
              rw [hf1] at hm2
              have he1 := List.find?_some hf1; simp only [Bool.and_eq_true, beq_iff_eq] at he1
              rcases e1 with ⟨b1, cp1, imp1⟩
              dsimp only at he1 hm2; obtain ⟨hb1, hcp1⟩ := he1; subst b1; subst cp1; subst hm2
              obtain ⟨it₂, it₁, hget₂, hget₁, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₂ hg₁ hsk₂ hsk₁
              have haL := List.all_eq_true.mp hblP₁.1.2 il₂.sIdx (List.contains_iff_mem.mp haftL)
              have h2l := hblP₂.2; rw [hil] at h2l; dsimp only at h2l
              rw [hget₂] at h2l; rw [hget₁] at haL
              cases it₂ with
              | bar _ _ => cases h2l
              | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                cases it₁ with
                | bar _ _ => cases haL
                | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                  cases hsp₂ : a₂.syncPath with
                  | nil => rw [hsp₂] at h2l; cases h2l
                  | cons lp₂' r₂ =>
                    cases r₂ with
                    | nil => rw [hsp₂] at h2l; cases h2l
                    | cons p₂' r₂' =>
                      cases r₂' with
                      | cons _ _ => rw [hsp₂] at h2l; cases h2l
                      | nil =>
                        cases hit₂ : a₂.iters with
                        | nil => rw [hsp₂, hit₂] at h2l; cases h2l
                        | cons ip₂ ir₂ =>
                          rcases ip₂ with ⟨d₂, tr₂'⟩
                          cases d₂ with
                          | succ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                          | zero =>
                            cases ir₂ with
                            | cons _ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                            | nil =>
                              rw [hsp₂, hit₂] at h2l
                              simp only [Bool.and_eq_true, beq_iff_eq] at h2l
                              obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, _⟩, ⟨hnlOk, hcr1Ok⟩⟩, _⟩ := h2l
                              subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                              have hcrE := List.all_eq_true.mp hcr1Ok _ (List.mem_of_find?_eq_some hf1)
                              cases hb₂ : bBars₂[bIdx]? with
                              | none => rw [hb₂] at hcrE; cases hcrE
                              | some bb₂ =>
                                rcases bb₂ with ⟨bbp₂, bgb₂⟩
                                rw [hb₂] at hcrE
                                simp only [Bool.and_eq_true, ↓reduceIte] at hcrE hlgOk hnlOk
                                have hblen : bBars₂.length = bBars₁.length := by
                                  simp only [bar0SkelItemSameRounds, barListGuardsEq, Bool.and_eq_true, beq_iff_eq] at hsi; exact hsi.2.1
                                have hb₁lt : bIdx < bBars₁.length := by have := (List.getElem?_eq_some_iff.mp hb₂).1; omega
                                obtain ⟨⟨bbp₁, bgb₁⟩, hb₁⟩ : ∃ bb, bBars₁[bIdx]? = some bb := ⟨bBars₁[bIdx]'hb₁lt, List.getElem?_eq_getElem hb₁lt⟩
                                cases hsp₁ : a₁.syncPath with
                                | nil => rw [hsp₁] at haL; cases haL
                                | cons p₁' r₁ =>
                                  rw [hsp₁] at haL; simp only [decide_eq_true_eq] at haL
                                  exact Or.inl (Or.inr (syncBefore_of_cpLoopCross1ToAfter_gen hpart ht₂ ht₁ hfind₂ hfind₁
                                    hsk₂ hsk₁ hget₂ hget₁ hpfx hsi hb₂ hb₁ hocc₂ hocc₁ hsp₂ hit₂ hsp₁ haL
                                    (by simpa [himpLg] using hlgOk) (by simpa using hcrE.1) (by simpa [hnl] using hnlOk) hcrE.2 hproxy hE hN hG1))
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨hproxy, hsp⟩, haftL⟩, hmatch⟩ := h2
          cases hil : row₁.bl.inLoop? with
          | none => rw [hil] at hmatch; cases hmatch
          | some il₁ =>
            rw [hil] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨⟨hsEq, himpLg⟩, hnl⟩, hm2⟩ := hmatch; subst hsEq
            cases hf1 : il₁.cross1Bars.find? (fun e => e.1 == bIdx && e.2.1) with
            | none => rw [hf1] at hm2; cases hm2
            | some e1 =>
              rw [hf1] at hm2
              have he1 := List.find?_some hf1; simp only [Bool.and_eq_true, beq_iff_eq] at he1
              rcases e1 with ⟨b1, cp1, imp1⟩
              dsimp only at he1 hm2; obtain ⟨hb1, hcp1⟩ := he1; subst b1; subst cp1; subst hm2
              obtain ⟨it₁, it₂, hget₁, hget₂, hpfx, hsi⟩ :=
                skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₁ hg₂ hsk₁ hsk₂
              have haL := List.all_eq_true.mp hblP₂.1.2 il₁.sIdx (List.contains_iff_mem.mp haftL)
              have h1l := hblP₁.2; rw [hil] at h1l; dsimp only at h1l
              rw [hget₁] at h1l; rw [hget₂] at haL
              cases it₁ with
              | bar _ _ => cases h1l
              | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                cases it₂ with
                | bar _ _ => cases haL
                | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                  cases hsp₁ : a₁.syncPath with
                  | nil => rw [hsp₁] at h1l; cases h1l
                  | cons lp₁' r₁ =>
                    cases r₁ with
                    | nil => rw [hsp₁] at h1l; cases h1l
                    | cons p₁' r₁' =>
                      cases r₁' with
                      | cons _ _ => rw [hsp₁] at h1l; cases h1l
                      | nil =>
                        cases hit₁ : a₁.iters with
                        | nil => rw [hsp₁, hit₁] at h1l; cases h1l
                        | cons ip₁ ir₁ =>
                          rcases ip₁ with ⟨d₁, tr₁'⟩
                          cases d₁ with
                          | succ _ => rw [hsp₁, hit₁] at h1l; cases h1l
                          | zero =>
                            cases ir₁ with
                            | cons _ _ => rw [hsp₁, hit₁] at h1l; cases h1l
                            | nil =>
                              rw [hsp₁, hit₁] at h1l
                              simp only [Bool.and_eq_true, beq_iff_eq] at h1l
                              obtain ⟨⟨⟨⟨⟨hlpEq, htrEq⟩, hlgOk⟩, _⟩, ⟨hnlOk, hcr1Ok⟩⟩, _⟩ := h1l
                              subst hlpEq; have htrE := (symTermEq_iff _ _).mp htrEq; subst htrE
                              have hcrE := List.all_eq_true.mp hcr1Ok _ (List.mem_of_find?_eq_some hf1)
                              cases hb₁ : bBars₁[bIdx]? with
                              | none => rw [hb₁] at hcrE; cases hcrE
                              | some bb₁ =>
                                rcases bb₁ with ⟨bbp₁, bgb₁⟩
                                rw [hb₁] at hcrE
                                simp only [Bool.and_eq_true, ↓reduceIte] at hcrE hlgOk hnlOk
                                have hblen : bBars₁.length = bBars₂.length := by
                                  simp only [bar0SkelItemSameRounds, barListGuardsEq, Bool.and_eq_true, beq_iff_eq] at hsi; exact hsi.2.1
                                have hb₂lt : bIdx < bBars₂.length := by have := (List.getElem?_eq_some_iff.mp hb₁).1; omega
                                obtain ⟨⟨bbp₂, bgb₂⟩, hb₂⟩ : ∃ bb, bBars₂[bIdx]? = some bb := ⟨bBars₂[bIdx]'hb₂lt, List.getElem?_eq_getElem hb₂lt⟩
                                cases hsp₂ : a₂.syncPath with
                                | nil => rw [hsp₂] at haL; cases haL
                                | cons p₂' r₂ =>
                                  rw [hsp₂] at haL; simp only [decide_eq_true_eq] at haL
                                  exact Or.inl (Or.inl (syncBefore_of_cpLoopCross1ToAfter_gen hpart ht₁ ht₂ hfind₁ hfind₂
                                    hsk₁ hsk₂ hget₁ hget₂ hpfx hsi hb₁ hb₂ hocc₁ hocc₂ hsp₁ hit₁ hsp₂ haL
                                    (by simpa [himpLg] using hlgOk) (by simpa using hcrE.1) (by simpa [hnl] using hnlOk) hcrE.2 hproxy hE hN hG1))
      | cpTopViaLoopToAfterBar dir sIdx bIdx =>
        cases dir
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨hproxy, hsp⟩, haftL⟩, hmatch⟩ := h2
          cases hf1 : row₂.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && e.2.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            rw [hf1] at hmatch; simp only [Bool.and_eq_true] at hmatch
            have he1 := List.find?_some hf1; simp only [Bool.and_eq_true, beq_iff_eq] at he1
            rcases e1 with ⟨s1, b1, cp1, imp1, via1⟩
            dsimp only at he1 hmatch
            obtain ⟨⟨hs1, hb1⟩, hcp1⟩ := he1; subst s1; subst b1; subst cp1
            obtain ⟨rfl, rfl⟩ := hmatch
            obtain ⟨it₂, it₁, hget₂, hget₁, hpfx, hsi⟩ :=
              skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₂ hg₁ hsk₂ hsk₁
            have haL := List.all_eq_true.mp hblP₁.1.2 sIdx (List.contains_iff_mem.mp haftL)
            have h1 := List.all_eq_true.mp hblP₂.1.1.2 _ (List.mem_of_find?_eq_some hf1)
            dsimp only at h1 haL; rw [hget₂] at h1; rw [hget₁] at haL
            cases it₂ with
            | bar _ _ => cases h1
            | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
              cases it₁ with
              | bar _ _ => cases haL
              | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
                dsimp only at h1 haL
                cases hb₂ : bBars₂[bIdx]? with
                | none => rw [hb₂] at h1; cases h1
                | some bb₂ =>
                  rcases bb₂ with ⟨bbp₂, bgb₂⟩
                  rw [hb₂] at h1
                  simp only [Bool.and_eq_true, ↓reduceIte] at h1
                  have hblen : bBars₂.length = bBars₁.length := by
                    simp only [bar0SkelItemSameRounds, barListGuardsEq, Bool.and_eq_true, beq_iff_eq] at hsi; exact hsi.2.1
                  have hb₁lt : bIdx < bBars₁.length := by have := (List.getElem?_eq_some_iff.mp hb₂).1; omega
                  obtain ⟨⟨bbp₁, bgb₁⟩, hb₁⟩ : ∃ bb, bBars₁[bIdx]? = some bb := ⟨bBars₁[bIdx]'hb₁lt, List.getElem?_eq_getElem hb₁lt⟩
                  cases hsp₁ : a₁.syncPath with
                  | nil => rw [hsp₁] at haL; cases haL
                  | cons p₁' r₁ =>
                    rw [hsp₁] at haL; simp only [decide_eq_true_eq] at haL
                    have hvia : guardImpliesLoop a₂.guard lg₂ = true ∧ checkLoopTripsPos a₂.guard tr₂ = true := by
                      simpa using h1.1.2
                    exact Or.inl (Or.inr (syncBefore_of_cpTopViaLoopToAfter_gen hpart ht₂ ht₁ hfind₂ hfind₁
                      hsk₂ hsk₁ hget₂ hget₁ hpfx hsi hb₂ hb₁ hocc₂ hocc₁ hsp₁ haL
                      hvia.1 (by simpa using h1.1.1) hvia.2 h1.2 hproxy hE hN hG1))
        · simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨hproxy, hsp⟩, haftL⟩, hmatch⟩ := h2
          cases hf1 : row₁.bl.topToLoop.find? (fun e => e.1 == sIdx && e.2.1 == bIdx && e.2.2.1) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some e1 =>
            rw [hf1] at hmatch; simp only [Bool.and_eq_true] at hmatch
            have he1 := List.find?_some hf1; simp only [Bool.and_eq_true, beq_iff_eq] at he1
            rcases e1 with ⟨s1, b1, cp1, imp1, via1⟩
            dsimp only at he1 hmatch
            obtain ⟨⟨hs1, hb1⟩, hcp1⟩ := he1; subst s1; subst b1; subst cp1
            obtain ⟨rfl, rfl⟩ := hmatch
            obtain ⟨it₁, it₂, hget₁, hget₂, hpfx, hsi⟩ :=
              skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp) hg₁ hg₂ hsk₁ hsk₂
            have haL := List.all_eq_true.mp hblP₂.1.2 sIdx (List.contains_iff_mem.mp haftL)
            have h1 := List.all_eq_true.mp hblP₁.1.1.2 _ (List.mem_of_find?_eq_some hf1)
            dsimp only at h1 haL; rw [hget₁] at h1; rw [hget₂] at haL
            cases it₁ with
            | bar _ _ => cases h1
            | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
              cases it₂ with
              | bar _ _ => cases haL
              | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                dsimp only at h1 haL
                cases hb₁ : bBars₁[bIdx]? with
                | none => rw [hb₁] at h1; cases h1
                | some bb₁ =>
                  rcases bb₁ with ⟨bbp₁, bgb₁⟩
                  rw [hb₁] at h1
                  simp only [Bool.and_eq_true, ↓reduceIte] at h1
                  have hblen : bBars₁.length = bBars₂.length := by
                    simp only [bar0SkelItemSameRounds, barListGuardsEq, Bool.and_eq_true, beq_iff_eq] at hsi; exact hsi.2.1
                  have hb₂lt : bIdx < bBars₂.length := by have := (List.getElem?_eq_some_iff.mp hb₁).1; omega
                  obtain ⟨⟨bbp₂, bgb₂⟩, hb₂⟩ : ∃ bb, bBars₂[bIdx]? = some bb := ⟨bBars₂[bIdx]'hb₂lt, List.getElem?_eq_getElem hb₂lt⟩
                  cases hsp₂ : a₂.syncPath with
                  | nil => rw [hsp₂] at haL; cases haL
                  | cons p₂' r₂ =>
                    rw [hsp₂] at haL; simp only [decide_eq_true_eq] at haL
                    have hvia : guardImpliesLoop a₁.guard lg₁ = true ∧ checkLoopTripsPos a₁.guard tr₁ = true := by
                      simpa using h1.1.2
                    exact Or.inl (Or.inl (syncBefore_of_cpTopViaLoopToAfter_gen hpart ht₁ ht₂ hfind₁ hfind₂
                      hsk₁ hsk₂ hget₁ hget₂ hpfx hsi hb₁ hb₂ hocc₁ hocc₂ hsp₂ haL
                      hvia.1 (by simpa using h1.1.1) hvia.2 h1.2 hproxy hE hN hG1))
      | sameLoop sIdx fwd bwd same =>
        simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨⟨⟨hproxyEq, hsp12⟩, hsp21⟩, hmatch⟩ := h2
        have hproxy12 : (a₁.async || !a₂.async) = true := by cases h : a₁.async <;> simp [← hproxyEq, h]
        have hproxy21 : (a₂.async || !a₁.async) = true := by cases h : a₁.async <;> simp [← hproxyEq, h]
        cases hil₁ : row₁.bl.inLoop? with
        | none => rw [hil₁] at hmatch; cases hmatch
        | some il₁ =>
          cases hil₂ : row₂.bl.inLoop? with
          | none => rw [hil₁, hil₂] at hmatch; cases hmatch
          | some il₂ =>
            rw [hil₁, hil₂] at hmatch
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨⟨⟨⟨hs1Eq, hs2Eq⟩, hlgOr⟩, hfwd⟩, hbwd⟩, hsameR⟩ := hmatch
            subst hs1Eq
            obtain ⟨it₁s, it₂s, hget₁, hget₂, hpfx12, hsi12⟩ :=
              skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp12) hg₁ hg₂ hsk₁ hsk₂
            obtain ⟨_, _, hget₂', hget₁', hpfx21, hsi21⟩ :=
              skelPair_of_precomp hbl (List.contains_iff_mem.mp hsp21) hg₂ hg₁ hsk₂ hsk₁
            rw [hget₁] at hget₁'; rw [hget₂] at hget₂'
            injection hget₁' with heq1'; subst heq1'
            injection hget₂' with heq2'; subst heq2'
            have h1l := hblP₁.2; rw [hil₁] at h1l; dsimp only at h1l; rw [hget₁] at h1l
            have h2l := hblP₂.2; rw [hil₂] at h2l; dsimp only at h2l; rw [hs2Eq, hget₂] at h2l
            cases it₁s with
            | bar _ _ => cases h1l
            | loop lp₁ lg₁ tr₁ bBars₁ body₁ =>
              cases it₂s with
              | bar _ _ => cases h2l
              | loop lp₂ lg₂ tr₂ bBars₂ body₂ =>
                cases hsp₁ : a₁.syncPath with
                | nil => rw [hsp₁] at h1l; cases h1l
                | cons lp₁' r₁ =>
                  cases r₁ with
                  | nil => rw [hsp₁] at h1l; cases h1l
                  | cons p₁' r₁' =>
                    cases r₁' with
                    | cons _ _ => rw [hsp₁] at h1l; cases h1l
                    | nil =>
                      cases hit₁ : a₁.iters with
                      | nil => rw [hsp₁, hit₁] at h1l; cases h1l
                      | cons ip₁ ir₁ =>
                        rcases ip₁ with ⟨d₁, tr₁'⟩
                        cases d₁ with
                        | succ _ => rw [hsp₁, hit₁] at h1l; cases h1l
                        | zero =>
                          cases ir₁ with
                          | cons _ _ => rw [hsp₁, hit₁] at h1l; cases h1l
                          | nil =>
                            cases hsp₂ : a₂.syncPath with
                            | nil => rw [hsp₂] at h2l; cases h2l
                            | cons lp₂' r₂ =>
                              cases r₂ with
                              | nil => rw [hsp₂] at h2l; cases h2l
                              | cons p₂' r₂' =>
                                cases r₂' with
                                | cons _ _ => rw [hsp₂] at h2l; cases h2l
                                | nil =>
                                  cases hit₂ : a₂.iters with
                                  | nil => rw [hsp₂, hit₂] at h2l; cases h2l
                                  | cons ip₂ ir₂ =>
                                    rcases ip₂ with ⟨d₂, tr₂'⟩
                                    cases d₂ with
                                    | succ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                                    | zero =>
                                      cases ir₂ with
                                      | cons _ _ => rw [hsp₂, hit₂] at h2l; cases h2l
                                      | nil =>
                                        rw [hsp₁, hit₁] at h1l; rw [hsp₂, hit₂] at h2l
                                        simp only [Bool.and_eq_true, beq_iff_eq] at h1l h2l
                                        obtain ⟨⟨⟨⟨⟨hlp1E, htr1E⟩, hlg1Ok⟩, hbef1Ok⟩, ⟨_, hcr1Ok⟩⟩, haft1Ok⟩ := h1l
                                        obtain ⟨⟨⟨⟨⟨hlp2E, htr2E⟩, hlg2Ok⟩, hbef2Ok⟩, ⟨_, hcr2Ok⟩⟩, haft2Ok⟩ := h2l
                                        subst hlp1E; subst hlp2E
                                        have htr1 := (symTermEq_iff _ _).mp htr1E; subst htr1
                                        have htr2 := (symTermEq_iff _ _).mp htr2E; subst htr2
                                        have hv₁ := hocc₁.2.2.1; rw [hit₁] at hv₁
                                        have hv₂ := hocc₂.2.2.1; rw [hit₂] at hv₂
                                        obtain ⟨k₁, rfl, _⟩ := validIters_single_eq hv₁
                                        obtain ⟨k₂, rfl, _⟩ := validIters_single_eq hv₂
                                        have hlgImp12 : guardImplies a₁.guard lg₁ = true ∨ guardImplies a₂.guard lg₂ = true := by
                                          rcases hlgOr with h1 | h2
                                          · left; simpa [h1] using hlg1Ok
                                          · right; simpa [h2] using hlg2Ok
                                        have hlgImp21 : guardImplies a₂.guard lg₂ = true ∨ guardImplies a₁.guard lg₁ = true := hlgImp12.symm
                                        -- Helper to discharge `k₁ < k₂` from `checkLoopCrossOne`
                                        have dischargeCross : ∀ {xa xb : SharedAccessSummary} {ta pa tb pb ka kb : Nat}
                                            {grpa grpb : SyncGroupSummary} {ska skb : List Bar0SkelItemP}
                                            {lpa lpb pa' pb' : Nat} {lga lgb tra trb : SymTerm}
                                            {bBarsa bBarsb : List (Nat × SymTerm)} {bodya bodyb : List SyncItemSummary}
                                            {ila ilb : InLoopAccData} {cr : LoopCrossRule},
                                            ta < S.sync.ntid → tb < S.sync.ntid →
                                            S.sync.groups.find? (fun g => g.threads.contains ta) = some grpa →
                                            S.sync.groups.find? (fun g => g.threads.contains tb) = some grpb →
                                            extractBar0SkelPlaced S.sync.ntid grpa.items = some ska →
                                            extractBar0SkelPlaced S.sync.ntid grpb.items = some skb →
                                            ska[il₁.sIdx]? = some (.loop lpa lga tra bBarsa bodya) →
                                            skb[il₁.sIdx]? = some (.loop lpb lgb trb bBarsb bodyb) →
                                            bar0SkelPrefixSameRounds il₁.sIdx ska skb = true →
                                            bar0SkelItemSameRounds (.loop lpa lga tra bBarsa bodya) (.loop lpb lgb trb bBarsb bodyb) = true →
                                            S.ActiveSharedOcc L cid M₀ cuts xa ta pa [(0, ka)] →
                                            S.ActiveSharedOcc L cid M₀ cuts xb tb pb [(0, kb)] →
                                            xa.syncPath = [lpa, pa'] → xa.iters = [(0, tra)] →
                                            xb.syncPath = [lpb, pb'] → xb.iters = [(0, trb)] →
                                            (guardImplies xa.guard lga = true ∨ guardImplies xb.guard lgb = true) →
                                            ila.befBars.all (fun (bIdx, isCp, impBgb) =>
                                              match bBarsa[bIdx]? with
                                              | some (bbp, bgb) => (!impBgb || guardImplies xa.guard bgb) &&
                                                if isCp then checkAccCpLoopD0BeforeBar bodya xa pa' bIdx else !xa.engine && pa' ≤ bbp
                                              | none => false) = true →
                                            ila.cross1Bars.all (fun (bIdx, isCp, impBgb) =>
                                              match bBarsa[bIdx]? with
                                              | some (_, bgb) => (!impBgb || guardImplies xa.guard bgb) &&
                                                if isCp then checkAccCpLoopD1BeforeBar bodya xa pa' bIdx else !xa.engine
                                              | none => false) = true →
                                            ilb.aftBars.all (fun (bIdx, impBgb) =>
                                              match bBarsb[bIdx]? with
                                              | some (bbp, bgb) => (!impBgb || guardImplies xb.guard bgb) && bbp < pb'
                                              | none => false) = true →
                                            ka < kb →
                                            (xa.async || !xb.async) = true →
                                            checkLoopCrossOne ila ilb cr = true →
                                            S.SyncBefore L cid M₀ cuts xa ta [(0, ka)] xb tb [(0, kb)] := by
                                          intro xa xb ta pb tb pbb ka kb grpa grpb ska skb lpa lpb pa' pb' lga lgb tra trb
                                            bBarsa bBarsb bodya bodyb ila ilb cr hta htb hfa hfb hska hskb hga hgb hpfxab hsiab
                                            hocca hoccb hspa hita hspb hitb hlgab hbefa hcr1a haftb hltab hproxyab hcr
                                          cases cr with
                                          | bar delta b1 b2 =>
                                            unfold checkLoopCrossOne at hcr
                                            by_cases hd0 : delta = 0
                                            · subst hd0; simp only [beq_self_eq_true, ↓reduceIte] at hcr
                                              cases hf1 : ila.befBars.find? (fun e => e.1 == b1 && !e.2.1) with
                                              | none => rw [hf1] at hcr; cases hcr
                                              | some e1 =>
                                                cases hf2 : ilb.aftBars.find? (fun e => e.1 == b2) with
                                                | none => rw [hf1, hf2] at hcr; cases hcr
                                                | some e2 =>
                                                  rw [hf1, hf2] at hcr; simp only [Bool.and_eq_true] at hcr
                                                  have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                                                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1 he2
                                                  rcases e1 with ⟨b1', cp1', imp1'⟩; rcases e2 with ⟨b2', imp2'⟩
                                                  dsimp only at he1 he2 hcr; obtain ⟨hb1', hcp1'⟩ := he1; subst b1'; subst cp1'; subst b2'
                                                  obtain ⟨rfl, rfl⟩ := hcr
                                                  have h1 := List.all_eq_true.mp hbefa _ (List.mem_of_find?_eq_some hf1)
                                                  have h2b := List.all_eq_true.mp haftb _ (List.mem_of_find?_eq_some hf2)
                                                  dsimp only at h1 h2b
                                                  cases hbb1 : bBarsa[b1]? with
                                                  | none => rw [hbb1] at h1; cases h1
                                                  | some bb1 =>
                                                    cases hbb2 : bBarsb[b2]? with
                                                    | none => rw [hbb2] at h2b; cases h2b
                                                    | some bb2 =>
                                                      rcases bb1 with ⟨bbp1, bgb1⟩; rcases bb2 with ⟨bbp2, bgb2⟩
                                                      rw [hbb1] at h1; rw [hbb2] at h2b
                                                      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2b
                                                      exact syncBefore_of_sameLoop_bar_gen hpart hno hta htb hfa hfb hska hskb hga hgb hpfxab hsiab
                                                        hbb1 hbb2 hocca hoccb hspa hita hspb hitb hlgab (Or.inl (by simpa using h1.1))
                                                        (Or.inr (by simpa using h2b.1)) h2b.2 (Or.inl ⟨rfl, Or.inl hltab⟩)
                                                        (Or.inl ⟨rfl, Or.inl h1.2⟩) hproxyab hE hN hG1
                                            · have hd0f : (delta == 0) = false := beq_false_of_ne hd0
                                              simp only [hd0f, Bool.false_eq_true, ↓reduceIte] at hcr
                                              by_cases hd1 : delta = 1
                                              · subst hd1; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcr
                                                obtain ⟨hble, hcr⟩ := hcr
                                                cases hf1 : ila.cross1Bars.find? (fun e => e.1 == b1 && !e.2.1) with
                                                | none => rw [hf1] at hcr; cases hcr
                                                | some e1 =>
                                                  cases hf2 : ilb.aftBars.find? (fun e => e.1 == b2) with
                                                  | none => rw [hf1, hf2] at hcr; cases hcr
                                                  | some e2 =>
                                                    rw [hf1, hf2] at hcr; simp only [Bool.and_eq_true] at hcr
                                                    have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                                                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1 he2
                                                    rcases e1 with ⟨b1', cp1', imp1'⟩; rcases e2 with ⟨b2', imp2'⟩
                                                    dsimp only at he1 he2 hcr; obtain ⟨hb1', hcp1'⟩ := he1; subst b1'; subst cp1'; subst b2'
                                                    obtain ⟨rfl, rfl⟩ := hcr
                                                    have h1 := List.all_eq_true.mp hcr1a _ (List.mem_of_find?_eq_some hf1)
                                                    have h2b := List.all_eq_true.mp haftb _ (List.mem_of_find?_eq_some hf2)
                                                    dsimp only at h1 h2b
                                                    cases hbb1 : bBarsa[b1]? with
                                                    | none => rw [hbb1] at h1; cases h1
                                                    | some bb1 =>
                                                      cases hbb2 : bBarsb[b2]? with
                                                      | none => rw [hbb2] at h2b; cases h2b
                                                      | some bb2 =>
                                                        rcases bb1 with ⟨bbp1, bgb1⟩; rcases bb2 with ⟨bbp2, bgb2⟩
                                                        rw [hbb1] at h1; rw [hbb2] at h2b
                                                        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2b
                                                        exact syncBefore_of_sameLoop_bar_gen hpart hno hta htb hfa hfb hska hskb hga hgb hpfxab hsiab
                                                          hbb1 hbb2 hocca hoccb hspa hita hspb hitb hlgab (Or.inl (by simpa using h1.1))
                                                          (Or.inr (by simpa using h2b.1)) h2b.2 (Or.inr ⟨rfl, hltab, hble⟩)
                                                          (Or.inr ⟨rfl, Or.inl h1.2⟩) hproxyab hE hN hG1
                                              · have hd1f : (delta == 1) = false := beq_false_of_ne hd1
                                                simp [hd1f] at hcr
                                          | cpBar delta b1 b2 =>
                                            unfold checkLoopCrossOne at hcr
                                            by_cases hd0 : delta = 0
                                            · subst hd0; simp only [beq_self_eq_true, ↓reduceIte] at hcr
                                              cases hf1 : ila.befBars.find? (fun e => e.1 == b1 && e.2.1) with
                                              | none => rw [hf1] at hcr; cases hcr
                                              | some e1 =>
                                                cases hf2 : ilb.aftBars.find? (fun e => e.1 == b2) with
                                                | none => rw [hf1, hf2] at hcr; cases hcr
                                                | some e2 =>
                                                  rw [hf1, hf2] at hcr; simp only [Bool.and_eq_true] at hcr
                                                  have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                                                  simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
                                                  rcases e1 with ⟨b1', cp1', imp1'⟩; rcases e2 with ⟨b2', imp2'⟩
                                                  dsimp only at he1 he2 hcr; obtain ⟨hb1', hcp1'⟩ := he1; subst b1'; subst cp1'; subst b2'
                                                  obtain ⟨rfl, rfl⟩ := hcr
                                                  have h1 := List.all_eq_true.mp hbefa _ (List.mem_of_find?_eq_some hf1)
                                                  have h2b := List.all_eq_true.mp haftb _ (List.mem_of_find?_eq_some hf2)
                                                  dsimp only at h1 h2b
                                                  cases hbb1 : bBarsa[b1]? with
                                                  | none => rw [hbb1] at h1; cases h1
                                                  | some bb1 =>
                                                    cases hbb2 : bBarsb[b2]? with
                                                    | none => rw [hbb2] at h2b; cases h2b
                                                    | some bb2 =>
                                                      rcases bb1 with ⟨bbp1, bgb1⟩; rcases bb2 with ⟨bbp2, bgb2⟩
                                                      rw [hbb1] at h1; rw [hbb2] at h2b
                                                      simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2b
                                                      exact syncBefore_of_sameLoop_bar_gen hpart hno hta htb hfa hfb hska hskb hga hgb hpfxab hsiab
                                                        hbb1 hbb2 hocca hoccb hspa hita hspb hitb hlgab (Or.inl (by simpa using h1.1))
                                                        (Or.inr (by simpa using h2b.1)) h2b.2 (Or.inl ⟨rfl, Or.inl hltab⟩)
                                                        (Or.inl ⟨rfl, Or.inr h1.2⟩) hproxyab hE hN hG1
                                            · have hd0f : (delta == 0) = false := beq_false_of_ne hd0
                                              simp only [hd0f, Bool.false_eq_true, ↓reduceIte] at hcr
                                              by_cases hd1 : delta = 1
                                              · subst hd1; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcr
                                                obtain ⟨hble, hcr⟩ := hcr
                                                cases hf1 : ila.cross1Bars.find? (fun e => e.1 == b1 && e.2.1) with
                                                | none => rw [hf1] at hcr; cases hcr
                                                | some e1 =>
                                                  cases hf2 : ilb.aftBars.find? (fun e => e.1 == b2) with
                                                  | none => rw [hf1, hf2] at hcr; cases hcr
                                                  | some e2 =>
                                                    rw [hf1, hf2] at hcr; simp only [Bool.and_eq_true] at hcr
                                                    have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                                                    simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
                                                    rcases e1 with ⟨b1', cp1', imp1'⟩; rcases e2 with ⟨b2', imp2'⟩
                                                    dsimp only at he1 he2 hcr; obtain ⟨hb1', hcp1'⟩ := he1; subst b1'; subst cp1'; subst b2'
                                                    obtain ⟨rfl, rfl⟩ := hcr
                                                    have h1 := List.all_eq_true.mp hcr1a _ (List.mem_of_find?_eq_some hf1)
                                                    have h2b := List.all_eq_true.mp haftb _ (List.mem_of_find?_eq_some hf2)
                                                    dsimp only at h1 h2b
                                                    cases hbb1 : bBarsa[b1]? with
                                                    | none => rw [hbb1] at h1; cases h1
                                                    | some bb1 =>
                                                      cases hbb2 : bBarsb[b2]? with
                                                      | none => rw [hbb2] at h2b; cases h2b
                                                      | some bb2 =>
                                                        rcases bb1 with ⟨bbp1, bgb1⟩; rcases bb2 with ⟨bbp2, bgb2⟩
                                                        rw [hbb1] at h1; rw [hbb2] at h2b
                                                        simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2b
                                                        exact syncBefore_of_sameLoop_bar_gen hpart hno hta htb hfa hfb hska hskb hga hgb hpfxab hsiab
                                                          hbb1 hbb2 hocca hoccb hspa hita hspb hitb hlgab (Or.inl (by simpa using h1.1))
                                                          (Or.inr (by simpa using h2b.1)) h2b.2 (Or.inr ⟨rfl, hltab, hble⟩)
                                                          (Or.inr ⟨rfl, Or.inr h1.2⟩) hproxyab hE hN hG1
                                              · have hd1f : (delta == 1) = false := beq_false_of_ne hd1
                                                simp [hd1f] at hcr
                                        -- Trichotomy on `k₁` vs `k₂`
                                        rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
                                        · exact Or.inl (Or.inl (dischargeCross ht₁ ht₂ hfind₁ hfind₂ hsk₁ hsk₂ hget₁ hget₂ hpfx12 hsi12
                                            hocc₁ hocc₂ hsp₁ hit₁ hsp₂ hit₂ hlgImp12 hbef1Ok hcr1Ok haft2Ok hlt hproxy12 hfwd))
                                        · -- Same iteration `k₁ = k₂`!
                                          cases same with
                                          | bar dir bIdx =>
                                            cases dir
                                            · dsimp only at hsameR
                                              cases hf1 : il₂.befBars.find? (fun e => e.1 == bIdx && !e.2.1) with
                                              | none => rw [hf1] at hsameR; cases hsameR
                                              | some e1 =>
                                                cases hf2 : il₁.aftBars.find? (·.1 == bIdx) with
                                                | none => rw [hf1, hf2] at hsameR; cases hsameR
                                                | some e2 =>
                                                  rw [hf1, hf2] at hsameR; simp only [Bool.and_eq_true] at hsameR
                                                  have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                                                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1 he2
                                                  rcases e1 with ⟨b1', cp1', imp1'⟩; rcases e2 with ⟨b2', imp2'⟩
                                                  dsimp only at he1 he2 hsameR; obtain ⟨hb1', hcp1'⟩ := he1; subst b1'; subst cp1'; subst b2'
                                                  obtain ⟨rfl, rfl⟩ := hsameR
                                                  have h1 := List.all_eq_true.mp hbef2Ok _ (List.mem_of_find?_eq_some hf1)
                                                  have h2b := List.all_eq_true.mp haft1Ok _ (List.mem_of_find?_eq_some hf2)
                                                  cases hbb2 : bBars₂[bIdx]? with
                                                  | none => rw [hbb2] at h1; cases h1
                                                  | some bb2 =>
                                                    cases hbb1 : bBars₁[bIdx]? with
                                                    | none => rw [hbb1] at h2b; cases h2b
                                                    | some bb1 =>
                                                      rcases bb2 with ⟨bbp2, bgb2⟩; rcases bb1 with ⟨bbp1, bgb1⟩
                                                      rw [hbb2] at h1; rw [hbb1] at h2b
                                                      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2b
                                                      exact Or.inl (Or.inr (syncBefore_of_sameLoop_bar_gen hpart hno ht₂ ht₁ hfind₂ hfind₁
                                                        hsk₂ hsk₁ hget₂ hget₁ hpfx21 hsi21 hbb2 hbb1 hocc₂ hocc₁ hsp₂ hit₂ hsp₁ hit₁
                                                        hlgImp21 (Or.inl (by simpa using h1.1)) (Or.inr (by simpa using h2b.1)) h2b.2
                                                        (Or.inl ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩) (Or.inl ⟨rfl, Or.inl h1.2⟩) hproxy21 hE hN hG1))
                                            · dsimp only at hsameR
                                              cases hf1 : il₁.befBars.find? (fun e => e.1 == bIdx && !e.2.1) with
                                              | none => rw [hf1] at hsameR; cases hsameR
                                              | some e1 =>
                                                cases hf2 : il₂.aftBars.find? (·.1 == bIdx) with
                                                | none => rw [hf1, hf2] at hsameR; cases hsameR
                                                | some e2 =>
                                                  rw [hf1, hf2] at hsameR; simp only [Bool.and_eq_true] at hsameR
                                                  have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                                                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he1 he2
                                                  rcases e1 with ⟨b1', cp1', imp1'⟩; rcases e2 with ⟨b2', imp2'⟩
                                                  dsimp only at he1 he2 hsameR; obtain ⟨hb1', hcp1'⟩ := he1; subst b1'; subst cp1'; subst b2'
                                                  obtain ⟨rfl, rfl⟩ := hsameR
                                                  have h1 := List.all_eq_true.mp hbef1Ok _ (List.mem_of_find?_eq_some hf1)
                                                  have h2b := List.all_eq_true.mp haft2Ok _ (List.mem_of_find?_eq_some hf2)
                                                  cases hbb1 : bBars₁[bIdx]? with
                                                  | none => rw [hbb1] at h1; cases h1
                                                  | some bb1 =>
                                                    cases hbb2 : bBars₂[bIdx]? with
                                                    | none => rw [hbb2] at h2b; cases h2b
                                                    | some bb2 =>
                                                      rcases bb1 with ⟨bbp1, bgb1⟩; rcases bb2 with ⟨bbp2, bgb2⟩
                                                      rw [hbb1] at h1; rw [hbb2] at h2b
                                                      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2b
                                                      exact Or.inl (Or.inl (syncBefore_of_sameLoop_bar_gen hpart hno ht₁ ht₂ hfind₁ hfind₂
                                                        hsk₁ hsk₂ hget₁ hget₂ hpfx12 hsi12 hbb1 hbb2 hocc₁ hocc₂ hsp₁ hit₁ hsp₂ hit₂
                                                        hlgImp12 (Or.inl (by simpa using h1.1)) (Or.inr (by simpa using h2b.1)) h2b.2
                                                        (Or.inl ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩) (Or.inl ⟨rfl, Or.inl h1.2⟩) hproxy12 hE hN hG1))
                                          | cpBar dir bIdx =>
                                            cases dir
                                            · dsimp only at hsameR
                                              cases hf1 : il₂.befBars.find? (fun e => e.1 == bIdx && e.2.1) with
                                              | none => rw [hf1] at hsameR; cases hsameR
                                              | some e1 =>
                                                cases hf2 : il₁.aftBars.find? (·.1 == bIdx) with
                                                | none => rw [hf1, hf2] at hsameR; cases hsameR
                                                | some e2 =>
                                                  rw [hf1, hf2] at hsameR; simp only [Bool.and_eq_true] at hsameR
                                                  have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                                                  simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
                                                  rcases e1 with ⟨b1', cp1', imp1'⟩; rcases e2 with ⟨b2', imp2'⟩
                                                  dsimp only at he1 he2 hsameR; obtain ⟨hb1', hcp1'⟩ := he1; subst b1'; subst cp1'; subst b2'
                                                  obtain ⟨rfl, rfl⟩ := hsameR
                                                  have h1 := List.all_eq_true.mp hbef2Ok _ (List.mem_of_find?_eq_some hf1)
                                                  have h2b := List.all_eq_true.mp haft1Ok _ (List.mem_of_find?_eq_some hf2)
                                                  cases hbb2 : bBars₂[bIdx]? with
                                                  | none => rw [hbb2] at h1; cases h1
                                                  | some bb2 =>
                                                    cases hbb1 : bBars₁[bIdx]? with
                                                    | none => rw [hbb1] at h2b; cases h2b
                                                    | some bb1 =>
                                                      rcases bb2 with ⟨bbp2, bgb2⟩; rcases bb1 with ⟨bbp1, bgb1⟩
                                                      rw [hbb2] at h1; rw [hbb1] at h2b
                                                      simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2b
                                                      exact Or.inl (Or.inr (syncBefore_of_sameLoop_bar_gen hpart hno ht₂ ht₁ hfind₂ hfind₁
                                                        hsk₂ hsk₁ hget₂ hget₁ hpfx21 hsi21 hbb2 hbb1 hocc₂ hocc₁ hsp₂ hit₂ hsp₁ hit₁
                                                        hlgImp21 (Or.inl (by simpa using h1.1)) (Or.inr (by simpa using h2b.1)) h2b.2
                                                        (Or.inl ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩) (Or.inl ⟨rfl, Or.inr h1.2⟩) hproxy21 hE hN hG1))
                                            · dsimp only at hsameR
                                              cases hf1 : il₁.befBars.find? (fun e => e.1 == bIdx && e.2.1) with
                                              | none => rw [hf1] at hsameR; cases hsameR
                                              | some e1 =>
                                                cases hf2 : il₂.aftBars.find? (·.1 == bIdx) with
                                                | none => rw [hf1, hf2] at hsameR; cases hsameR
                                                | some e2 =>
                                                  rw [hf1, hf2] at hsameR; simp only [Bool.and_eq_true] at hsameR
                                                  have he1 := List.find?_some hf1; have he2 := List.find?_some hf2
                                                  simp only [Bool.and_eq_true, beq_iff_eq] at he1 he2
                                                  rcases e1 with ⟨b1', cp1', imp1'⟩; rcases e2 with ⟨b2', imp2'⟩
                                                  dsimp only at he1 he2 hsameR; obtain ⟨hb1', hcp1'⟩ := he1; subst b1'; subst cp1'; subst b2'
                                                  obtain ⟨rfl, rfl⟩ := hsameR
                                                  have h1 := List.all_eq_true.mp hbef1Ok _ (List.mem_of_find?_eq_some hf1)
                                                  have h2b := List.all_eq_true.mp haft2Ok _ (List.mem_of_find?_eq_some hf2)
                                                  cases hbb1 : bBars₁[bIdx]? with
                                                  | none => rw [hbb1] at h1; cases h1
                                                  | some bb1 =>
                                                    cases hbb2 : bBars₂[bIdx]? with
                                                    | none => rw [hbb2] at h2b; cases h2b
                                                    | some bb2 =>
                                                      rcases bb1 with ⟨bbp1, bgb1⟩; rcases bb2 with ⟨bbp2, bgb2⟩
                                                      rw [hbb1] at h1; rw [hbb2] at h2b
                                                      simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2b
                                                      exact Or.inl (Or.inl (syncBefore_of_sameLoop_bar_gen hpart hno ht₁ ht₂ hfind₁ hfind₂
                                                        hsk₁ hsk₂ hget₁ hget₂ hpfx12 hsi12 hbb1 hbb2 hocc₁ hocc₂ hsp₁ hit₁ hsp₂ hit₂
                                                        hlgImp12 (Or.inl (by simpa using h1.1)) (Or.inr (by simpa using h2b.1)) h2b.2
                                                        (Or.inl ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩) (Or.inl ⟨rfl, Or.inr h1.2⟩) hproxy12 hE hN hG1))
                                          | intervalDisj =>
                                            cases ho₁ : row₁.iv? with
                                            | none => rw [ho₁] at hsameR; cases hsameR
                                            | some iv₁ =>
                                              cases ho₂ : row₂.iv? with
                                              | none => rw [ho₁, ho₂] at hsameR; cases hsameR
                                              | some iv₂ =>
                                                rw [ho₁, ho₂] at hsameR; rw [ho₁] at hiv₁g; rw [ho₂] at hiv₂g
                                                right; intro addr₁ addr₂ hev₁ hev₂
                                                exact Or.inl (disj_of_intervalsSpec hiv ha₁ ha₂ hiv₁g hiv₂g hsameR hntid hcid hcuts hocc₁ hocc₂ addr₁ addr₂ hev₁ hev₂)
                                          | pureTidAll =>
                                            cases ho₁ : row₁.pureRef? with
                                            | none => rw [ho₁] at hsameR; cases hsameR
                                            | some pr₁ =>
                                              cases ho₂ : row₂.pureRef? with
                                              | none => rw [ho₁, ho₂] at hsameR; cases hsameR
                                              | some pr₂ =>
                                                rcases pr₁ with ⟨o₁, idx₁⟩; rcases pr₂ with ⟨o₂, idx₂⟩
                                                rw [ho₁, ho₂] at hsameR; rw [ho₁] at hp₁g; rw [ho₂] at hp₂g
                                                obtain ⟨core₁, vs₁, hsp₁', hpool₁, hev₁⟩ := hpure.2 ha₁ hp₁g
                                                obtain ⟨core₂, vs₂, hsp₂', hpool₂, hev₂⟩ := hpure.2 ha₂ hp₂g
                                                have hcached : ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (false = true → k₁ ≠ k₂) →
                                                    DisjointMod 4294967296 x₁ a₁.bytes
                                                      (if ((o₂ - o₁) % 4294967296) == 0 then x₂ else (x₂ + (o₂ - o₁) % 4294967296) % 4294967296) a₂.bytes := by
                                                  simp only [Bool.or_eq_true, List.getElem?_map, hpool₁, hpool₂, Option.map_some] at hsameR
                                                  rcases hsameR with hbb | hmem
                                                  · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
                                                  · exact precompDisjMode_0_get hdisj (List.contains_iff_mem.mp hmem) hpool₁ hpool₂
                                                right; intro addr₁ addr₂ he1 he2
                                                exact Or.inl (disj_of_pureTidSplit (diffOnly := false) hocc₁ hocc₂ (fun h => by cases h)
                                                  hsp₁' hsp₂' (hev₁ L cid M₀ cuts t₁ p₁ [(0, k₁)] hocc₁) (hev₂ L cid M₀ cuts t₂ p₂ [(0, k₁)] hocc₂) hcached addr₁ addr₂ he1 he2)
                                          | pureTidSelf =>
                                            simp only [Bool.and_eq_true, beq_iff_eq] at hsameR
                                            obtain ⟨heqij, hrest⟩ := hsameR
                                            have haeq : a₁ = a₂ := hsame heqij
                                            subst heqij; subst haeq
                                            cases ho₁ : row₁.pureRef? with
                                            | none => rw [ho₁] at hrest; cases hrest
                                            | some pr₁ =>
                                              rcases pr₁ with ⟨o₁, idx₁⟩
                                              rw [ho₁] at hrest hp₁g
                                              obtain ⟨core₁, vs₁, hsp₁', hpool₁, hev₁⟩ := hpure.2 ha₁ hp₁g
                                              have hcached := precompDisjMode_1_get hdisj (List.contains_iff_mem.mp hrest) hpool₁ hpool₁
                                              have hdelta0 : (o₁ - o₁) % 4294967296 = 0 := by simp
                                              have hkeyNe : t₁ * a₁.parts + p₁ ≠ t₂ * a₁.parts + p₂ := by
                                                intro heq
                                                have hp1Lt := hocc₁.2.1; have hp2Lt := hocc₂.2.1; have hpos : 0 < a₁.parts := by omega
                                                have htEq : t₁ = t₂ := by
                                                  have h1 : (t₁ * a₁.parts + p₁) / a₁.parts = t₁ := by
                                                    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp1Lt, Nat.zero_add]
                                                  have h2 : (t₂ * a₁.parts + p₂) / a₁.parts = t₂ := by
                                                    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp2Lt, Nat.zero_add]
                                                  rw [← h1, ← h2, heq]
                                                have hpEq : p₁ = p₂ := by subst htEq; omega
                                                exact hne (by simp [htEq, hpEq])
                                              right; intro addr₁ addr₂ he1 he2
                                              exact Or.inl (disj_of_pureTidSplit (diffOnly := true) hocc₁ hocc₂ (fun _ => hkeyNe)
                                                hsp₁' hsp₁' (hev₁ L cid M₀ cuts t₁ p₁ [(0, k₁)] hocc₁) (hev₁ L cid M₀ cuts t₂ p₂ [(0, k₁)] hocc₂)
                                                (by rwa [hdelta0]) addr₁ addr₂ he1 he2)
                                          | splitTid diff sm =>
                                            exact handleSplit true diff sm (fun _ => ⟨k₁, rfl, rfl, fun hgeq => by
                                              have hgrpeq : grp₁ = grp₂ := by rw [hgeq] at hg₁; rw [hg₁] at hg₂; exact Option.some.inj hg₂
                                              subst hgrpeq
                                              have hskeq : sk₁ = sk₂ := by rw [hsk₁] at hsk₂; exact Option.some.inj hsk₂
                                              subst hskeq
                                              rw [hget₁] at hget₂; injection hget₂ with heqL; injection heqL with hlpE _ _ _ _
                                              subst hlpE
                                              exact ⟨lp₁, p₁', p₂', hsp₁, hsp₂⟩⟩) hsameR
                                        · exact Or.inl (Or.inr (dischargeCross ht₂ ht₁ hfind₂ hfind₁ hsk₂ hsk₁ hget₂ hget₁ hpfx21 hsi21
                                            hocc₂ hocc₁ hsp₂ hit₂ hsp₁ hit₁ hlgImp21 hbef2Ok hcr2Ok haft1Ok hgt hproxy21 hbwd))
      | intervalDisj =>
        simp only [checkBarLoopPairRowRule, hacc₁, hacc₂] at h2
        cases ho₁ : row₁.iv? with
        | none => rw [ho₁] at h2; cases h2
        | some iv₁ =>
          cases ho₂ : row₂.iv? with
          | none => rw [ho₁, ho₂] at h2; cases h2
          | some iv₂ =>
            rw [ho₁, ho₂] at h2; rw [ho₁] at hiv₁g; rw [ho₂] at hiv₂g
            right; intro addr₁ addr₂ hev₁ hev₂
            exact Or.inl (disj_of_intervalsSpec hiv ha₁ ha₂ hiv₁g hiv₂g h2 hntid hcid hcuts hocc₁ hocc₂ addr₁ addr₂ hev₁ hev₂)
      | pureTidAll =>
        simp only [checkBarLoopPairRowRule, hacc₁, hacc₂] at h2
        cases ho₁ : row₁.pureRef? with
        | none => rw [ho₁] at h2; cases h2
        | some pr₁ =>
          cases ho₂ : row₂.pureRef? with
          | none => rw [ho₁, ho₂] at h2; cases h2
          | some pr₂ =>
            rcases pr₁ with ⟨o₁, idx₁⟩; rcases pr₂ with ⟨o₂, idx₂⟩
            rw [ho₁, ho₂] at h2; rw [ho₁] at hp₁g; rw [ho₂] at hp₂g
            obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpure.2 ha₁ hp₁g
            obtain ⟨core₂, vs₂, hsp₂, hpool₂, hev₂⟩ := hpure.2 ha₂ hp₂g
            have hcached : ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (false = true → k₁ ≠ k₂) →
                DisjointMod 4294967296 x₁ a₁.bytes
                  (if ((o₂ - o₁) % 4294967296) == 0 then x₂ else (x₂ + (o₂ - o₁) % 4294967296) % 4294967296) a₂.bytes := by
              simp only [Bool.or_eq_true, List.getElem?_map, hpool₁, hpool₂, Option.map_some] at h2
              rcases h2 with hbb | hmem
              · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
              · exact precompDisjMode_0_get hdisj (List.contains_iff_mem.mp hmem) hpool₁ hpool₂
            right; intro addr₁ addr₂ he1 he2
            exact Or.inl (disj_of_pureTidSplit (diffOnly := false) hocc₁ hocc₂ (fun h => by cases h)
              hsp₁ hsp₂ (hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁) (hev₂ L cid M₀ cuts t₂ p₂ it₂ hocc₂) hcached addr₁ addr₂ he1 he2)
      | pureTidSelf =>
        simp only [checkBarLoopPairRowRule, hacc₁, hacc₂, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
        obtain ⟨⟨heqij, hnil⟩, hrest⟩ := h2
        have haeq : a₁ = a₂ := hsame heqij
        subst heqij; subst haeq
        cases ho₁ : row₁.pureRef? with
        | none => rw [ho₁] at hrest; cases hrest
        | some pr₁ =>
          rcases pr₁ with ⟨o₁, idx₁⟩
          rw [ho₁] at hrest hp₁g
          obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpure.2 ha₁ hp₁g
          have hcached := precompDisjMode_1_get hdisj (List.contains_iff_mem.mp hrest) hpool₁ hpool₁
          have hdelta0 : (o₁ - o₁) % 4294967296 = 0 := by simp
          have hit1 : it₁ = [] := validIters_nil_eq (by have hv := hocc₁.2.2.1; rwa [hnil] at hv)
          have hit2 : it₂ = [] := validIters_nil_eq (by have hv := hocc₂.2.2.1; rwa [hnil] at hv)
          have hkeyNe : t₁ * a₁.parts + p₁ ≠ t₂ * a₁.parts + p₂ := by
            intro heq
            have hp1Lt := hocc₁.2.1; have hp2Lt := hocc₂.2.1; have hpos : 0 < a₁.parts := by omega
            have htEq : t₁ = t₂ := by
              have h1 : (t₁ * a₁.parts + p₁) / a₁.parts = t₁ := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp1Lt, Nat.zero_add]
              have h2 : (t₂ * a₁.parts + p₂) / a₁.parts = t₂ := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp2Lt, Nat.zero_add]
              rw [← h1, ← h2, heq]
            have hpEq : p₁ = p₂ := by subst htEq; omega
            exact hne (by simp [htEq, hpEq, hit1, hit2])
          right; intro addr₁ addr₂ he1 he2
          exact Or.inl (disj_of_pureTidSplit (diffOnly := true) hocc₁ hocc₂ (fun _ => hkeyNe)
            hsp₁ hsp₁ (hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁) (hev₁ L cid M₀ cuts t₂ p₂ it₂ hocc₂)
            (by rwa [hdelta0]) addr₁ addr₂ he1 he2)
      | splitTid diff sm =>
        simp only [checkBarLoopPairRowRule] at h2
        exact handleSplit false diff sm (fun h => by cases h) h2

/-- Master `ProofCore` shared-memory DRF theorem for `bar.sync 0` + `cp.async` loop pipelines
(plain pure address table). -/
theorem DrfSummary.trackedSharedDRF_of_barLoopRows {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {skelPairs : List (Nat × Nat × Nat)}
    {barLoopAccs : List BarLoopAccData}
    {ivs : List (Option (ℤ × ℤ))}
    {pool : List (List (Nat × ℤ))}
    {pureReps : List (Nat × Nat)}
    {pureRefs : List (Option (ℤ × Nat))}
    {modReps : List (Nat × ℤ × Nat × Nat)}
    {modIdxs : List (List (Nat × Nat))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    {ruleRows : List (List BarLoopPairRule)}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hbl : checkPrecompBarLoopTable S skelPairs barLoopAccs = true)
    (hiv : checkPrecompIntervals S ivs = true)
    (hpure : checkPrecompPureAddrs S pool pureReps pureRefs = true)
    (hmod : checkPrecompModAddrs S pool modReps modIdxs = true)
    (hdisj : checkPrecompDisjMode pool disjs = true)
    (hchk : S.checkBarLoopPairRows skelPairs barLoopAccs ivs pool pureRefs modIdxs disjs ruleRows = true) :
    S.TrackedSharedDRF ms params binding Safe :=
  DrfSummary.trackedSharedDRF_of_barLoopRows_gen hdlf hbl (intervalsSpec_of_check hiv) (pureAddrsSpec_of_check hpure) hmod hdisj hchk

/-- Master `ProofCore` shared-memory DRF theorem for `bar.sync 0` + `cp.async` loop pipelines
(shared-`SymDag` pure address table). -/
theorem DrfSummary.trackedSharedDRF_of_barLoopRows_dag {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {skelPairs : List (Nat × Nat × Nat)}
    {barLoopAccs : List BarLoopAccData}
    {ivs : List (Option (ℤ × ℤ))}
    {dag : SymDag}
    {pool : List (List (Nat × ℤ))}
    {dagGroups : List (Nat × List (Nat × Nat × Nat))}
    {pureReps : List (Nat × Nat)}
    {pureRefs : List (Option (ℤ × Nat))}
    {modReps : List (Nat × ℤ × Nat × Nat)}
    {modIdxs : List (List (Nat × Nat))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    {ruleRows : List (List BarLoopPairRule)}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hbl : checkPrecompBarLoopTable S skelPairs barLoopAccs = true)
    (hiv : checkPrecompIntervals S ivs = true)
    (hpureDag : checkPrecompPureAddrsDag S dag pool dagGroups pureReps pureRefs = true)
    (hmod : checkPrecompModAddrs S pool modReps modIdxs = true)
    (hdisj : checkPrecompDisjMode pool disjs = true)
    (hchk : S.checkBarLoopPairRows skelPairs barLoopAccs ivs pool pureRefs modIdxs disjs ruleRows = true) :
    S.TrackedSharedDRF ms params binding Safe :=
  DrfSummary.trackedSharedDRF_of_barLoopRows_gen hdlf hbl (intervalsSpec_of_check hiv) (pureAddrsSpec_of_checkDag hpureDag) hmod hdisj hchk

/-- Master `ProofCore` shared-memory DRF theorem for `bar.sync 0` + `cp.async` loop pipelines
using shared-`SymDag` interval bounds (`checkPrecompIntervalsDag`, avoiding `addrPool` bloat). -/
theorem DrfSummary.trackedSharedDRF_of_barLoopRows_ivDag {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {skelPairs : List (Nat × Nat × Nat)}
    {barLoopAccs : List BarLoopAccData}
    {ivDag : SymDag}
    {ivDagEntries : List (Nat × Nat × Nat)}
    {ivGuides : List (Option IvGuide)}
    {ivs : List (Option (ℤ × ℤ))}
    {pureDag : SymDag}
    {pool : List (List (Nat × ℤ))}
    {dagGroups : List (Nat × List (Nat × Nat × Nat))}
    {pureReps : List (Nat × Nat)}
    {pureRefs : List (Option (ℤ × Nat))}
    {modReps : List (Nat × ℤ × Nat × Nat)}
    {modIdxs : List (List (Nat × Nat))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    {ruleRows : List (List BarLoopPairRule)}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hbl : checkPrecompBarLoopTable S skelPairs barLoopAccs = true)
    (hivDag : checkPrecompIntervalsDag S ivDag ivDagEntries ivGuides ivs = true)
    (hpureDag : checkPrecompPureAddrsDag S pureDag pool dagGroups pureReps pureRefs = true)
    (hmod : checkPrecompModAddrs S pool modReps modIdxs = true)
    (hdisj : checkPrecompDisjMode pool disjs = true)
    (hchk : S.checkBarLoopPairRows skelPairs barLoopAccs ivs pool pureRefs modIdxs disjs ruleRows = true) :
    S.TrackedSharedDRF ms params binding Safe :=
  DrfSummary.trackedSharedDRF_of_barLoopRows_gen hdlf hbl (intervalsSpec_of_checkDag hivDag) (pureAddrsSpec_of_checkDag hpureDag) hmod hdisj hchk

end BarSyncLoopDrfCore
end PtxSem.Symbolic.Reconstruct.DlfDrf
