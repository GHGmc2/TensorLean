import Reconstruct.DlfDrf.Summary

/-!
# Release-Clean Proof-Tracking DLF & DRF Replay Core (`Reconstruct.DlfDrf.ProofTrack`)

Small, general, zero-`Check`, zero-`HB`, zero-`DRF`, zero-SMT `ProofCore` replay primitives
1-to-1 tracking TensorLean's deadlock-freedom and data-race-freedom analysis:

1. **Per-object DLF composition (`allCtasDeadlockFree_of_perObject`, `singleShotObj_conditions`)**:
   Assembles the six `SyncModel` conditions directly per synchronization object (`mbarObj`,
   `barObj`, `copyObj`, `wgObj`, `warpObj`) plus a topological `rank` witness for `NoCircularWait`.
2. **Unified `SyncModel.Before` happens-before (`SyncBefore`, `SyncHbOrdered`)**:
   Every happens-before ordering in `TrackedPairSafe` / `TrackedSharedDRF` / `TrackedDRFUnder`
   is proved directly inside `S.sync.syncModel` via `SyncModel.Before` (`Before.of_prog`,
   `Before.of_one_hop`, `Before.of_two_hops`), eliminating any side-channel ordering shortcuts.
3. **General `DRF.Pairs` address-disjointness lemmas**:
   Direct `ProofCore` soundness lemmas matching `DRF/Pairs.lean` (`spanRange`, `spanLowRange`,
   linear stride partitioning, and modular class separation).

Zero `sorryAx`, zero `native_decide`, zero bespoke per-kernel `decide` pair checkers.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend Relation
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

/-! ## 1. Per-Object DLF Proof-Tracking Composition -/

namespace SyncModel
variable {T : Nat} {M : SyncModel T} {P : SyncPlan T}

/-- Assemble all six `SyncModel` conditions from per-object proofs plus a topological `rank`
witness for `NoCircularWait`. -/
theorem conditions_of_perObject
    (hObj : ∀ o : Nat,
      M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o ∧ M.WellNumberedAt P o)
    (hOrder : M.NoCircularWait P) :
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P :=
  ⟨exact_of_at (fun o => (hObj o).1),
   fun o => (hObj o).2.1,
   fun o => (hObj o).2.2.1,
   fun o => (hObj o).2.2.2.1,
   hOrder,
   wellNumbered_of_at (fun o => (hObj o).2.2.2.2)⟩

/-- Generic single-shot (`phases o = 1`) synchronization object proof covering every `copyObj`,
`cpGrpObj`, and `wgObj` (`HB.ModelOf.lean`). -/
theorem singleShotObj_conditions {o : Nat}
    (hph : P.phases o = 1)
    (hneedPos : ∀ J, 0 < M.need o J)
    (hcontrib : ∀ e, M.contribObj? e = some o → 0 < M.amount e ∧ P.num e = 0)
    (hsum0 : ∑ e ∈ M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = 0), M.amount e = M.need o 0)
    (hwait : ∀ t i, M.waitObj? (t, i) = some o → M.act t i = some (.waitParity o 0) ∧ P.num (t, i) = 0) :
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o ∧ M.WellNumberedAt P o := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hneedPos, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨hpos, hn0⟩ := hcontrib e he
      exact ⟨hpos, by omega, by omega⟩
    · intro J hJ
      have hJ0 : J = 0 := by omega
      subst hJ0
      exact hsum0
    · rw [hph]
      rw [Finset.sum_eq_zero]
      · exact hneedPos 1
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        have hn0 := (hcontrib e hc).2
        omega
  · intro e he
    rcases e with ⟨t, i⟩
    have hn0 := (hwait t i he).2
    omega
  · intro x y hx hy hxy
    have hnx := (hcontrib x hx).2
    have hny := (hcontrib y hy).2
    omega
  · intro w hw hlt
    rcases w with ⟨t, i⟩
    have hnw := (hwait t i hw).2
    omega
  · refine ⟨?_, ?_⟩
    · intro t i p hp
      have hw : M.waitObj? (t, i) = some o := (waitObj?_eq (e := (t, i))).mpr (Or.inl ⟨p, hp⟩)
      obtain ⟨hact, hn0⟩ := hwait t i hw
      rw [hp] at hact
      injection hact with hact'
      injection hact' with _ hp0
      subst hp0
      exact ⟨by simp [hn0], Or.inl (by omega)⟩
    · intro t i hr
      have hw : M.waitObj? (t, i) = some o := (waitObj?_eq (e := (t, i))).mpr (Or.inr hr)
      obtain ⟨hact, _⟩ := hwait t i hw
      rw [hr] at hact
      cases hact

/-- Generic multi-phase synchronization object proof (`mbarrier` or named `bar.sync`/`bar.arrive`)
matching `HB.DeadlockVCs` + `HB.Counts`. -/
theorem multiPhaseObj_conditions {o : Nat}
    (hneedPos : ∀ J, 0 < M.need o J)
    (hcontrib : ∀ e, M.contribObj? e = some o → 0 < M.amount e ∧ 0 ≤ P.num e ∧ P.num e < P.phases o)
    (hsum : ∀ (J : Nat), J < P.phases o →
      ∑ e ∈ M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = J), M.amount e = M.need o J)
    (hwait : ∀ e, M.waitObj? e = some o → P.num e < P.phases o)
    (hnoEarly : M.NoEarlyArrivalAt P o)
    (hnoLap : M.NoLappingAt P o)
    (hwellNum : M.WellNumberedAt P o) :
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o ∧ M.WellNumberedAt P o := by
  refine ⟨⟨hneedPos, ?_, hsum, ?_⟩, hwait, hnoEarly, hnoLap, hwellNum⟩
  · intro e he
    obtain ⟨hpos, hlo, hhi⟩ := hcontrib e he
    exact ⟨hpos, hlo, by omega⟩
  · rw [Finset.sum_eq_zero]
    · exact hneedPos (P.phases o)
    · intro e he
      obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
      have hhi := (hcontrib e hc).2.2
      omega

/-- Generic `NoCircularWait` topological rank for any CTA-wide `barObj` + per-thread single-shot
async copy (`cpIssue`/`cpWait` or `tmaLoadAt`) synchronization model, supporting both in-round
and cross-barrier prefetched async copies. -/
theorem noCircularWait_of_barSync_cpAsync {barObj N : Nat}
    (hN : N ≤ T)
    (hcta_copy : ∀ (c : Fin T), N ≤ c.1 →
      ∃ (t : Fin T) (i_iss : Nat) (o_iss o_grp : Nat),
        t.1 < N ∧ i_iss < (M.prog t).length ∧
        M.prog c = [.waitParity o_iss 0, .contrib o_grp 1] ∧
        M.act t i_iss = some (.contrib o_iss 1) ∧
        (∀ e, M.contribObj? e = some o_iss → e = (t, i_iss)) ∧
        (∀ e, M.waitObj? e = some o_grp → e.1 = t ∧ i_iss < e.2))
    (hcta_acts : ∀ (t : Fin T) (i : Nat), t.1 < N →
      ∀ a, M.act t i = some a →
        a = .contrib barObj 1 ∨ a = .waitRound barObj ∨
        (∃ o, a = .contrib o 1 ∧ ∀ w, M.waitObj? w = some o → N ≤ w.1) ∨
        (∃ o, a = .waitParity o 0 ∧ ∀ c, M.contribObj? c = some o → N ≤ c.1))
    (hbar_pair : ∀ (t : Fin T) (i : Nat), t.1 < N →
      (M.act t i = some (.contrib barObj 1) →
        i + 1 < (M.prog t).length ∧ M.act t (i + 1) = some (.waitRound barObj) ∧ P.num (t, i) = P.num (t, i + 1)) ∧
      (M.act t i = some (.waitRound barObj) →
        0 < i ∧ M.act t (i - 1) = some (.contrib barObj 1) ∧ P.num (t, i - 1) = P.num (t, i)))
    (hbar_round : ∀ (t : Fin T) (i : Nat), t.1 < N →
      M.act t i = some (.contrib barObj 1) →
      P.num (t, i) = (((M.prog t).take i).count (.waitRound barObj) : ℤ))
    (hbar_no_copy : ∀ (c : Fin T) (i : Nat), N ≤ c.1 →
      M.contribObj? (c, i) ≠ some barObj ∧ M.waitObj? (c, i) ≠ some barObj) :
    M.NoCircularWait P := by
  classical
  let B : Nat := (Finset.univ.sup fun t : Fin T => (M.prog t).length) + 1
  have hB : ∀ t : Fin T, (M.prog t).length < B := fun t => by
    have hle : (M.prog t).length ≤ Finset.univ.sup (fun t : Fin T => (M.prog t).length) :=
      Finset.le_sup (f := fun t : Fin T => (M.prog t).length) (Finset.mem_univ t)
    omega
  let roundOf (t : Fin T) (i : Nat) : Nat := ((M.prog t).take i).count (.waitRound barObj)
  let ctaRank (t : Fin T) (i : Nat) : Nat :=
    match M.act t i with
    | some (.contrib o _) =>
      if o == barObj then (4 * B + 4) * roundOf t i + 4 * B
      else (4 * B + 4) * roundOf t i + 4 * i
    | some (.waitRound o) =>
      if o == barObj then (4 * B + 4) * roundOf t i + 4 * B + 1
      else (4 * B + 4) * roundOf t i + 4 * i
    | _ => (4 * B + 4) * roundOf t i + 4 * i
  let rank : SyncEv T → Nat := fun e =>
    if hlt : e.1.1 < N then ctaRank e.1 e.2
    else
      let wit := hcta_copy e.1 (Nat.le_of_not_lt hlt)
      let t := wit.choose
      let i_iss := wit.choose_spec.choose
      if e.2 == 0 then ctaRank t i_iss + 1 else ctaRank t i_iss + 2
  have hround_mono : ∀ (t : Fin T) {i j : Nat}, i ≤ j → roundOf t i ≤ roundOf t j := by
    intro t i j hij
    exact (List.take_prefix_take_left (l := M.prog t) hij).count_le (.waitRound barObj)
  have hround_succ : ∀ (t : Fin T) (i : Nat), i < (M.prog t).length →
      roundOf t (i + 1) = roundOf t i + if M.act t i = some (.waitRound barObj) then 1 else 0 := by
    intro t i hi
    have hget : (M.prog t)[i]? = some ((M.prog t)[i]'hi) := List.getElem?_eq_getElem hi
    have hact_eq : M.act t i = some ((M.prog t)[i]'hi) := hget
    rw [hact_eq]
    dsimp only [roundOf]
    rw [List.take_add_one, hget, Option.toList_some, List.count_append, List.count_singleton]
    by_cases hw : (M.prog t)[i] = .waitRound barObj
    · simp [hw]
    · simp [hw]
  have hcta_step : ∀ (t : Fin T) (i : Nat), t.1 < N → i + 1 < (M.prog t).length →
      ctaRank t i < ctaRank t (i + 1) := by
    intro t i ht hi1
    have hi : i < (M.prog t).length := by omega
    have hBi : i + 1 < B := lt_trans hi1 (hB t)
    have hr := hround_succ t i hi
    have hact_i : M.act t i = some ((M.prog t)[i]'hi) := by
      simp [SyncModel.act, List.getElem?_eq_getElem hi]
    have hact_i1 : M.act t (i + 1) = some ((M.prog t)[i + 1]'hi1) := by
      simp [SyncModel.act, List.getElem?_eq_getElem hi1]
    rcases hcta_acts t i ht _ hact_i with hc | hw | ⟨o, hc, hcop⟩ | ⟨o, hw, _⟩
    · -- i is contrib barObj 1 -> i+1 is waitRound barObj, same round
      have hpair := (hbar_pair t i ht).1 (by rw [hact_i, hc])
      have hr' : roundOf t (i + 1) = roundOf t i := by
        rw [hr]; simp [hact_i, hc]
      dsimp only [ctaRank]
      rw [hact_i, hc, hpair.2.1, hr']
      simp
    · -- i is waitRound barObj -> round increases by 1
      have hr' : roundOf t (i + 1) = roundOf t i + 1 := by
        rw [hr]; simp [hact_i, hw]
      have hmul := Nat.mul_succ (4 * B + 4) (roundOf t i)
      dsimp only [ctaRank]
      rw [hact_i, hw, hr', hmul]
      cases M.act t (i + 1) with
      | none => simp; omega
      | some a1 =>
        cases a1 with
        | contrib o1 _ =>
          by_cases ho : o1 = barObj
          · simp [ho]; omega
          · simp [ho]; omega
        | waitRound o1 =>
          by_cases ho : o1 = barObj
          · simp [ho]
          · simp [ho]; omega
        | waitParity o1 _ => simp; omega
    · -- i is contrib o 1 (non-barObj)
      have ho_ne : o ≠ barObj := by
        intro heq
        have hpair := (hbar_pair t i ht).1 (by rw [hact_i, hc, heq])
        have hw_bar : M.waitObj? (t, i + 1) = some o := by
          simp [SyncModel.waitObj?, SyncModel.actAt, hpair.2.1, heq]
        have hge : N ≤ t.1 := hcop (t, i + 1) hw_bar
        omega
      have hr' : roundOf t (i + 1) = roundOf t i := by
        rw [hr]; simp [hact_i, hc]
      dsimp only [ctaRank]
      rw [hact_i, hc, hr']
      simp only [beq_iff_eq, ho_ne, ↓reduceIte]
      cases M.act t (i + 1) with
      | none => simp
      | some a1 =>
        cases a1 with
        | contrib o1 _ =>
          by_cases ho1 : o1 = barObj
          · simp [ho1]; omega
          · simp [ho1]
        | waitRound o1 =>
          by_cases ho1 : o1 = barObj
          · simp [ho1]; omega
          · simp [ho1]
        | waitParity o1 _ => simp
    · -- i is waitParity o 0 (non-barObj)
      have hr' : roundOf t (i + 1) = roundOf t i := by
        rw [hr]; simp [hact_i, hw]
      dsimp only [ctaRank]
      rw [hact_i, hw, hr']
      cases M.act t (i + 1) with
      | none => simp
      | some a1 =>
        cases a1 with
        | contrib o1 _ =>
          by_cases ho1 : o1 = barObj
          · simp [ho1]; omega
          · simp [ho1]
        | waitRound o1 =>
          by_cases ho1 : o1 = barObj
          · simp [ho1]; omega
          · simp [ho1]
        | waitParity o1 _ => simp
  refine ⟨rank, ?_⟩
  intro a b hedge
  cases hedge with
  | @prog t i hi1 =>
    by_cases ht : t.1 < N
    · simp only [rank, ht, ↓reduceDIte]
      exact hcta_step t i ht hi1
    · simp only [rank, ht, ↓reduceDIte]
      have hge : N ≤ t.1 := Nat.le_of_not_lt ht
      have hlen : (M.prog t).length = 2 := by
        have hprog := (hcta_copy t hge).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
        rw [hprog]; rfl
      have hi0 : i = 0 := by omega
      subst hi0
      simp
  | @phase a b o ha hb hnum =>
    by_cases ho : o = barObj
    · subst ho
      have ha_cta : a.1.1 < N := by
        by_contra hge
        exact (hbar_no_copy a.1 a.2 (Nat.le_of_not_lt hge)).1 ha
      have hb_cta : b.1.1 < N := by
        by_contra hge
        exact (hbar_no_copy b.1 b.2 (Nat.le_of_not_lt hge)).2 hb
      simp only [rank, ha_cta, hb_cta, ↓reduceDIte]
      have ha_act : M.act a.1 a.2 = some (.contrib o 1) := by
        unfold SyncModel.contribObj? SyncModel.actAt at ha
        cases hact : M.act a.1 a.2 with
        | none => simp [hact] at ha
        | some act =>
          rw [hact] at ha
          cases act with
          | contrib o' amt =>
            injection ha with ho'
            subst ho'
            rcases hcta_acts a.1 a.2 ha_cta _ hact with hc | hw | ⟨o1, hc, hcop⟩ | ⟨o1, hw, _⟩
            · exact congrArg some hc
            · cases hw
            · injection hc with ho1 hamt; subst hamt; rfl
            · cases hw
          | waitParity _ _ => simp at ha
          | waitRound _ => simp at ha
      have hb_act : M.act b.1 b.2 = some (.waitRound o) := by
        unfold SyncModel.waitObj? SyncModel.actAt at hb
        cases hact : M.act b.1 b.2 with
        | none => simp [hact] at hb
        | some act =>
          rw [hact] at hb
          cases act with
          | contrib _ _ => simp at hb
          | waitParity o' p =>
            injection hb with ho'
            subst ho'
            rcases hcta_acts b.1 b.2 hb_cta _ hact with hc | hw | ⟨_, hc, _⟩ | ⟨o1, hw, hcop⟩
            · cases hc
            · cases hw
            · cases hc
            · injection hw with ho1 _
              subst ho1
              exact absurd ha_cta (Nat.not_lt.mpr (hcop a ha))
          | waitRound o' =>
            injection hb with ho'
            subst ho'
            rfl
      have hbp := (hbar_pair b.1 b.2 hb_cta).2 hb_act
      have hra : P.num a = (roundOf a.1 a.2 : ℤ) := hbar_round a.1 a.2 ha_cta ha_act
      have hrb : P.num (b.1, b.2 - 1) = (roundOf b.1 (b.2 - 1) : ℤ) :=
        hbar_round b.1 (b.2 - 1) hb_cta hbp.2.1
      have hrb_eq : roundOf b.1 b.2 = roundOf b.1 (b.2 - 1) := by
        have hlt : b.2 - 1 < (M.prog b.1).length := SyncModel.act_lt hbp.2.1
        have hs := hround_succ b.1 (b.2 - 1) hlt
        have hsub : b.2 - 1 + 1 = b.2 := by omega
        rw [hsub] at hs
        rw [hs]
        simp [hbp.2.1]
      have hreq : roundOf a.1 a.2 = roundOf b.1 b.2 := by
        have h1 : (roundOf a.1 a.2 : ℤ) = (roundOf b.1 (b.2 - 1) : ℤ) := by
          rw [← hra, hnum, ← hbp.2.2, hrb]
        omega
      dsimp only [ctaRank]
      rw [ha_act, hb_act, hreq]
      simp
    · -- non-barObj: either CTA -> copy (o_iss) or copy -> CTA (o_grp)
      by_cases ha_cta : a.1.1 < N
      · -- a is CTA thread -> b must be copy thread (≥ N)
        have hb_copy : N ≤ b.1.1 := by
          unfold SyncModel.contribObj? SyncModel.actAt at ha
          cases hact : M.act a.1 a.2 with
          | none => simp [hact] at ha
          | some act =>
            rw [hact] at ha
            cases act with
            | contrib o' amt =>
              injection ha with ho'; subst ho'
              rcases hcta_acts a.1 a.2 ha_cta _ hact with hc | hw | ⟨o1, hc, hcop⟩ | ⟨_, hw, _⟩
              · injection hc with ho1 _; exact absurd ho1 ho
              · cases hw
              · injection hc with ho1 _; subst ho1; exact hcop b hb
              · cases hw
            | waitParity _ _ => simp at ha
            | waitRound _ => simp at ha
        have hb_nlt : ¬ b.1.1 < N := Nat.not_lt.mpr hb_copy
        simp only [rank, ha_cta, hb_nlt, ↓reduceDIte]
        let wit := hcta_copy b.1 hb_copy
        let t := wit.choose
        let i_iss := wit.choose_spec.choose
        let o_iss := wit.choose_spec.choose_spec.choose
        let o_grp := wit.choose_spec.choose_spec.choose_spec.choose
        have hspec := wit.choose_spec.choose_spec.choose_spec.choose_spec
        have hb0 : b.2 = 0 ∧ o = o_iss := by
          unfold SyncModel.waitObj? SyncModel.actAt SyncModel.act at hb
          rw [hspec.2.2.1] at hb
          cases hb2 : b.2 with
          | zero =>
            rw [hb2] at hb
            simp at hb
            exact ⟨rfl, by simpa [o_iss] using hb.symm⟩
          | succ k =>
            cases k with
            | zero => rw [hb2] at hb; simp at hb
            | succ k' => rw [hb2] at hb; simp at hb
        have ha_eq : a = (t, i_iss) := by
          rw [hb0.2] at ha
          exact hspec.2.2.2.2.1 a ha
        rw [ha_eq, hb0.1]
        change ctaRank t i_iss < if (0 == 0) = true then ctaRank t i_iss + 1 else ctaRank t i_iss + 2
        simp
      · -- a is copy thread (≥ N) -> b must be CTA thread (< N)
        have ha_ge : N ≤ a.1.1 := Nat.le_of_not_lt ha_cta
        let wit := hcta_copy a.1 ha_ge
        let t := wit.choose
        let i_iss := wit.choose_spec.choose
        let o_iss := wit.choose_spec.choose_spec.choose
        let o_grp := wit.choose_spec.choose_spec.choose_spec.choose
        have hspec := wit.choose_spec.choose_spec.choose_spec.choose_spec
        have ha1 : a.2 = 1 ∧ o = o_grp := by
          unfold SyncModel.contribObj? SyncModel.actAt SyncModel.act at ha
          rw [hspec.2.2.1] at ha
          cases ha2 : a.2 with
          | zero => rw [ha2] at ha; simp at ha
          | succ k =>
            cases k with
            | zero =>
              rw [ha2] at ha
              simp at ha
              exact ⟨rfl, by simpa [o_grp] using ha.symm⟩
            | succ k' => rw [ha2] at ha; simp at ha
        have hb_rel : b.1 = t ∧ i_iss < b.2 := by
          rw [ha1.2] at hb
          exact hspec.2.2.2.2.2 b hb
        have hb_cta : b.1.1 < N := hb_rel.1 ▸ hspec.1
        simp only [rank, ha_cta, hb_cta, ↓reduceDIte, ha1.1]
        have ha_ne_bar : o_iss ≠ barObj := by
          intro heq
          have hw0 : M.waitObj? (a.1, 0) = some barObj := by
            unfold SyncModel.waitObj? SyncModel.actAt SyncModel.act
            rw [hspec.2.2.1]
            change some o_iss = some barObj
            rw [heq]
          exact (hbar_no_copy a.1 0 ha_ge).2 hw0
        have hb_eq_t : b.1 = t := hb_rel.1
        have hlt_idx : i_iss < b.2 := hb_rel.2
        have hrm : roundOf t i_iss ≤ roundOf t b.2 := hround_mono t (Nat.le_of_lt hlt_idx)
        have hBt : b.2 < B := by
          have hblt : b.2 < (M.prog b.1).length := by
            unfold SyncModel.waitObj? SyncModel.actAt at hb
            cases hact : M.act b.1 b.2 with
            | none => simp [hact] at hb
            | some act => exact SyncModel.act_lt hact
          exact lt_trans hblt (hB b.1)
        have hBi : i_iss < B := lt_trans hspec.2.1 (hB t)
        have hcta_iss : ctaRank t i_iss = (4 * B + 4) * roundOf t i_iss + 4 * i_iss := by
          dsimp only [ctaRank]
          rw [hspec.2.2.2.1]
          have hbeq : (o_iss == barObj) = false := beq_false_of_ne ha_ne_bar
          change (if (o_iss == barObj) = true then (4 * B + 4) * roundOf t i_iss + 4 * B
                  else (4 * B + 4) * roundOf t i_iss + 4 * i_iss) = _
          rw [hbeq]
          rfl
        have hcta_b : (4 * B + 4) * roundOf t b.2 + 4 * b.2 ≤ ctaRank b.1 b.2 := by
          rw [hb_eq_t]
          dsimp only [ctaRank]
          cases M.act t b.2 with
          | none => simp
          | some act =>
            cases act with
            | contrib o1 _ =>
              by_cases ho1 : o1 = barObj
              · simp [ho1]; omega
              · simp [ho1]
            | waitRound o1 =>
              by_cases ho1 : o1 = barObj
              · simp [ho1]; omega
              · simp [ho1]
            | waitParity _ _ => simp
        change (if (1 == 0) = true then ctaRank t i_iss + 1 else ctaRank t i_iss + 2) < ctaRank b.1 b.2
        simp only [beq_iff_eq, one_ne_zero, ↓reduceIte]
        rw [hcta_iss]
        rcases Nat.eq_or_lt_of_le hrm with heq | hlt
        · rw [heq] at *; omega
        · have hmul : (4 * B + 4) * (roundOf t i_iss + 1) ≤ (4 * B + 4) * roundOf t b.2 :=
            Nat.mul_le_mul_left _ hlt
          have hstep : (4 * B + 4) * (roundOf t i_iss + 1) = (4 * B + 4) * roundOf t i_iss + (4 * B + 4) :=
            Nat.mul_succ (4 * B + 4) (roundOf t i_iss)
          omega

/-- Master generic per-object DLF theorem for any CTA-wide `barObj` + per-thread single-shot
async copy (`cpIssue`/`cpWait`) synchronization model. -/
theorem conditions_of_barSync_cpAsync {barObj N R : Nat}
    (hN : N ≤ T) (hNpos : 0 < N)
    (hneedPos : ∀ o J, 0 < M.need o J)
    (hbar_ph : P.phases barObj = R)
    (hbar_need : ∀ J < R, M.need barObj J = N)
    (hbar_pos : ∀ (t : Fin T), t.1 < N → ∀ r < R,
      ∃ i, i + 1 < (M.prog t).length ∧
        M.act t i = some (.contrib barObj 1) ∧ P.num (t, i) = (r : ℤ) ∧
        M.act t (i + 1) = some (.waitRound barObj) ∧ P.num (t, i + 1) = (r : ℤ))
    (hbar_mono : ∀ (t : Fin T) i j,
      M.act t i = some (.waitRound barObj) →
      M.act t j = some (.contrib barObj 1) →
      P.num (t, i) < P.num (t, j) → i < j)
    (hbar_only_cta : ∀ (t : Fin T) i, M.contribObj? (t, i) = some barObj →
      t.1 < N ∧ M.act t i = some (.contrib barObj 1) ∧ 0 ≤ P.num (t, i) ∧ P.num (t, i) < (R : ℤ))
    (hbar_uniq : ∀ (t : Fin T) i j,
      M.contribObj? (t, i) = some barObj → M.contribObj? (t, j) = some barObj →
      P.num (t, i) = P.num (t, j) → i = j)
    (hbar_wait : ∀ (t : Fin T) i, M.waitObj? (t, i) = some barObj →
      t.1 < N ∧ 0 < i ∧ M.act t i = some (.waitRound barObj) ∧
      M.act t (i - 1) = some (.contrib barObj 1) ∧ P.num (t, i - 1) = P.num (t, i) ∧ P.num (t, i) < (R : ℤ))
    (hsingle : ∀ o, o ≠ barObj →
      (P.phases o = 0 ∧ (∀ e, M.contribObj? e ≠ some o) ∧ (∀ e, M.waitObj? e ≠ some o)) ∨
      (P.phases o = 1 ∧ (∃! e, M.contribObj? e = some o) ∧
        (∀ e, M.contribObj? e = some o → M.amount e = 1 ∧ M.need o 0 = 1 ∧ P.num e = 0) ∧
        (∀ t i, M.waitObj? (t, i) = some o → M.act t i = some (.waitParity o 0) ∧ P.num (t, i) = 0)))
    (hOrder : M.NoCircularWait P) :
    M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  classical
  apply conditions_of_perObject _ hOrder
  intro o
  by_cases ho : o = barObj
  · subst ho
    apply multiPhaseObj_conditions (hneedPos o)
    · intro e he
      rcases e with ⟨t, i⟩
      obtain ⟨_, hact, hlo, hhi⟩ := hbar_only_cta t i he
      refine ⟨?_, hlo, by omega⟩
      simp [SyncModel.amount, SyncModel.actAt, hact]
    · intro J hJ
      rw [hbar_ph] at hJ
      rw [hbar_need J hJ]
      let S := M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = (J : ℤ))
      have hcard_threads : (Finset.univ.filter fun t : Fin T => t.1 < N).card = N := by
        have hbij : (Finset.univ.filter fun t : Fin T => t.1 < N).card = (Finset.range N).card := by
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
          · intro t₁ _ t₂ _ heq; exact Fin.ext heq
          · intro k hk
            have hkN : k < N := Finset.mem_range.mp hk
            exact ⟨⟨k, lt_of_lt_of_le hkN hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkN⟩, rfl⟩
        simpa using hbij
      have hsum_eq : ∑ e ∈ S, M.amount e = ∑ _t ∈ (Finset.univ.filter fun t : Fin T => t.1 < N), 1 := by
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e he
          obtain ⟨_, hc, _⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbar_only_cta e.1 e.2 hc).1⟩
        · intro e₁ he₁ e₂ he₂ ht
          obtain ⟨_, hc₁, hn₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨_, hc₂, hn₂⟩ := Finset.mem_filter.mp he₂
          rcases e₁ with ⟨t₁, i₁⟩; rcases e₂ with ⟨t₂, i₂⟩
          dsimp only at ht; subst ht
          have hi : i₁ = i₂ := hbar_uniq t₁ i₁ i₂ hc₁ hc₂ (by omega)
          subst hi; rfl
        · intro t ht
          have htN : t.1 < N := (Finset.mem_filter.mp ht).2
          obtain ⟨i, hi1, hact, hnum, _, _⟩ := hbar_pos t htN J hJ
          have hev : (t, i) ∈ M.events := by
            unfold SyncModel.events
            exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
              Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩⟩
          have hc : M.contribObj? (t, i) = some o := by
            simp [SyncModel.contribObj?, SyncModel.actAt, hact]
          exact ⟨(t, i), Finset.mem_filter.mpr ⟨hev, hc, hnum⟩, rfl⟩
        · intro e he
          obtain ⟨_, hc, _⟩ := Finset.mem_filter.mp he
          have hact := (hbar_only_cta e.1 e.2 hc).2.1
          simp [SyncModel.amount, SyncModel.actAt, hact]
      rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one, hcard_threads]
    · intro e he
      rcases e with ⟨t, i⟩
      have hw := (hbar_wait t i he).2.2.2.2.2
      omega
    · -- NoEarlyArrivalAt o
      intro x y hx hy hnum
      rcases x with ⟨tx, ix⟩
      rcases y with ⟨ty, iy⟩
      obtain ⟨htx, _, hlox, hhix⟩ := hbar_only_cta tx ix hx
      obtain ⟨hty, hacty, hloy, hhiy⟩ := hbar_only_cta ty iy hy
      have hr : (P.num (tx, ix)).toNat < R := by omega
      obtain ⟨iw, hiw1, _, _, hwaitw, hnumw⟩ := hbar_pos ty hty (P.num (tx, ix)).toNat hr
      have hnumw' : P.num (ty, iw + 1) = P.num (tx, ix) := by omega
      have hw_obj : M.waitObj? (ty, iw + 1) = some o := by
        simp [SyncModel.waitObj?, SyncModel.actAt, hwaitw]
      have h1 : M.Before P (tx, ix) (ty, iw + 1) :=
        Before.of_edge (Edge.phase hx hw_obj hnumw'.symm)
      have hlt : iw + 1 < iy := hbar_mono ty (iw + 1) iy hwaitw hacty (by omega)
      have h2 : M.Before P (ty, iw + 1) (ty, iy) := Before.of_prog hlt (SyncModel.act_lt hacty)
      exact Before.trans h1 h2
    · -- NoLappingAt o
      intro w hw hlt
      rcases w with ⟨t, i⟩
      obtain ⟨htN, _, hactw, _, _, hnumw⟩ := hbar_wait t i hw
      have hnum_ge0 : 0 ≤ P.num (t, i) := by
        obtain ⟨_, _, hlo, _⟩ := hbar_only_cta t (i - 1) (by
          simp [SyncModel.contribObj?, SyncModel.actAt, (hbar_wait t i hw).2.2.2.1])
        have heq := (hbar_wait t i hw).2.2.2.2.1
        omega
      have hr1 : (P.num (t, i) + 1).toNat < R := by omega
      obtain ⟨j, hj1, hactj, hnumj, _, _⟩ := hbar_pos t htN (P.num (t, i) + 1).toNat hr1
      have hnumj' : P.num (t, j) = P.num (t, i) + 1 := by omega
      have hcj : M.contribObj? (t, j) = some o := by
        simp [SyncModel.contribObj?, SyncModel.actAt, hactj]
      have hij : i < j := hbar_mono t i j hactw hactj (by omega)
      exact ⟨(t, j), hcj, hnumj', Before.of_prog hij (SyncModel.act_lt hactj)⟩
    · -- WellNumberedAt o
      refine ⟨?_, ?_⟩
      · intro t i p hp
        have hw : M.waitObj? (t, i) = some o := (waitObj?_eq (e := (t, i))).mpr (Or.inl ⟨p, hp⟩)
        have hact := (hbar_wait t i hw).2.2.1
        rw [hp] at hact; cases hact
      · intro t i hr
        have hw : M.waitObj? (t, i) = some o := (waitObj?_eq (e := (t, i))).mpr (Or.inr hr)
        obtain ⟨_, hi0, _, hprev, hnumeq, _⟩ := hbar_wait t i hw
        exact ⟨1, hi0, hprev, hnumeq⟩
  · rcases hsingle o ho with ⟨hph0, hnoC, hnoW⟩ | ⟨hph1, ⟨e0, he0, huniq⟩, hcon, hwait⟩
    · exact unusedObj_conditions hnoC hnoW hph0 (hneedPos o)
    · apply singleShotObj_conditions hph1 (hneedPos o)
      · intro e he
        obtain ⟨hamt, _, hn0⟩ := hcon e he
        exact ⟨by omega, hn0⟩
      · obtain ⟨hamt0, hneed0, hn0⟩ := hcon e0 he0
        have he0_ev : e0 ∈ M.events := by
          unfold SyncModel.events
          unfold SyncModel.contribObj? SyncModel.actAt at he0
          cases hact : M.act e0.1 e0.2 with
          | none => simp [hact] at he0
          | some act =>
            exact Finset.mem_biUnion.mpr ⟨e0.1, Finset.mem_univ e0.1,
              Finset.mem_image.mpr ⟨e0.2, Finset.mem_range.mpr (SyncModel.act_lt hact), rfl⟩⟩
        have hfilt : M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = 0) = {e0} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨_, hc, _⟩; exact huniq e hc
          · intro heq; subst heq; exact ⟨he0_ev, he0, hn0⟩
        rw [hfilt, Finset.sum_singleton, hamt0, hneed0]
      · exact hwait

end SyncModel

section PerObjectDlf
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Master per-object DLF proof-tracking theorem for `DlfSummary`. -/
theorem DlfSummary.allCtasDeadlockFree_of_perObject {S : DlfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    (h : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (i : ms.In sz) (cuts : CutVal) (cid : Dim3),
      Safe L M₀ sz →
      S.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) params binding L).pre s i M₀ →
      S.CutValSatisfies L M₀ cuts →
      cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
      let M := S.syncModel L cid M₀ cuts
      let P := S.syncPlan L cid M₀ cuts
      (∀ o : Nat, M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o ∧ M.WellNumberedAt P o) ∧
      M.NoCircularWait P) :
    S.AllCtasDeadlockFree ms params binding Safe := by
  apply DlfSummary.allCtasDeadlockFree_of_conditions
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  obtain ⟨hObj, hOrd⟩ := h L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  exact SyncModel.conditions_of_perObject hObj hOrd

end PerObjectDlf

/-! ## 2. Unified `SyncModel.Before` Happens-Before Tracking for DRF -/

/-- Exact program-order comparison on `(syncPath, iters)` matching `HB.Lib.programBefore`:
at each nesting depth `d`, compare path place first; if inside the same loop place, compare
iteration `iters.lookup d`; if at the same iteration, descend into the loop body. -/
def programPosCmp : Nat → List Nat → List (Nat × Nat) → List Nat → List (Nat × Nat) → Ordering
  | _, [], _, [], _ => .eq
  | _, [], _, _ :: _, _ => .lt
  | _, _ :: _, _, [], _ => .gt
  | d, p₁ :: r₁, it₁, p₂ :: r₂, it₂ =>
    if p₁ < p₂ then .lt
    else if p₂ < p₁ then .gt
    else
      match r₁, r₂ with
      | [], [] => .eq
      | [], _ :: _ => .lt
      | _ :: _, [] => .gt
      | _ :: _, _ :: _ =>
        let k₁ := (it₁.lookup d).getD 0
        let k₂ := (it₂.lookup d).getD 0
        if k₁ < k₂ then .lt
        else if k₂ < k₁ then .gt
        else programPosCmp (d + 1) r₁ it₁ r₂ it₂

def ProgramPosLt (p₁ : List Nat) (it₁ : List (Nat × Nat)) (p₂ : List Nat) (it₂ : List (Nat × Nat)) : Prop :=
  programPosCmp 0 p₁ it₁ p₂ it₂ = .lt

def ProgramPosLe (p₁ : List Nat) (it₁ : List (Nat × Nat)) (p₂ : List Nat) (it₂ : List (Nat × Nat)) : Prop :=
  programPosCmp 0 p₁ it₁ p₂ it₂ = .lt ∨ programPosCmp 0 p₁ it₁ p₂ it₂ = .eq

/-- Strict program order between two accesses in the same thread (`HB.Lib.programBefore`). -/
def ProgramOrderLt (p₁ : List Nat) (ord₁ : Nat) (it₁ : List (Nat × Nat))
    (p₂ : List Nat) (ord₂ : Nat) (it₂ : List (Nat × Nat)) : Prop :=
  ProgramPosLt p₁ it₁ p₂ it₂ ∨ (programPosCmp 0 p₁ it₁ p₂ it₂ = .eq ∧ ord₁ < ord₂)

/-- Program-location tag carried by each evaluated synchronization action in `DlfSummary`. -/
structure SyncActTag where
  issuerTid : Nat
  path      : List Nat
  iters     : List (Nat × Nat)
  isCopy    : Bool := false
  releasing : Bool := true
  deriving BEq, Repr, Inhabited

/-- Whether a CTA-side `SyncOpSym` is cumulative releasing for memory causality (PTX ISA §8.9.1.1,
§9.7.15.2, §9.7.17.4): excludes non-releasing mbarriers, async issue ops (`tmaLoad`, `cpIssue`,
`wgIssue`), and non-`bar.warp.sync` warp collectives (tag `10` is `bar.warp.sync`). -/
def SyncOpSym.ctaReleasing : SyncOpSym → Bool
  | .mbarArrive _ _ _ rel | .mbarArriveDyn _ _ _ rel => rel
  | .tmaLoad .. | .tmaLoadAt .. | .tmaLoadDyn .. | .cpIssue .. | .wgIssue _ => false
  | .warpCollective kind _ => kind == 10
  | _ => true

namespace DlfSummary

/-- Assign sequential round numbers to symmetric acts while preserving each act's `SyncActTag`. -/
def numberRawActsTagged (raw : List (SyncActTag × SyncAct × ℤ × Bool)) :
    List (SyncActTag × SyncAct × ℤ) × List (Nat × Nat) :=
  raw.foldl (init := ([], [])) fun (acc, cnts) (tag, act, fixedNum, isSym) =>
    if !isSym then
      (acc ++ [(tag, act, fixedNum)], cnts)
    else
      match act with
      | .contrib o a =>
        let r := (cnts.lookup o).getD 0
        let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
        (acc ++ [(tag, .contrib o a, (r : ℤ)), (tag, .waitRound o, (r : ℤ))], cnts')
      | _ => (acc, cnts)

section EvalTagged
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Exact position-tagged counterpart of `DlfSummary.evalItems`, recording each action's
`(issuerTid, path, iters)` with zero semantic divergence (`evalItemsTagged_strip`). -/
def evalItemsTagged (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) :
    List (Nat × Nat) → List SyncItemSummary →
    List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))
  | _, [] => ([], [])
  | iters, item :: rest =>
    let (curActs, curCopies) :=
      match item with
      | .op site place guard op numTerm =>
        let envI := iterListEnv env iters
        if evalInt envI M₀ guard != some 1 then
          ([], [])
        else
          let tag : SyncActTag :=
            { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := op.ctaReleasing }
          let ctag : SyncActTag :=
            { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true, releasing := true }
          let nVal := (evalInt envI M₀ numTerm).getD 0
          let (rawA, rawC) : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ)) :=
            match op with
            | .barSync id _ =>
              ([(.contrib (barObjId id) 1, 0, true)], [])
            | .barArrive id _ =>
              ([(.contrib (barObjId id) 1, nVal, false)], [])
            | .mbarArrive b c _ _ =>
              let amt := ((evalInt envI M₀ c).getD 1).toNat
              ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
            | .mbarExpectTx _ _ => ([], [])
            | .mbarWaitParity b par =>
              let p := (((evalInt envI M₀ par).getD 0) % 2).toNat
              ([(.waitParity (mbarObjId b) p, nVal, false)], [])
            | .tmaLoad b bytesTerm =>
              let cidObj := copyObjId site
              let bytes := max 1 ((evalInt envI M₀ bytesTerm).getD 1).toNat
              ([(.contrib cidObj 1, 0, false)],
               [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
            | .wgIssue w =>
              ([(.contrib (wgObjId w nVal.toNat) 1, 0, false)], [])
            | .wgCommit _ => ([], [])
            | .wgWait w _ =>
              ([(.waitParity (wgObjId w nVal.toNat) 0, 0, false)], [])
            | .warpCollective _ _ => ([], [])
            | .barSyncAt id _ =>
              ([(.contrib (barObjId id) 1, nVal, false), (.waitRound (barObjId id), nVal, false)], [])
            | .cpIssue slotTerm grpTerm =>
              let sl := ((evalInt envI M₀ slotTerm).getD 0).toNat
              let gr := ((evalInt envI M₀ grpTerm).getD 0).toNat
              let issueObj := copyObjId (2 * sl)
              let grpObj := copyObjId (2 * gr + 1)
              ([(.contrib issueObj 1, 0, false)],
               [[(.waitParity issueObj 0, 0), (.contrib grpObj 1, 0)]])
            | .cpWait grpTerm =>
              let gr := ((evalInt envI M₀ grpTerm).getD 0).toNat
              ([(.waitParity (copyObjId (2 * gr + 1)) 0, 0, false)], [])
            | .tmaLoadAt b slotTerm bytesTerm =>
              let sl := ((evalInt envI M₀ slotTerm).getD 0).toNat
              let cidObj := copyObjId (2 * sl)
              let bytes := max 1 ((evalInt envI M₀ bytesTerm).getD 1).toNat
              ([(.contrib cidObj 1, 0, false)],
               [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
            | .mbarArriveDyn mTerm c _ _ =>
              let b := ((evalInt envI M₀ mTerm).getD 0).toNat
              let amt := ((evalInt envI M₀ c).getD 1).toNat
              ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
            | .mbarWaitParityDyn mTerm par =>
              let b := ((evalInt envI M₀ mTerm).getD 0).toNat
              let p := (((evalInt envI M₀ par).getD 0) % 2).toNat
              ([(.waitParity (mbarObjId b) p, nVal, false)], [])
            | .tmaLoadDyn mTerm slotTerm bytesTerm =>
              let b := ((evalInt envI M₀ mTerm).getD 0).toNat
              let sl := ((evalInt envI M₀ slotTerm).getD 0).toNat
              let cidObj := copyObjId (2 * sl)
              let bytes := max 1 ((evalInt envI M₀ bytesTerm).getD 1).toNat
              ([(.contrib cidObj 1, 0, false)],
               [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
            | .barSyncNum id _ =>
              ([(.contrib (barObjId id) 1, nVal, false), (.waitRound (barObjId id), nVal, false)], [])
            | .warpSyncNum _ _ => ([], [])
          (rawA.map (fun x => (tag, x)), rawC.map (fun cp => cp.map fun x => (ctag, x)))
      | .loop depth _ place guard trips _ body =>
        let envI := iterListEnv env iters
        if evalInt envI M₀ guard != some 1 then
          ([], [])
        else
          let nTrips := ((evalInt envI M₀ trips).getD 0).toNat
          (List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
            let (bA, bC) := evalItemsTagged t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)
    let (restActs, restCopies) := evalItemsTagged t env M₀ pathPfx iters rest
    (curActs ++ restActs, curCopies ++ restCopies)

/-- Parameterized counterpart of `evalItemsOpt` with exact position tags (`evalItemsTaggedOpt_strip`). -/
def evalItemsTaggedOpt (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) :
    List (Nat × Nat) → List SyncItemSummary →
    List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))
  | _, [] => ([], [])
  | iters, item :: rest =>
    let (curActs, curCopies) :=
      match item with
      | .op site place guard op numTerm =>
        let envI := iterListEnv env iters
        if evalInt envI M₀ guard != some 1 then
          ([], [])
        else
          let tag : SyncActTag :=
            { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := op.ctaReleasing }
          let ctag : SyncActTag :=
            { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true, releasing := true }
          let nVal := (evalInt envI M₀ numTerm).getD 0
          let (rawA, rawC) : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ)) :=
            match op with
            | .barSync id _ =>
              ([(.contrib (barObjId id) 1, 0, true)], [])
            | .barArrive id _ =>
              ([(.contrib (barObjId id) 1, nVal, false)], [])
            | .mbarArrive b c _ _ =>
              let amt := ((evalInt envI M₀ c).getD 1).toNat
              ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
            | .mbarExpectTx _ _ => ([], [])
            | .mbarWaitParity b par =>
              let p := (((evalInt envI M₀ par).getD 0) % 2).toNat
              ([(.waitParity (mbarObjId b) p, nVal, false)], [])
            | .tmaLoad b bytesTerm =>
              let cidObj := copyObjId site
              let bytes := max 1 ((evalInt envI M₀ bytesTerm).getD 1).toNat
              ([(.contrib cidObj 1, 0, false)],
               [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
            | .wgIssue w =>
              ([(.contrib (wgObjId w nVal.toNat) 1, 0, false)], [])
            | .wgCommit _ => ([], [])
            | .wgWait w _ =>
              ([(.waitParity (wgObjId w nVal.toNat) 0, 0, false)], [])
            | .warpCollective _ _ => ([], [])
            | .barSyncAt id _ =>
              ([(.contrib (barObjId id) 1, nVal, false), (.waitRound (barObjId id), nVal, false)], [])
            | .cpIssue slotTerm grpTerm =>
              let sl := ((evalInt envI M₀ slotTerm).getD 0).toNat
              let gr := ((evalInt envI M₀ grpTerm).getD 0).toNat
              let issueObj := copyObjId (2 * sl)
              let grpObj := copyObjId (2 * gr + 1)
              ([(.contrib issueObj 1, 0, false)],
               [[(.waitParity issueObj 0, 0), (.contrib grpObj 1, 0)]])
            | .cpWait grpTerm =>
              let gr := ((evalInt envI M₀ grpTerm).getD 0).toNat
              ([(.waitParity (copyObjId (2 * gr + 1)) 0, 0, false)], [])
            | .tmaLoadAt b slotTerm bytesTerm =>
              let sl := ((evalInt envI M₀ slotTerm).getD 0).toNat
              let cidObj := copyObjId (2 * sl)
              let bytes := max 1 ((evalInt envI M₀ bytesTerm).getD 1).toNat
              ([(.contrib cidObj 1, 0, false)],
               [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
            | .mbarArriveDyn mTerm c _ _ =>
              let b := ((evalInt envI M₀ mTerm).getD 0).toNat
              let amt := ((evalInt envI M₀ c).getD 1).toNat
              ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
            | .mbarWaitParityDyn mTerm par =>
              let b := ((evalInt envI M₀ mTerm).getD 0).toNat
              let p := (((evalInt envI M₀ par).getD 0) % 2).toNat
              ([(.waitParity (mbarObjId b) p, nVal, false)], [])
            | .tmaLoadDyn mTerm slotTerm bytesTerm =>
              let b := ((evalInt envI M₀ mTerm).getD 0).toNat
              let sl := ((evalInt envI M₀ slotTerm).getD 0).toNat
              let cidObj := copyObjId (2 * sl)
              let bytes := max 1 ((evalInt envI M₀ bytesTerm).getD 1).toNat
              ([(.contrib cidObj 1, 0, false)],
               [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
            | .barSyncNum id _ =>
              ([(.contrib (barObjId id) 1, nVal, false), (.waitRound (barObjId id), nVal, false)], [])
            | .warpSyncNum objIdx _ =>
              match warpTid? with
              | some tid =>
                let o := warpObjId (tid / 32) objIdx
                ([(.contrib o 1, nVal, false), (.waitRound o, nVal, false)], [])
              | none => ([], [])
          (rawA.map (fun x => (tag, x)), rawC.map (fun cp => cp.map fun x => (ctag, x)))
      | .loop depth _ place guard trips _ body =>
        let envI := iterListEnv env iters
        if evalInt envI M₀ guard != some 1 then
          ([], [])
        else
          let nTrips := ((evalInt envI M₀ trips).getD 0).toNat
          (List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
            let (bA, bC) := evalItemsTaggedOpt warpTid? t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)
    let (restActs, restCopies) := evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters rest
    (curActs ++ restActs, curCopies ++ restCopies)

/-- Extended `evalItemsTagged` using `evalIntExt folds hasRed` for summaries with `Fn2.carried` or
`Fn3.reduce .iadd`. -/
def evalItemsTaggedExt (folds : List CarriedFoldSpec) (hasRed : Bool)
    (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (pathPfx : List Nat) :
    List (Nat × Nat) → List SyncItemSummary →
    List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))
  | _, [] => ([], [])
  | iters, item :: rest =>
    let ev := evalIntExt folds hasRed
    let (curActs, curCopies) :=
      match item with
      | .op site place guard op numTerm =>
        let envI := iterListEnv env iters
        if ev envI M₀ guard != some 1 then
          ([], [])
        else
          let nVal := (ev envI M₀ numTerm).getD 0
          let tag : SyncActTag :=
            { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := op.ctaReleasing }
          let ctag : SyncActTag :=
            { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true, releasing := true }
          let (rawA, rawC) : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ)) :=
            match op with
            | .barSync id _ =>
              ([(.contrib (barObjId id) 1, 0, true)], [])
            | .barArrive id _ =>
              ([(.contrib (barObjId id) 1, nVal, false)], [])
            | .mbarArrive b c _ _ =>
              let amt := ((ev envI M₀ c).getD 1).toNat
              ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
            | .mbarExpectTx _ _ => ([], [])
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
            | .wgCommit _ => ([], [])
            | .wgWait w _ =>
              ([(.waitParity (wgObjId w nVal.toNat) 0, 0, false)], [])
            | .warpCollective _ _ => ([], [])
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
            | .warpSyncNum _ _ => ([], [])
          (rawA.map (fun x => (tag, x)), rawC.map (fun cp => cp.map fun x => (ctag, x)))
      | .loop depth _ place guard trips _ body =>
        let envI := iterListEnv env iters
        if ev envI M₀ guard != some 1 then
          ([], [])
        else
          let nTrips := ((ev envI M₀ trips).getD 0).toNat
          (List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
            let (bA, bC) := evalItemsTaggedExt folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)
    let (restActs, restCopies) := evalItemsTaggedExt folds hasRed t env M₀ pathPfx iters rest
    (curActs ++ restActs, curCopies ++ restCopies)

/-- Position-tagged version of `allEvaluatedThreads`. -/
def allEvaluatedThreadsTagged (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal) :
    Array (List (SyncActTag × SyncAct × ℤ)) :=
  if S.dynamicCopyWg then
    (S.allEvaluatedThreads L cid M₀ cuts).map fun xs =>
      xs.map fun p => ({ issuerTid := 0, path := [], iters := [], isCopy := true, releasing := false }, p)
  else
    let perTid := (List.range S.ntid).map fun t =>
      match S.groups.find? (fun g => g.threads.contains t) with
      | none => (([], []), [])
      | some g =>
        let (raw, copies) :=
          if S.usesExtEval then
            evalItemsTaggedExt S.carriedFolds S.hasIntReduce t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
          else if S.explicitWarpSync then
            evalItemsTaggedOpt (some t) t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
          else
            evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
        (numberRawActsTagged raw, copies)
    let ctaActs := perTid.map (·.1.1)
    let copyActs := perTid.flatMap (·.2)
    (ctaActs ++ copyActs).toArray

/-- The program-location tag of synchronization event `e` in `S.syncModel L cid M₀ cuts`. -/
def eventTag? (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (e : SyncEv (S.numSyncThreads L cid M₀ cuts)) : Option SyncActTag :=
  ((S.allEvaluatedThreadsTagged L cid M₀ cuts)[e.1.1]?.bind (·[e.2]?)).map (·.1)

/-- Check whether `items` contains a copy-thread-spawning async op (`cpIssue`, `tmaLoad`, `tmaLoadAt`,
`tmaLoadDyn`) at the given `path`. Such accesses complete via their spawned copy thread (`isCopy = true`),
never via a CTA-thread shortcut at `donePath` (which may lie inside a skipped loop or after the wait).
Structurally recursive on `path` so Lean compiles it without `WellFounded.fix` (`decide +kernel`-reducible). -/
def syncItemsHasCopyOpAt : List Nat → List SyncItemSummary → Bool
  | [], _ => false
  | [p'], items =>
    items.any fun
      | .op _ p _ op _ =>
        match op with
        | .cpIssue _ _ | .tmaLoad _ _ | .tmaLoadAt _ _ _ | .tmaLoadDyn _ _ _ => p == p'
        | _ => false
      | _ => false
  | p' :: p'' :: rest, items =>
    items.any fun
      | .loop _ _ p _ _ _ body => p == p' && syncItemsHasCopyOpAt (p'' :: rest) body
      | _ => false

/-- True iff group `grpIdx` has a copy-thread-spawning async op at `path`. -/
def hasCopyOpAt (S : DlfSummary) (grpIdx : Nat) (path : List Nat) : Bool :=
  match S.groups[grpIdx]? with
  | some g => syncItemsHasCopyOpAt path g.items
  | none => false

mutual
/-- True iff `item` contains any copy-thread-spawning async op (`cpIssue` / `tmaLoad*`). -/
def syncItemHasCopyOp : SyncItemSummary → Bool
  | .op _ _ _ op _ =>
    match op with
    | .cpIssue _ _ | .tmaLoad _ _ | .tmaLoadAt _ _ _ | .tmaLoadDyn _ _ _ => true
    | _ => false
  | .loop _ _ _ _ _ _ body => syncItemsHasCopyOp body

/-- True iff `items` contains any copy-thread-spawning async op at any path. -/
def syncItemsHasCopyOp : List SyncItemSummary → Bool
  | [] => false
  | it :: rest => syncItemHasCopyOp it || syncItemsHasCopyOp rest
end

private theorem syncItemsHasCopyOp_false_imp :
    ∀ (path : List Nat) (items : List SyncItemSummary),
      syncItemsHasCopyOp items = false → syncItemsHasCopyOpAt path items = false
  | [], _, _ => rfl
  | [_], [], _ => rfl
  | [p'], it :: rest, h => by
    unfold syncItemsHasCopyOp at h
    simp only [Bool.or_eq_false_iff] at h
    unfold syncItemsHasCopyOpAt
    simp only [List.any_cons, Bool.or_eq_false_iff]
    refine ⟨?_, syncItemsHasCopyOp_false_imp [p'] rest h.2⟩
    cases it with
    | loop _ _ _ _ _ _ _ => rfl
    | op _ _ _ op _ =>
      cases op <;> simp [syncItemHasCopyOp] at h ⊢
  | p' :: p'' :: restP, [], _ => rfl
  | p' :: p'' :: restP, it :: rest, h => by
    unfold syncItemsHasCopyOp at h
    simp only [Bool.or_eq_false_iff] at h
    unfold syncItemsHasCopyOpAt
    simp only [List.any_cons, Bool.or_eq_false_iff]
    refine ⟨?_, syncItemsHasCopyOp_false_imp (p' :: p'' :: restP) rest h.2⟩
    cases it with
    | op _ _ _ _ _ => rfl
    | loop _ _ _ _ _ _ body =>
      simp only [syncItemHasCopyOp] at h
      dsimp only
      rw [syncItemsHasCopyOp_false_imp (p'' :: restP) body h.1, Bool.and_false]

/-- True iff group `grpIdx` contains any copy-thread-spawning async op at any path. -/
def hasCopyOpInGroup (S : DlfSummary) (grpIdx : Nat) : Bool :=
  match S.groups[grpIdx]? with
  | some g => syncItemsHasCopyOp g.items
  | none => false

theorem hasCopyOpAt_false_of_hasCopyOpInGroup {S : DlfSummary} {grpIdx : Nat}
    (h : S.hasCopyOpInGroup grpIdx = false) (path : List Nat) :
    S.hasCopyOpAt grpIdx path = false := by
  unfold hasCopyOpInGroup at h
  unfold hasCopyOpAt
  cases hg : S.groups[grpIdx]? with
  | none => rfl
  | some g =>
    rw [hg] at h
    exact syncItemsHasCopyOp_false_imp path g.items h

/-- Shift outer loop iteration `0` (if present) by `delta` when mapping an async access's
issue iteration to its `donePath` wait iteration. -/
def shiftDoneIters (delta : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (d, k) :: rest => (if d == 0 then (d, k + delta) else (d, k)) :: shiftDoneIters delta rest

/-- Synchronization event `c` occurs at or after access `a`'s completion at `(t, iters)`.
For synchronous accesses (`a.engine = false`), `c` is an event of CTA thread `t` at a program
position `≥ (a.syncPath, iters)`. For async engine accesses (`a.engine = true`, e.g. `cp.async`,
TMA, `wgmma`), `c` is either the spawned copy thread's completion action emitted at `(t, a.syncPath, iters)`
or — exclusively for non-copy-thread engine ops (`wgmma` / `tmaStore`, where `hasCopyOpAt = false`) —
a CTA event of thread `t` at or after `(a.donePath, shiftDoneIters a.doneDelta iters)`. -/
def EvAtOrAfterDone (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (a : SharedAccessSummary) (t : Nat) (iters : List (Nat × Nat))
    (c : SyncEv (S.numSyncThreads L cid M₀ cuts)) : Prop :=
  (∃ tag, S.eventTag? L cid M₀ cuts c = some tag ∧
    tag.issuerTid = t ∧
    if a.engine then
      (tag.isCopy = true ∧ tag.path = a.syncPath ∧ tag.iters = iters) ∨
      (a.donePath ≠ [] ∧ S.hasCopyOpAt a.group a.syncPath = false ∧ tag.isCopy = false ∧
        ProgramPosLe a.donePath (shiftDoneIters a.doneDelta iters) tag.path tag.iters)
    else
      (tag.isCopy = false ∧ tag.releasing = true ∧ ProgramPosLe a.syncPath iters tag.path tag.iters)) ∨
  -- PTX ISA §9.7.14.5 (`wgmma.wait_group`, cf. `HB/AccessDone.lean:35`): a warpgroup's `wgmma`
  -- SMEM reads are complete once any thread of that warpgroup completes `wgmma.wait_group` on
  -- the same warpgroup completion object (`o % 5 = 3`) and round as thread `t`'s `donePath` wait.
  (a.engine = true ∧ a.donePath ≠ [] ∧ S.hasCopyOpAt a.group a.syncPath = false ∧
    ∃ (c₀ : SyncEv (S.numSyncThreads L cid M₀ cuts)) (tag₀ tag : SyncActTag) (o : Nat),
      S.eventTag? L cid M₀ cuts c₀ = some tag₀ ∧
      tag₀.issuerTid = t ∧ tag₀.isCopy = false ∧
      tag₀.path = a.donePath ∧ tag₀.iters = shiftDoneIters a.doneDelta iters ∧
      o % 5 = 3 ∧
      (S.syncModel L cid M₀ cuts).act c₀.1 c₀.2 = some (.waitParity o 0) ∧
      S.eventTag? L cid M₀ cuts c = some tag ∧ tag.isCopy = false ∧
      (S.syncModel L cid M₀ cuts).act c.1 c.2 = some (.waitParity o 0) ∧
      (S.syncPlan L cid M₀ cuts).num c = (S.syncPlan L cid M₀ cuts).num c₀) ∨
  -- PTX ISA §9.7.14.5/6 & §9.7.16.10: 2D nested-loop copy-thread completion (`tmaLoad` at `syncPath`,
  -- or `tcgen05.commit` async copy completion at `donePath` when `syncPath` has no copy op)
  -- and warpgroup `wgmma` in-order completion (`wgIssue → wgWait`, `wgObjId w r`).
  (a.engine = true ∧
    ((∃ tag, S.eventTag? L cid M₀ cuts c = some tag ∧ tag.issuerTid = t ∧
        tag.isCopy = true ∧
        (tag.path = a.syncPath ∨
         (a.donePath ≠ [] ∧ S.hasCopyOpAt a.group a.syncPath = false ∧ tag.path = a.donePath)) ∧
        ∀ d, tag.iters.lookup d = iters.lookup d) ∨
     (S.hasCopyOpAt a.group a.syncPath = false ∧
      ∃ tag, S.eventTag? L cid M₀ cuts c = some tag ∧ tag.isCopy = false ∧
        ∃ (e_iss e_wait : SyncEv (S.numSyncThreads L cid M₀ cuts))
          (tag_iss tag_wait : SyncActTag) (w r r' : Nat),
          S.eventTag? L cid M₀ cuts e_iss = some tag_iss ∧
          tag_iss.issuerTid = t ∧ tag_iss.isCopy = false ∧
          ProgramPosLe a.syncPath iters tag_iss.path tag_iss.iters ∧
          (S.syncModel L cid M₀ cuts).act e_iss.1 e_iss.2 = some (.contrib (wgObjId w r) 1) ∧
          S.eventTag? L cid M₀ cuts e_wait = some tag_wait ∧
          tag_wait.isCopy = false ∧
          (S.syncModel L cid M₀ cuts).act e_wait.1 e_wait.2 = some (.waitParity (wgObjId w r') 0) ∧
          r ≤ r' ∧
          (S.syncModel L cid M₀ cuts).Before (S.syncPlan L cid M₀ cuts) e_iss e_wait ∧
          e_wait.1 = c.1 ∧ e_wait.2 ≤ c.2)))

/-- Synchronization event `w` occurs in CTA thread `t` strictly before access `a` starts at
`(a.syncPath, iters)`. -/
def EvAtOrBeforeStart (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (a : SharedAccessSummary) (t : Nat) (iters : List (Nat × Nat))
    (w : SyncEv (S.numSyncThreads L cid M₀ cuts)) : Prop :=
  ∃ tag, S.eventTag? L cid M₀ cuts w = some tag ∧
    tag.issuerTid = t ∧ tag.isCopy = false ∧
    ProgramPosLt tag.path tag.iters a.syncPath iters

/-! ### Exact equivalence between tagged and untagged synchronization evaluation -/

private theorem numberRawActsTagged_foldl_strip
    (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (accT : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)) :
    let rT := raw.foldl (init := (accT, cnts)) fun (acc, cnts) (tag, act, fixedNum, isSym) =>
      if !isSym then (acc ++ [(tag, act, fixedNum)], cnts)
      else match act with
        | .contrib o a =>
          let r := (cnts.lookup o).getD 0
          let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
          (acc ++ [(tag, .contrib o a, (r : ℤ)), (tag, .waitRound o, (r : ℤ))], cnts')
        | _ => (acc, cnts)
    let rU := (raw.map (·.2)).foldl (init := (accT.map (·.2), cnts)) fun (acc, cnts) (act, fixedNum, isSym) =>
      if !isSym then (acc ++ [(act, fixedNum)], cnts)
      else match act with
        | .contrib o a =>
          let r := (cnts.lookup o).getD 0
          let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
          (acc ++ [(.contrib o a, (r : ℤ)), (.waitRound o, (r : ℤ))], cnts')
        | _ => (acc, cnts)
    rT.1.map (·.2) = rU.1 ∧ rT.2 = rU.2 := by
  induction raw generalizing accT cnts with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨tag, act, fixedNum, isSym⟩
    simp only [List.map_cons, List.foldl_cons]
    by_cases hsym : !isSym
    · simp only [hsym, ↓reduceIte]
      have h1 := ih (accT ++ [(tag, act, fixedNum)]) cnts
      simpa [List.map_append] using h1
    · simp only [hsym, Bool.false_eq_true, ↓reduceIte]
      cases act with
      | contrib o a =>
        have h1 := ih (accT ++ [(tag, .contrib o a, ((cnts.lookup o).getD 0 : ℤ)),
                                (tag, .waitRound o, ((cnts.lookup o).getD 0 : ℤ))])
                      ((o, (cnts.lookup o).getD 0 + 1) :: cnts.filter (·.1 != o))
        simpa [List.map_append] using h1
      | waitParity o p => exact ih accT cnts
      | waitRound o => exact ih accT cnts

theorem numberRawActsTagged_strip (raw : List (SyncActTag × SyncAct × ℤ × Bool)) :
    (numberRawActsTagged raw).1.map (·.2) = (numberRawActs (raw.map (·.2))).1 ∧
    (numberRawActsTagged raw).2 = (numberRawActs (raw.map (·.2))).2 :=
  numberRawActsTagged_foldl_strip raw [] []

private theorem evalItemsTagged_loop_foldl_strip
    (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (depth : Nat) (iters : List (Nat × Nat)) (body : List SyncItemSummary)
    (ks : List Nat)
    (aT : List (SyncActTag × SyncAct × ℤ × Bool)) (cT : List (List (SyncActTag × SyncAct × ℤ)))
    (hbody : ∀ k,
      (evalItemsTagged t env M₀ pathPfx ((depth, k) :: iters) body).1.map (·.2) =
        (evalItems env M₀ ((depth, k) :: iters) body).1 ∧
      (evalItemsTagged t env M₀ pathPfx ((depth, k) :: iters) body).2.map (fun cp => cp.map (·.2)) =
        (evalItems env M₀ ((depth, k) :: iters) body).2) :
    let rT := ks.foldl (init := (aT, cT)) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItemsTagged t env M₀ pathPfx ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    let rU := ks.foldl (init := (aT.map (·.2), cT.map (fun cp => cp.map (·.2)))) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItems env M₀ ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    rT.1.map (·.2) = rU.1 ∧ rT.2.map (fun cp => cp.map (·.2)) = rU.2 := by
  induction ks generalizing aT cT with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hb1, hb2⟩ := hbody k
    have hstep := ih (aT ++ (evalItemsTagged t env M₀ pathPfx ((depth, k) :: iters) body).1)
                     (cT ++ (evalItemsTagged t env M₀ pathPfx ((depth, k) :: iters) body).2)
    simpa [List.map_append, hb1, hb2] using hstep

theorem evalItemsTagged_strip (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    (evalItemsTagged t env M₀ pathPfx iters items).1.map (·.2) = (evalItems env M₀ iters items).1 ∧
    (evalItemsTagged t env M₀ pathPfx iters items).2.map (fun cp => cp.map (·.2)) =
      (evalItems env M₀ iters items).2 := by
  match items with
  | [] => simp [evalItemsTagged, evalItems]
  | item :: rest =>
    have hrest := evalItemsTagged_strip t env M₀ pathPfx iters rest
    cases item with
    | op site place guard op numTerm =>
      simp only [evalItemsTagged, evalItems]
      split
      · simpa [List.map_append] using hrest
      · cases op <;> simp [hrest.1, hrest.2]
    | loop depth site place guard trips tripsHold body =>
      simp only [evalItemsTagged, evalItems]
      split
      · simpa [List.map_append] using hrest
      · have hbody : ∀ k,
            (evalItemsTagged t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body).1.map (·.2) =
              (evalItems env M₀ ((depth, k) :: iters) body).1 ∧
            (evalItemsTagged t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body).2.map (fun cp => cp.map (·.2)) =
              (evalItems env M₀ ((depth, k) :: iters) body).2 :=
          fun k => evalItemsTagged_strip t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
        have hfold := evalItemsTagged_loop_foldl_strip t env M₀ (pathPfx ++ [place]) depth iters body
          (List.range ((evalInt (iterListEnv env iters) M₀ trips).getD 0).toNat) [] [] hbody
        simpa [List.map_append, hrest.1, hrest.2] using hfold

theorem evalItemsTaggedOpt_none (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    evalItemsTaggedOpt none t env M₀ pathPfx iters items =
      evalItemsTagged t env M₀ pathPfx iters items := by
  match items with
  | [] => simp [evalItemsTaggedOpt, evalItemsTagged]
  | item :: rest =>
    have hrest := evalItemsTaggedOpt_none t env M₀ pathPfx iters rest
    cases item with
    | op site place guard op numTerm =>
      simp only [evalItemsTaggedOpt, evalItemsTagged, hrest]
    | loop depth site place guard trips th body =>
      simp only [evalItemsTaggedOpt, evalItemsTagged, hrest]
      have hfn : (fun (p : List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))) (k : Nat) =>
            let (bA, bC) := evalItemsTaggedOpt none t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
            (p.1 ++ bA, p.2 ++ bC)) =
          (fun (p : List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))) (k : Nat) =>
            let (bA, bC) := evalItemsTagged t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
            (p.1 ++ bA, p.2 ++ bC)) := by
        funext p k; rw [evalItemsTaggedOpt_none t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body]
      rw [hfn]

private theorem evalItemsTaggedOpt_loop_foldl_strip
    (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (depth : Nat) (iters : List (Nat × Nat)) (body : List SyncItemSummary)
    (ks : List Nat)
    (aT : List (SyncActTag × SyncAct × ℤ × Bool)) (cT : List (List (SyncActTag × SyncAct × ℤ)))
    (hbody : ∀ k,
      (evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, k) :: iters) body).1.map (·.2) =
        (evalItemsOpt warpTid? env M₀ ((depth, k) :: iters) body).1 ∧
      (evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, k) :: iters) body).2.map (fun cp => cp.map (·.2)) =
        (evalItemsOpt warpTid? env M₀ ((depth, k) :: iters) body).2) :
    let resT := ks.foldl (init := (aT, cT)) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    let resU := ks.foldl (init := (aT.map (·.2), cT.map (fun cp => cp.map (·.2)))) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItemsOpt warpTid? env M₀ ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    resT.1.map (·.2) = resU.1 ∧ resT.2.map (fun cp => cp.map (·.2)) = resU.2 := by
  induction ks generalizing aT cT with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons]
    obtain ⟨hb1, hb2⟩ := hbody k
    have hstep := ih (aT ++ (evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, k) :: iters) body).1)
                     (cT ++ (evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, k) :: iters) body).2)
    simpa [List.map_append, hb1, hb2] using hstep

theorem evalItemsTaggedOpt_strip (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    (evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters items).1.map (·.2) = (evalItemsOpt warpTid? env M₀ iters items).1 ∧
    (evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters items).2.map (fun cp => cp.map (·.2)) =
      (evalItemsOpt warpTid? env M₀ iters items).2 := by
  match items with
  | [] => simp [evalItemsTaggedOpt, evalItemsOpt]
  | item :: rest =>
    have hrest := evalItemsTaggedOpt_strip warpTid? t env M₀ pathPfx iters rest
    cases item with
    | op site place guard op numTerm =>
      simp only [evalItemsTaggedOpt, evalItemsOpt]
      split
      · simpa [List.map_append] using hrest
      · cases op <;> try (simp [hrest.1, hrest.2]; done)
        cases warpTid? <;> simp [hrest.1, hrest.2]
    | loop depth site place guard trips tripsHold body =>
      simp only [evalItemsTaggedOpt, evalItemsOpt]
      split
      · simpa [List.map_append] using hrest
      · have hbody : ∀ k,
            (evalItemsTaggedOpt warpTid? t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body).1.map (·.2) =
              (evalItemsOpt warpTid? env M₀ ((depth, k) :: iters) body).1 ∧
            (evalItemsTaggedOpt warpTid? t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body).2.map (fun cp => cp.map (·.2)) =
              (evalItemsOpt warpTid? env M₀ ((depth, k) :: iters) body).2 :=
          fun k => evalItemsTaggedOpt_strip warpTid? t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
        have hfold := evalItemsTaggedOpt_loop_foldl_strip warpTid? t env M₀ (pathPfx ++ [place]) depth iters body
          (List.range ((evalInt (iterListEnv env iters) M₀ trips).getD 0).toNat) [] [] hbody
        simpa [List.map_append, hrest.1, hrest.2] using hfold

private theorem evalItemsTaggedExt_loop_foldl_strip
    (folds : List CarriedFoldSpec) (hasRed : Bool)
    (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (depth : Nat) (iters : List (Nat × Nat)) (body : List SyncItemSummary)
    (ks : List Nat)
    (aT : List (SyncActTag × SyncAct × ℤ × Bool)) (cT : List (List (SyncActTag × SyncAct × ℤ)))
    (hbody : ∀ k,
      (evalItemsTaggedExt folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body).1.map (·.2) =
        (evalItemsExt folds hasRed env M₀ ((depth, k) :: iters) body).1 ∧
      (evalItemsTaggedExt folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body).2.map (fun cp => cp.map (·.2)) =
        (evalItemsExt folds hasRed env M₀ ((depth, k) :: iters) body).2) :
    let rT := ks.foldl (init := (aT, cT)) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItemsTaggedExt folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    let rU := ks.foldl (init := (aT.map (·.2), cT.map (fun cp => cp.map (·.2)))) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItemsExt folds hasRed env M₀ ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    rT.1.map (·.2) = rU.1 ∧ rT.2.map (fun cp => cp.map (·.2)) = rU.2 := by
  induction ks generalizing aT cT with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hb1, hb2⟩ := hbody k
    have hstep := ih (aT ++ (evalItemsTaggedExt folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body).1)
                     (cT ++ (evalItemsTaggedExt folds hasRed t env M₀ pathPfx ((depth, k) :: iters) body).2)
    simpa [List.map_append, hb1, hb2] using hstep

theorem evalItemsTaggedExt_strip (folds : List CarriedFoldSpec) (hasRed : Bool)
    (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    (evalItemsTaggedExt folds hasRed t env M₀ pathPfx iters items).1.map (·.2) =
      (evalItemsExt folds hasRed env M₀ iters items).1 ∧
    (evalItemsTaggedExt folds hasRed t env M₀ pathPfx iters items).2.map (fun cp => cp.map (·.2)) =
      (evalItemsExt folds hasRed env M₀ iters items).2 := by
  match items with
  | [] => simp [evalItemsTaggedExt, evalItemsExt]
  | item :: rest =>
    have hrest := evalItemsTaggedExt_strip folds hasRed t env M₀ pathPfx iters rest
    cases item with
    | op site place guard op numTerm =>
      simp only [evalItemsTaggedExt, evalItemsExt]
      split
      · simpa [List.map_append] using hrest
      · cases op <;> simp [hrest.1, hrest.2]
    | loop depth site place guard trips tripsHold body =>
      simp only [evalItemsTaggedExt, evalItemsExt]
      split
      · simpa [List.map_append] using hrest
      · have hbody : ∀ k,
            (evalItemsTaggedExt folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body).1.map (·.2) =
              (evalItemsExt folds hasRed env M₀ ((depth, k) :: iters) body).1 ∧
            (evalItemsTaggedExt folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body).2.map (fun cp => cp.map (·.2)) =
              (evalItemsExt folds hasRed env M₀ ((depth, k) :: iters) body).2 :=
          fun k => evalItemsTaggedExt_strip folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
        have hfold := evalItemsTaggedExt_loop_foldl_strip folds hasRed t env M₀ (pathPfx ++ [place]) depth iters body
          (List.range ((evalIntExt folds hasRed (iterListEnv env iters) M₀ trips).getD 0).toNat) [] [] hbody
        simpa [List.map_append, hrest.1, hrest.2] using hfold

theorem allEvaluatedThreadsTagged_strip (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal) :
    (S.allEvaluatedThreadsTagged L cid M₀ cuts).map (fun xs => xs.map (·.2)) =
      S.allEvaluatedThreads L cid M₀ cuts := by
  unfold allEvaluatedThreadsTagged
  by_cases hdyn : S.dynamicCopyWg = true
  · simp [hdyn, Array.map_map, List.map_map, Function.comp_def]
  · have hdynF : S.dynamicCopyWg = false := Bool.eq_false_iff.mpr hdyn
    simp only [hdynF, Bool.false_eq_true, ↓reduceIte]
    unfold allEvaluatedThreads evalCtaThread
    simp only [hdynF, Bool.false_eq_true, ↓reduceIte]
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
        by_cases hext : S.usesExtEval = true
        · simp only [hext, ↓reduceIte]
          have h1 := (evalItemsTaggedExt_strip S.carriedFolds S.hasIntReduce t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).1
          have h2 := (numberRawActsTagged_strip (evalItemsTaggedExt S.carriedFolds S.hasIntReduce t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).1).1
          simpa [h1] using h2
        · simp only [hext, ↓reduceIte]
          by_cases hw : S.explicitWarpSync = true
          · simp only [hw, ↓reduceIte]
            have h1 := (evalItemsTaggedOpt_strip (some t) t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).1
            have h2 := (numberRawActsTagged_strip (evalItemsTaggedOpt (some t) t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).1).1
            simpa [h1] using h2
          · simp only [hw, ↓reduceIte]
            have h1 := (evalItemsTagged_strip t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).1
            have h2 := (numberRawActsTagged_strip (evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).1).1
            simpa [h1] using h2
    · simp only [List.flatMap_map]
      apply List.flatMap_congr
      intro t _
      cases S.groups.find? (fun g => g.threads.contains t) with
      | none => rfl
      | some g =>
        by_cases hext : S.usesExtEval = true
        · simp only [hext, ↓reduceIte]
          exact (evalItemsTaggedExt_strip S.carriedFolds S.hasIntReduce t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).2
        · simp only [hext, ↓reduceIte]
          by_cases hw : S.explicitWarpSync = true
          · simp only [hw, ↓reduceIte]
            exact (evalItemsTaggedOpt_strip (some t) t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).2
          · simp only [hw, ↓reduceIte]
            exact (evalItemsTagged_strip t (cutThreadEnv cuts L cid t) M₀ [] [] g.items).2

/-- Extracting a concrete `SyncEv` with its exact `eventTag?`, `syncModel.act`, and `syncPlan.num`
directly from `allEvaluatedThreadsTagged`. -/
theorem eventTag?_act_num (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    {tid idx : Nat} {xs : List (SyncActTag × SyncAct × ℤ)} {tag : SyncActTag} {act : SyncAct} {n : ℤ}
    (ht : (S.allEvaluatedThreadsTagged L cid M₀ cuts)[tid]? = some xs)
    (hi : xs[idx]? = some (tag, act, n)) :
    ∃ (htLt : tid < S.numSyncThreads L cid M₀ cuts),
      let e : SyncEv (S.numSyncThreads L cid M₀ cuts) := (⟨tid, htLt⟩, idx)
      S.eventTag? L cid M₀ cuts e = some tag ∧
      (S.syncModel L cid M₀ cuts).act e.1 e.2 = some act ∧
      (S.syncPlan L cid M₀ cuts).num e = n := by
  have hstrip := allEvaluatedThreadsTagged_strip S L cid M₀ cuts
  have hsize : (S.allEvaluatedThreadsTagged L cid M₀ cuts).size = S.numSyncThreads L cid M₀ cuts := by
    unfold numSyncThreads
    rw [← hstrip, Array.size_map]
  have htLt : tid < S.numSyncThreads L cid M₀ cuts := by
    rw [← hsize]
    exact (Array.getElem?_eq_some_iff.mp ht).1
  refine ⟨htLt, ?_, ?_, ?_⟩
  · unfold eventTag?
    simp [ht, hi]
  · unfold syncModel SyncModel.act
    have hget : (S.allEvaluatedThreads L cid M₀ cuts)[tid]? = some (xs.map (·.2)) := by
      rw [← hstrip, Array.getElem?_map, ht]; rfl
    have hget' : (S.allEvaluatedThreads L cid M₀ cuts)[tid]'htLt = xs.map (·.2) := by
      have := Array.getElem?_eq_getElem htLt
      rw [hget] at this
      exact Option.some.inj this.symm
    simp [hget', hi]
  · unfold syncPlan
    have hget : (S.allEvaluatedThreads L cid M₀ cuts)[tid]? = some (xs.map (·.2)) := by
      rw [← hstrip, Array.getElem?_map, ht]; rfl
    have hget' : (S.allEvaluatedThreads L cid M₀ cuts)[tid]'htLt = xs.map (·.2) := by
      have := Array.getElem?_eq_getElem htLt
      rw [hget] at this
      exact Option.some.inj this.symm
    simp [hget', hi]

/-- Memory-causality phase-edge filter on `S.syncModel` (PTX ISA §8.9.1.1): excludes non-cumulative
CTA→copy-thread `copyObjId` edges (`a.1.1 < S.ntid ∧ b.1.1 ≥ S.ntid`) and any phase edge whose
contributing event `a` is tagged non-releasing (`tag.releasing = false`, e.g. CTA-side `tmaLoad`/
`cpIssue` launches and non-releasing `mbarArrive`/`mbarArriveDyn`). -/
def memPhaseAllow (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (a b : SyncEv (S.numSyncThreads L cid M₀ cuts)) : Prop :=
  (a.1.1 < S.ntid → b.1.1 < S.ntid) ∧
  (∀ tag, S.eventTag? L cid M₀ cuts a = some tag → tag.releasing = true)

private theorem foldl_copies_prop {α : Type} (ks : List Nat)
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

private theorem evalItemsTagged_copies_isCopy (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    ∀ cp ∈ (evalItemsTagged t env M₀ pathPfx iters items).2, ∀ x ∈ cp, x.1.isCopy = true := by
  match items with
  | [] => simp [evalItemsTagged]
  | item :: rest =>
    have hrest := evalItemsTagged_copies_isCopy t env M₀ pathPfx iters rest
    intro cp hcp x hx
    unfold evalItemsTagged at hcp
    rcases List.mem_append.mp hcp with hcur | htail
    · cases item with
      | op site place guard op numTerm =>
        dsimp only at hcur
        split at hcur
        · cases hcur
        · cases op <;> simp at hcur <;> rcases hcur with rfl <;> simp at hx <;> rcases hx with rfl | rfl <;> rfl
      | loop depth site place guard trips _ body =>
        dsimp only at hcur
        split at hcur
        · cases hcur
        · exact foldl_copies_prop
            (List.range ((evalInt (iterListEnv env iters) M₀ trips).getD 0).toNat)
            (fun k => evalItemsTagged t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body)
            (fun y => y.1.isCopy = true)
            (fun k cp x hcp hx => evalItemsTagged_copies_isCopy t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body cp hcp x hx)
            [] [] (by simp) cp hcur x hx
    · exact hrest cp htail x hx

private theorem evalItemsTaggedOpt_copies_isCopy (warpTid? : Option Nat) (t : Nat)
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    ∀ cp ∈ (evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters items).2, ∀ x ∈ cp, x.1.isCopy = true := by
  match items with
  | [] => simp [evalItemsTaggedOpt]
  | item :: rest =>
    have hrest := evalItemsTaggedOpt_copies_isCopy warpTid? t env M₀ pathPfx iters rest
    intro cp hcp x hx
    unfold evalItemsTaggedOpt at hcp
    rcases List.mem_append.mp hcp with hcur | htail
    · cases item with
      | op site place guard op numTerm =>
        dsimp only at hcur
        split at hcur
        · cases hcur
        · cases op with
          | warpSyncNum _ _ => cases warpTid? <;> simp at hcur
          | _ => simp at hcur <;> rcases hcur with rfl <;> simp at hx <;> rcases hx with rfl | rfl <;> rfl
      | loop depth site place guard trips _ body =>
        dsimp only at hcur
        split at hcur
        · cases hcur
        · exact foldl_copies_prop
            (List.range ((evalInt (iterListEnv env iters) M₀ trips).getD 0).toNat)
            (fun k => evalItemsTaggedOpt warpTid? t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body)
            (fun y => y.1.isCopy = true)
            (fun k cp x hcp hx => evalItemsTaggedOpt_copies_isCopy warpTid? t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body cp hcp x hx)
            [] [] (by simp) cp hcur x hx
    · exact hrest cp htail x hx

private theorem evalItemsTaggedExt_copies_isCopy (folds : List CarriedFoldSpec) (hasRed : Bool)
    (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    ∀ cp ∈ (evalItemsTaggedExt folds hasRed t env M₀ pathPfx iters items).2, ∀ x ∈ cp, x.1.isCopy = true := by
  match items with
  | [] => simp [evalItemsTaggedExt]
  | item :: rest =>
    have hrest := evalItemsTaggedExt_copies_isCopy folds hasRed t env M₀ pathPfx iters rest
    intro cp hcp x hx
    unfold evalItemsTaggedExt at hcp
    rcases List.mem_append.mp hcp with hcur | htail
    · cases item with
      | op site place guard op numTerm =>
        dsimp only at hcur
        split at hcur
        · cases hcur
        · cases op <;> simp at hcur <;> rcases hcur with rfl <;> simp at hx <;> rcases hx with rfl | rfl <;> rfl
      | loop depth site place guard trips _ body =>
        dsimp only at hcur
        split at hcur
        · cases hcur
        · exact foldl_copies_prop
            (List.range ((evalIntExt folds hasRed (iterListEnv env iters) M₀ trips).getD 0).toNat)
            (fun k => evalItemsTaggedExt folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body)
            (fun y => y.1.isCopy = true)
            (fun k cp x hcp hx => evalItemsTaggedExt_copies_isCopy folds hasRed t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body cp hcp x hx)
            [] [] (by simp) cp hcur x hx
    · exact hrest cp htail x hx

/-- Any event tagged `isCopy = false` in `allEvaluatedThreadsTagged` belongs to a CTA thread (`e.1.1 < S.ntid`). -/
theorem tid_lt_ntid_of_isCopy_false (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    {e : SyncEv (S.numSyncThreads L cid M₀ cuts)} {tag : SyncActTag}
    (hev : S.eventTag? L cid M₀ cuts e = some tag) (hcopy : tag.isCopy = false) :
    e.1.1 < S.ntid := by
  unfold eventTag? allEvaluatedThreadsTagged at hev
  by_cases hdyn : S.dynamicCopyWg = true
  · simp only [hdyn, ↓reduceIte] at hev
    cases h1 : (S.allEvaluatedThreads L cid M₀ cuts)[e.1.1]? with
    | none => simp [h1] at hev
    | some xs =>
      simp only [Array.getElem?_map, h1, Option.map_some, Option.bind_some] at hev
      cases h2 : xs[e.2]? with
      | none => simp [h2] at hev
      | some p =>
        simp only [List.getElem?_map, h2, Option.map_some, Option.some.injEq] at hev
        subst hev; simp at hcopy
  · have hdynF : S.dynamicCopyWg = false := Bool.eq_false_iff.mpr hdyn
    simp only [hdynF, Bool.false_eq_true, ↓reduceIte] at hev
    set perTid := (List.range S.ntid).map fun t =>
      match S.groups.find? (fun g => g.threads.contains t) with
      | none => ((([] : List (SyncActTag × SyncAct × ℤ)), ([] : List (Nat × Nat))), ([] : List (List (SyncActTag × SyncAct × ℤ))))
      | some g =>
        let (raw, copies) :=
          if S.usesExtEval then
            evalItemsTaggedExt S.carriedFolds S.hasIntReduce t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
          else if S.explicitWarpSync then
            evalItemsTaggedOpt (some t) t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
          else
            evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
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
      simp only [Option.bind_some] at hev
      cases hx : cp[e.2]? with
      | none => simp [hx] at hev
      | some x =>
        rw [hx] at hev
        simp only [Option.map_some, Option.some.injEq] at hev
        have hcpMem : cp ∈ copyActs := List.mem_of_getElem? hcp
        have hxMem : x ∈ cp := List.mem_of_getElem? hx
        obtain ⟨elem, helem, hcpIn⟩ := List.mem_flatMap.mp hcpMem
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp helem
        have htrue : x.1.isCopy = true := by
          dsimp only at hcpIn
          cases hg : S.groups.find? (fun g => g.threads.contains t) with
          | none => rw [hg] at hcpIn; cases hcpIn
          | some g =>
            simp only [hg] at hcpIn
            by_cases hext : S.usesExtEval = true
            · simp only [hext, ↓reduceIte] at hcpIn
              exact evalItemsTaggedExt_copies_isCopy S.carriedFolds S.hasIntReduce t
                (cutThreadEnv cuts L cid t) M₀ [] [] g.items cp hcpIn x hxMem
            · simp only [hext, ↓reduceIte] at hcpIn
              by_cases hw : S.explicitWarpSync = true
              · simp only [hw, ↓reduceIte] at hcpIn
                exact evalItemsTaggedOpt_copies_isCopy (some t) t
                  (cutThreadEnv cuts L cid t) M₀ [] [] g.items cp hcpIn x hxMem
              · simp only [hw, ↓reduceIte] at hcpIn
                exact evalItemsTagged_copies_isCopy t
                  (cutThreadEnv cuts L cid t) M₀ [] [] g.items cp hcpIn x hxMem
        rw [hev] at htrue
        rw [hcopy] at htrue
        cases htrue

mutual
def itemNoExplicitWaitRound (o : Nat) : SyncItemSummary → Bool
  | .op _ _ _ op _ =>
    match op with
    | .barSyncAt id _ | .barSyncNum id _ => barObjId id != o
    | .warpSyncNum _ _ => o % 5 != 4
    | _ => true
  | .loop _ _ _ _ _ _ body => itemsNoExplicitWaitRound o body

/-- Check that `items` contains no explicit non-symmetric `.waitRound o` op (`barSyncAt`/`barSyncNum`
for `barObjId id = o`, or `warpSyncNum` when `o % 5 = 4`). Auto-numbered `.barSync id` ops are
allowed and produce consecutive rounds `0, 1, 2, ...` via `numberRawActs`, giving `SyncModel.RoundPrev`. -/
def itemsNoExplicitWaitRound (o : Nat) : List SyncItemSummary → Bool
  | [] => true
  | item :: rest => itemNoExplicitWaitRound o item && itemsNoExplicitWaitRound o rest
end

private theorem lookup_filter_ne_nat (cnts : List (Nat × Nat)) {o o' : Nat} (hne : o ≠ o') :
    (cnts.filter (·.1 != o')).lookup o = cnts.lookup o := by
  induction cnts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.filter_cons]
    by_cases hk : k = o'
    · subst hk
      have hb : (k != k) = false := by simp
      have hbo : (o == k) = false := beq_false_of_ne hne
      simp [hb, List.lookup, hbo, ih]
    · have hb : (k != o') = true := by simp [hk]
      simp only [hb, ↓reduceIte, List.lookup]
      by_cases hok : o == k
      · simp [hok]
      · simp [hok, ih]

private theorem numberRawActs_foldl_roundPrev (o : Nat)
    (raw : List (SyncAct × ℤ × Bool)) (acc : List (SyncAct × ℤ)) (cnts : List (Nat × Nat))
    (hraw : ∀ x ∈ raw, x.2.2 = false → x.1 ≠ .waitRound o)
    (h1 : ∀ i, i < acc.length → ∀ n, acc[i]? = some (.waitRound o, n) →
      ∃ r < (cnts.lookup o).getD 0, n = (r : ℤ) ∧
        (r = 0 ∨ ∃ i' < i, acc[i']? = some (.waitRound o, ((r - 1 : Nat) : ℤ))))
    (h2 : ∀ r < (cnts.lookup o).getD 0, ∃ i < acc.length, acc[i]? = some (.waitRound o, (r : ℤ))) :
    let res := raw.foldl (init := (acc, cnts)) fun (acc, cnts) (act, fixedNum, isSym) =>
      if !isSym then (acc ++ [(act, fixedNum)], cnts)
      else match act with
        | .contrib o' a =>
          let r := (cnts.lookup o').getD 0
          let cnts' := (o', r + 1) :: cnts.filter (·.1 != o')
          (acc ++ [(.contrib o' a, (r : ℤ)), (.waitRound o', (r : ℤ))], cnts')
        | _ => (acc, cnts)
    (∀ i, i < res.1.length → ∀ n, res.1[i]? = some (.waitRound o, n) →
      ∃ r < (res.2.lookup o).getD 0, n = (r : ℤ) ∧
        (r = 0 ∨ ∃ i' < i, res.1[i']? = some (.waitRound o, ((r - 1 : Nat) : ℤ)))) ∧
    (∀ r < (res.2.lookup o).getD 0, ∃ i < res.1.length, res.1[i]? = some (.waitRound o, (r : ℤ))) := by
  induction raw generalizing acc cnts with
  | nil => exact ⟨h1, h2⟩
  | cons hd tl ih =>
    rcases hd with ⟨act, fixedNum, isSym⟩
    have htl : ∀ x ∈ tl, x.2.2 = false → x.1 ≠ .waitRound o := fun x hx => hraw x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    cases isSym with
    | false =>
      have hne : act ≠ .waitRound o := hraw (act, fixedNum, false) (List.mem_cons_self ..) rfl
      simp only [Bool.not_false, ↓reduceIte]
      apply ih (acc ++ [(act, fixedNum)]) cnts htl
      · intro i hi n hget
        rcases Nat.lt_or_ge i acc.length with hlt | hge
        · rw [List.getElem?_append_left hlt] at hget
          obtain ⟨r, hr, hn, hprev⟩ := h1 i hlt n hget
          refine ⟨r, hr, hn, hprev.imp id ?_⟩
          rintro ⟨i', hi', hget'⟩
          exact ⟨i', hi', by rw [List.getElem?_append_left (Nat.lt_trans hi' hlt)]; exact hget'⟩
        · rw [List.getElem?_append_right hge] at hget
          have hi0 : i - acc.length = 0 := by simp at hi; omega
          rw [hi0] at hget; simp at hget
          exact absurd hget.1 hne
      · intro r hr
        obtain ⟨i, hi, hget⟩ := h2 r hr
        exact ⟨i, by simp; omega, by rw [List.getElem?_append_left hi]; exact hget⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases act with
      | waitParity _ _ => exact ih acc cnts htl h1 h2
      | waitRound _ => exact ih acc cnts htl h1 h2
      | contrib o' a =>
        let R := (cnts.lookup o').getD 0
        let cnts' := (o', R + 1) :: cnts.filter (·.1 != o')
        let acc' := acc ++ [(.contrib o' a, (R : ℤ)), (.waitRound o', (R : ℤ))]
        apply ih acc' cnts' htl
        · intro i hi n hget
          by_cases hoo : o = o'
          · subst hoo
            have hcnt' : (cnts'.lookup o).getD 0 = R + 1 := by simp [cnts', List.lookup]
            rw [hcnt']
            rcases Nat.lt_or_ge i acc.length with hlt | hge
            · rw [List.getElem?_append_left hlt] at hget
              obtain ⟨r, hr, hn, hprev⟩ := h1 i hlt n hget
              refine ⟨r, by omega, hn, hprev.imp id ?_⟩
              rintro ⟨i', hi', hget'⟩
              exact ⟨i', hi', by rw [List.getElem?_append_left (Nat.lt_trans hi' hlt)]; exact hget'⟩
            · rw [List.getElem?_append_right hge] at hget
              have hlen : acc'.length = acc.length + 2 := by simp [acc']
              have hcases : i - acc.length = 0 ∨ i - acc.length = 1 := by omega
              rcases hcases with h0 | h1'
              · rw [h0] at hget; simp at hget
              · rw [h1'] at hget; simp at hget
                refine ⟨R, by omega, hget.symm, ?_⟩
                cases hR : R with
                | zero => exact Or.inl rfl
                | succ r' =>
                  right
                  have hr' : r' < (cnts.lookup o).getD 0 := by dsimp [R] at hR; omega
                  obtain ⟨i', hi', hget'⟩ := h2 r' hr'
                  exact ⟨i', by omega, by rw [List.getElem?_append_left hi']; simpa using hget'⟩
          · have hcnt' : (cnts'.lookup o).getD 0 = (cnts.lookup o).getD 0 := by
              have hbo : (o == o') = false := beq_false_of_ne hoo
              simp [cnts', List.lookup, hbo, lookup_filter_ne_nat cnts hoo]
            rw [hcnt']
            rcases Nat.lt_or_ge i acc.length with hlt | hge
            · rw [List.getElem?_append_left hlt] at hget
              obtain ⟨r, hr, hn, hprev⟩ := h1 i hlt n hget
              refine ⟨r, hr, hn, hprev.imp id ?_⟩
              rintro ⟨i', hi', hget'⟩
              exact ⟨i', hi', by rw [List.getElem?_append_left (Nat.lt_trans hi' hlt)]; exact hget'⟩
            · rw [List.getElem?_append_right hge] at hget
              have hlen : acc'.length = acc.length + 2 := by simp [acc']
              have hcases : i - acc.length = 0 ∨ i - acc.length = 1 := by omega
              rcases hcases with h0 | h1'
              · rw [h0] at hget; simp at hget
              · rw [h1'] at hget; simp at hget
                exact absurd hget.1.symm hoo
        · intro r hr
          by_cases hoo : o = o'
          · subst hoo
            have hcnt' : (cnts'.lookup o).getD 0 = R + 1 := by simp [cnts', List.lookup]
            rw [hcnt'] at hr
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | heq
            · obtain ⟨i, hi, hget⟩ := h2 r hlt
              exact ⟨i, by simp [acc']; omega, by rw [List.getElem?_append_left hi]; exact hget⟩
            · subst heq
              refine ⟨acc.length + 1, by simp [acc'], ?_⟩
              rw [List.getElem?_append_right (by omega)]
              simp
          · have hcnt' : (cnts'.lookup o).getD 0 = (cnts.lookup o).getD 0 := by
              have hbo : (o == o') = false := beq_false_of_ne hoo
              simp [cnts', List.lookup, hbo, lookup_filter_ne_nat cnts hoo]
            rw [hcnt'] at hr
            obtain ⟨i, hi, hget⟩ := h2 r hr
            exact ⟨i, by simp [acc']; omega, by rw [List.getElem?_append_left hi]; exact hget⟩

private theorem foldl_eval_raw_copies_prop (ks : List Nat)
    (step : Nat → List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ)))
    (P : SyncAct × ℤ × Bool → Prop) (Q : SyncAct × ℤ → Prop)
    (hstep : ∀ k, (∀ x ∈ (step k).1, P x) ∧ (∀ cp ∈ (step k).2, ∀ y ∈ cp, Q y))
    (aAcc : List (SyncAct × ℤ × Bool)) (cAcc : List (List (SyncAct × ℤ)))
    (haAcc : ∀ x ∈ aAcc, P x) (hcAcc : ∀ cp ∈ cAcc, ∀ y ∈ cp, Q y) :
    let res := ks.foldl (init := (aAcc, cAcc)) fun (a, c) k =>
      let (bA, bC) := step k; (a ++ bA, c ++ bC)
    (∀ x ∈ res.1, P x) ∧ (∀ cp ∈ res.2, ∀ y ∈ cp, Q y) := by
  induction ks generalizing aAcc cAcc with
  | nil => exact ⟨haAcc, hcAcc⟩
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact haAcc x h1
      · exact (hstep k).1 x h2
    · intro cp hcp y hy
      rcases List.mem_append.mp hcp with h1 | h2
      · exact hcAcc cp h1 y hy
      · exact (hstep k).2 cp h2 y hy

private theorem evalItems_noExplicitWaitRound (o : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    (hno : itemsNoExplicitWaitRound o items = true) :
    (∀ x ∈ (evalItems env M₀ iters items).1, x.2.2 = false → x.1 ≠ .waitRound o) ∧
    (∀ cp ∈ (evalItems env M₀ iters items).2, ∀ y ∈ cp, y.1 ≠ .waitRound o) := by
  match items with
  | [] => simp [evalItems]
  | item :: rest =>
    cases item with
    | op site place guard op numTerm =>
      unfold itemsNoExplicitWaitRound itemNoExplicitWaitRound at hno
      simp only [Bool.and_eq_true] at hno
      have hrest := evalItems_noExplicitWaitRound o env M₀ iters rest hno.2
      simp only [evalItems]
      constructor
      · intro x hx hf
        rcases List.mem_append.mp hx with hcur | htail
        · split at hcur
          · cases hcur
          · cases op with
            | barSyncAt id _ | barSyncNum id _ =>
              simp only [bne_iff_ne] at hno
              simp at hcur
              rcases hcur with rfl | rfl
              · simp
              · simp [hno.1]
            | _ =>
              simp at hcur
              try rcases hcur with rfl
              try simp
              try (rcases hcur with rfl | rfl <;> simp)
        · exact hrest.1 x htail hf
      · intro cp hcp y hy
        rcases List.mem_append.mp hcp with hcur | htail
        · split at hcur
          · cases hcur
          · cases op <;> simp at hcur <;> rcases hcur with rfl <;> simp at hy <;> rcases hy with rfl | rfl <;> simp
        · exact hrest.2 cp htail y hy
    | loop depth site place guard trips _ body =>
      simp only [itemsNoExplicitWaitRound, itemNoExplicitWaitRound, Bool.and_eq_true] at hno
      have hrest := evalItems_noExplicitWaitRound o env M₀ iters rest hno.2
      simp only [evalItems]
      split
      · simpa using hrest
      · have hfold := foldl_eval_raw_copies_prop
          (List.range ((evalInt (iterListEnv env iters) M₀ trips).getD 0).toNat)
          (fun k => evalItems env M₀ ((depth, k) :: iters) body)
          (fun x => x.2.2 = false → x.1 ≠ .waitRound o) (fun y => y.1 ≠ .waitRound o)
          (fun k => evalItems_noExplicitWaitRound o env M₀ ((depth, k) :: iters) body hno.1)
          [] [] (by simp) (by simp)
        constructor
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hfold.1 x h1
          · exact hrest.1 x h2
        · intro cp hcp y hy
          rcases List.mem_append.mp hcp with h1 | h2
          · exact hfold.2 cp h1 y hy
          · exact hrest.2 cp h2 y hy

private theorem evalItemsOpt_noExplicitWaitRound (o : Nat) (warpTid? : Option Nat)
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    (hno : itemsNoExplicitWaitRound o items = true) :
    (∀ x ∈ (evalItemsOpt warpTid? env M₀ iters items).1, x.2.2 = false → x.1 ≠ .waitRound o) ∧
    (∀ cp ∈ (evalItemsOpt warpTid? env M₀ iters items).2, ∀ y ∈ cp, y.1 ≠ .waitRound o) := by
  match items with
  | [] => simp [evalItemsOpt]
  | item :: rest =>
    cases item with
    | op site place guard op numTerm =>
      unfold itemsNoExplicitWaitRound itemNoExplicitWaitRound at hno
      simp only [Bool.and_eq_true] at hno
      have hrest := evalItemsOpt_noExplicitWaitRound o warpTid? env M₀ iters rest hno.2
      simp only [evalItemsOpt]
      constructor
      · intro x hx hf
        rcases List.mem_append.mp hx with hcur | htail
        · split at hcur
          · cases hcur
          · cases op with
            | barSyncAt id _ | barSyncNum id _ =>
              simp only [bne_iff_ne] at hno
              simp at hcur
              rcases hcur with rfl | rfl
              · simp
              · simp [hno.1]
            | warpSyncNum objIdx _ =>
              simp only [bne_iff_ne] at hno
              cases warpTid? with
              | none => simp at hcur
              | some tid =>
                simp at hcur
                rcases hcur with rfl | rfl
                · simp
                · intro heq; injection heq with ho'
                  have hmod : warpObjId (tid / 32) objIdx % 5 = 4 := by
                    unfold warpObjId; omega
                  rw [ho'] at hmod; exact hno.1 hmod
            | _ =>
              simp at hcur
              try rcases hcur with rfl
              try simp
              try (rcases hcur with rfl | rfl <;> simp)
        · exact hrest.1 x htail hf
      · intro cp hcp y hy
        rcases List.mem_append.mp hcp with hcur | htail
        · split at hcur
          · cases hcur
          · cases op with
            | warpSyncNum _ _ => cases warpTid? <;> simp at hcur
            | _ => simp at hcur <;> rcases hcur with rfl <;> simp at hy <;> rcases hy with rfl | rfl <;> simp
        · exact hrest.2 cp htail y hy
    | loop depth site place guard trips _ body =>
      simp only [itemsNoExplicitWaitRound, itemNoExplicitWaitRound, Bool.and_eq_true] at hno
      have hrest := evalItemsOpt_noExplicitWaitRound o warpTid? env M₀ iters rest hno.2
      simp only [evalItemsOpt]
      split
      · simpa using hrest
      · have hfold := foldl_eval_raw_copies_prop
          (List.range ((evalInt (iterListEnv env iters) M₀ trips).getD 0).toNat)
          (fun k => evalItemsOpt warpTid? env M₀ ((depth, k) :: iters) body)
          (fun x => x.2.2 = false → x.1 ≠ .waitRound o) (fun y => y.1 ≠ .waitRound o)
          (fun k => evalItemsOpt_noExplicitWaitRound o warpTid? env M₀ ((depth, k) :: iters) body hno.1)
          [] [] (by simp) (by simp)
        constructor
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hfold.1 x h1
          · exact hrest.1 x h2
        · intro cp hcp y hy
          rcases List.mem_append.mp hcp with h1 | h2
          · exact hfold.2 cp h1 y hy
          · exact hrest.2 cp h2 y hy

private theorem evalItemsExt_noExplicitWaitRound (o : Nat) (folds : List CarriedFoldSpec) (hasRed : Bool)
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    (hno : itemsNoExplicitWaitRound o items = true) :
    (∀ x ∈ (evalItemsExt folds hasRed env M₀ iters items).1, x.2.2 = false → x.1 ≠ .waitRound o) ∧
    (∀ cp ∈ (evalItemsExt folds hasRed env M₀ iters items).2, ∀ y ∈ cp, y.1 ≠ .waitRound o) := by
  match items with
  | [] => simp [evalItemsExt]
  | item :: rest =>
    cases item with
    | op site place guard op numTerm =>
      unfold itemsNoExplicitWaitRound itemNoExplicitWaitRound at hno
      simp only [Bool.and_eq_true] at hno
      have hrest := evalItemsExt_noExplicitWaitRound o folds hasRed env M₀ iters rest hno.2
      simp only [evalItemsExt]
      constructor
      · intro x hx hf
        rcases List.mem_append.mp hx with hcur | htail
        · split at hcur
          · cases hcur
          · cases op with
            | barSyncAt id _ | barSyncNum id _ =>
              simp only [bne_iff_ne] at hno
              simp at hcur
              rcases hcur with rfl | rfl
              · simp
              · simp [hno.1]
            | _ =>
              simp at hcur
              try rcases hcur with rfl
              try simp
              try (rcases hcur with rfl | rfl <;> simp)
        · exact hrest.1 x htail hf
      · intro cp hcp y hy
        rcases List.mem_append.mp hcp with hcur | htail
        · split at hcur
          · cases hcur
          · cases op <;> simp at hcur <;> rcases hcur with rfl <;> simp at hy <;> rcases hy with rfl | rfl <;> simp
        · exact hrest.2 cp htail y hy
    | loop depth site place guard trips _ body =>
      simp only [itemsNoExplicitWaitRound, itemNoExplicitWaitRound, Bool.and_eq_true] at hno
      have hrest := evalItemsExt_noExplicitWaitRound o folds hasRed env M₀ iters rest hno.2
      simp only [evalItemsExt]
      split
      · simpa using hrest
      · have hfold := foldl_eval_raw_copies_prop
          (List.range ((evalIntExt folds hasRed (iterListEnv env iters) M₀ trips).getD 0).toNat)
          (fun k => evalItemsExt folds hasRed env M₀ ((depth, k) :: iters) body)
          (fun x => x.2.2 = false → x.1 ≠ .waitRound o) (fun y => y.1 ≠ .waitRound o)
          (fun k => evalItemsExt_noExplicitWaitRound o folds hasRed env M₀ ((depth, k) :: iters) body hno.1)
          [] [] (by simp) (by simp)
        constructor
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hfold.1 x h1
          · exact hrest.1 x h2
        · intro cp hcp y hy
          rcases List.mem_append.mp hcp with h1 | h2
          · exact hfold.2 cp h1 y hy
          · exact hrest.2 cp h2 y hy

/-- Any auto-numbered `.barSync` object (`itemsNoExplicitWaitRound o = true` on every group,
`S.dynamicCopyWg = false`) satisfies `SyncModel.RoundPrev` on every thread of `S.syncModel`. -/
theorem roundPrev_of_noExplicitWaitRound (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    {o : Nat} (hdyn : S.dynamicCopyWg = false)
    (hno : S.groups.all (fun g => itemsNoExplicitWaitRound o g.items) = true)
    (t : Fin (S.numSyncThreads L cid M₀ cuts)) :
    (S.syncModel L cid M₀ cuts).RoundPrev (S.syncPlan L cid M₀ cuts) o t := by
  intro i hact
  unfold syncModel SyncModel.act at hact
  set arr := S.allEvaluatedThreads L cid M₀ cuts
  have hgetAct : (arr[t.1]'t.2)[i]?.map (·.1) = some (.waitRound o) := by
    simpa [List.getElem?_map] using hact
  cases hx : (arr[t.1]'t.2)[i]? with
  | none => simp [hx] at hgetAct
  | some p =>
    rw [hx] at hgetAct
    simp only [Option.map_some, Option.some.injEq] at hgetAct
    rcases p with ⟨act, n⟩
    dsimp only at hgetAct
    subst hgetAct
    have hnum_i : (S.syncPlan L cid M₀ cuts).num (t, i) = n := by
      simp [syncPlan, arr, hx]
    rw [hnum_i]
    set xs := arr[t.1]'t.2
    have hxs_eq : arr[t.1]? = some xs := Array.getElem?_eq_getElem t.2
    have hxs_arr : arr = (S.allEvaluatedThreads L cid M₀ cuts) := rfl
    have hno_mem : ∀ g ∈ S.groups, itemsNoExplicitWaitRound o g.items = true := List.all_eq_true.mp hno
    unfold allEvaluatedThreads evalCtaThread at hxs_arr
    simp only [hdyn, Bool.false_eq_true, ↓reduceIte] at hxs_arr
    rw [hxs_arr] at hxs_eq
    set perTid := (List.range S.ntid).map fun tid =>
      match S.groups.find? (fun g => g.threads.contains tid) with
      | none => ((([] : List (SyncAct × ℤ)), ([] : List (Nat × Nat))), ([] : List (List (SyncAct × ℤ))))
      | some g =>
        let (raw, copies) :=
          if S.usesExtEval then
            evalItemsExt S.carriedFolds S.hasIntReduce (cutThreadEnv cuts L cid tid) M₀ [] g.items
          else if S.explicitWarpSync then
            evalItemsOpt (some tid) (cutThreadEnv cuts L cid tid) M₀ [] g.items
          else
            evalItems (cutThreadEnv cuts L cid tid) M₀ [] g.items
        (numberRawActs raw, copies)
    set ctaActs := perTid.map (·.1.1)
    set copyActs := perTid.flatMap (·.2)
    have hctaLen : ctaActs.length = S.ntid := by simp [ctaActs, perTid]
    have hxs_eq' : (ctaActs ++ copyActs).toArray[t.1]? = some xs := hxs_eq
    rcases Nat.lt_or_ge t.1 ctaActs.length with hlt | hge
    · have hgetL : (ctaActs ++ copyActs).toArray[t.1]? = ctaActs[t.1]? := by
        simp [List.getElem?_append_left hlt]
      rw [hgetL] at hxs_eq'
      have hti : t.1 < S.ntid := by omega
      have hgetCta : ctaActs[t.1]? =
          some (match S.groups.find? (fun g => g.threads.contains t.1) with
            | none => []
            | some g =>
              let (raw, _) :=
                if S.usesExtEval then
                  evalItemsExt S.carriedFolds S.hasIntReduce (cutThreadEnv cuts L cid t.1) M₀ [] g.items
                else if S.explicitWarpSync then
                  evalItemsOpt (some t.1) (cutThreadEnv cuts L cid t.1) M₀ [] g.items
                else
                  evalItems (cutThreadEnv cuts L cid t.1) M₀ [] g.items
              (numberRawActs raw).1) := by
        simp only [ctaActs, perTid, List.getElem?_map, List.getElem?_range hti, Option.map_some]
        cases S.groups.find? (fun g => g.threads.contains t.1) <;> rfl
      rw [hgetCta, Option.some.injEq] at hxs_eq'
      cases hg : S.groups.find? (fun g => g.threads.contains t.1) with
      | none =>
        rw [hg] at hxs_eq'
        change xs[i]? = some (.waitRound o, n) at hx
        rw [← hxs_eq'] at hx
        simp at hx
      | some g =>
        rw [hg] at hxs_eq'
        have hgMem : g ∈ S.groups := List.mem_of_find?_eq_some hg
        have hgNo := hno_mem g hgMem
        set raw := (if S.usesExtEval then
            evalItemsExt S.carriedFolds S.hasIntReduce (cutThreadEnv cuts L cid t.1) M₀ [] g.items
          else if S.explicitWarpSync then
            evalItemsOpt (some t.1) (cutThreadEnv cuts L cid t.1) M₀ [] g.items
          else
            evalItems (cutThreadEnv cuts L cid t.1) M₀ [] g.items).1
        have hraw : ∀ x ∈ raw, x.2.2 = false → x.1 ≠ .waitRound o := by
          dsimp only [raw]
          by_cases hext : S.usesExtEval = true
          · simp only [hext, ↓reduceIte]
            exact (evalItemsExt_noExplicitWaitRound o S.carriedFolds S.hasIntReduce
              (cutThreadEnv cuts L cid t.1) M₀ [] g.items hgNo).1
          · simp only [hext, ↓reduceIte]
            by_cases hw : S.explicitWarpSync = true
            · simp only [hw, ↓reduceIte]
              exact (evalItemsOpt_noExplicitWaitRound o (some t.1)
                (cutThreadEnv cuts L cid t.1) M₀ [] g.items hgNo).1
            · simp only [hw, ↓reduceIte]
              exact (evalItems_noExplicitWaitRound o
                (cutThreadEnv cuts L cid t.1) M₀ [] g.items hgNo).1
        have hinv := (numberRawActs_foldl_roundPrev o raw [] [] hraw (by simp) (by simp)).1
        have hxs_num : xs = (numberRawActs raw).1 := hxs_eq'.symm
        change xs[i]? = some (.waitRound o, n) at hx
        rw [hxs_num] at hx
        have hiLt : i < (numberRawActs raw).1.length := (List.getElem?_eq_some_iff.mp hx).1
        obtain ⟨r, _, hn, hprev⟩ := hinv i hiLt n hx
        rcases hprev with rfl | ⟨i', hi', hget'⟩
        · exact Or.inl (by omega)
        · right
          have hget'' : (numberRawActs raw).1[i']? = some (.waitRound o, ((r - 1 : Nat) : ℤ)) := hget'
          refine ⟨i', hi', ?_, ?_⟩
          · unfold syncModel SyncModel.act
            change (xs.map (·.1))[i']? = some (.waitRound o)
            rw [hxs_num, List.getElem?_map, hget'']
            rfl
          · have hnum' : (S.syncPlan L cid M₀ cuts).num (t, i') = ((r - 1 : Nat) : ℤ) := by
              change ((xs[i']?).map (·.2)).getD 0 = ((r - 1 : Nat) : ℤ)
              rw [hxs_num, hget'']; rfl
            rw [hnum']; omega
    · have hgetR : (ctaActs ++ copyActs).toArray[t.1]? = copyActs[t.1 - ctaActs.length]? := by
        simp [List.getElem?_append_right hge]
      rw [hgetR] at hxs_eq'
      have hcpMem : xs ∈ copyActs := List.mem_of_getElem? hxs_eq'
      have hyMem : (.waitRound o, n) ∈ xs := List.mem_of_getElem? hx
      obtain ⟨elem, helem, hcpIn⟩ := List.mem_flatMap.mp hcpMem
      obtain ⟨tid, _, rfl⟩ := List.mem_map.mp helem
      dsimp only at hcpIn
      cases hg : S.groups.find? (fun g => g.threads.contains tid) with
      | none => rw [hg] at hcpIn; cases hcpIn
      | some g =>
        simp only [hg] at hcpIn
        have hgNo := hno_mem g (List.mem_of_find?_eq_some hg)
        exfalso
        by_cases hext : S.usesExtEval = true
        · simp only [hext, ↓reduceIte] at hcpIn
          exact (evalItemsExt_noExplicitWaitRound o S.carriedFolds S.hasIntReduce
            (cutThreadEnv cuts L cid tid) M₀ [] g.items hgNo).2 _ hcpIn _ hyMem rfl
        · simp only [hext, ↓reduceIte] at hcpIn
          by_cases hw : S.explicitWarpSync = true
          · simp only [hw, ↓reduceIte] at hcpIn
            exact (evalItemsOpt_noExplicitWaitRound o (some tid)
              (cutThreadEnv cuts L cid tid) M₀ [] g.items hgNo).2 _ hcpIn _ hyMem rfl
          · simp only [hw, ↓reduceIte] at hcpIn
            exact (evalItems_noExplicitWaitRound o
              (cutThreadEnv cuts L cid tid) M₀ [] g.items hgNo).2 _ hcpIn _ hyMem rfl

/-- Single-hop restricted `SyncModel.BeforeWhen` from a releasing contributor event `c` to a CTA wait
event `w` on the same synchronization object `o` with `num c ≤ num w`. -/
theorem beforeWhen_of_tagged_events {S : DlfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {c w : SyncEv (S.numSyncThreads L cid M₀ cuts)} {o amt : Nat} {tag₁ tag₂ : SyncActTag} {act₂ : SyncAct}
    (hev₁ : S.eventTag? L cid M₀ cuts c = some tag₁)
    (hrel₁ : tag₁.releasing = true)
    (hact₁ : (S.syncModel L cid M₀ cuts).act c.1 c.2 = some (.contrib o amt))
    (hev₂ : S.eventTag? L cid M₀ cuts w = some tag₂)
    (hcopy₂ : tag₂.isCopy = false)
    (hact₂ : (S.syncModel L cid M₀ cuts).act w.1 w.2 = some act₂)
    (hwait₂ : (∃ p, act₂ = .waitParity o p) ∨ act₂ = .waitRound o)
    (hle : (S.syncPlan L cid M₀ cuts).num c ≤ (S.syncPlan L cid M₀ cuts).num w)
    (hE : (S.syncModel L cid M₀ cuts).Exact (S.syncPlan L cid M₀ cuts))
    (hStep : (S.syncPlan L cid M₀ cuts).num c = (S.syncPlan L cid M₀ cuts).num w ∨
      ((∃ p, act₂ = .waitParity o p) ∧ (S.syncModel L cid M₀ cuts).WellNumbered (S.syncPlan L cid M₀ cuts)) ∨
      (act₂ = .waitRound o ∧ (S.syncModel L cid M₀ cuts).RoundPrev (S.syncPlan L cid M₀ cuts) o w.1)) :
    (S.syncModel L cid M₀ cuts).BeforeWhen (S.syncPlan L cid M₀ cuts)
      (S.memPhaseAllow L cid M₀ cuts) c w := by
  have hc : (S.syncModel L cid M₀ cuts).contribObj? c = some o := by
    simp [SyncModel.contribObj?, SyncModel.actAt, hact₁]
  have hw : (S.syncModel L cid M₀ cuts).waitObj? w = some o := by
    rcases hwait₂ with ⟨p, rfl⟩ | rfl <;> simp [SyncModel.waitObj?, SyncModel.actAt, hact₂]
  have hw_cta : w.1.1 < S.ntid := S.tid_lt_ntid_of_isCopy_false L cid M₀ cuts hev₂ hcopy₂
  have hallow : ∀ i', S.memPhaseAllow L cid M₀ cuts c (w.1, i') := fun _ =>
    ⟨fun _ => hw_cta, fun tag htag => by rw [hev₁] at htag; injection htag with h; subst h; exact hrel₁⟩
  rcases hStep with heq | ⟨⟨p, rfl⟩, hW⟩ | ⟨rfl, hR⟩
  · exact SyncModel.BeforeWhen.of_contrib_eq_wait hc hw heq (hallow w.2)
  · exact SyncModel.BeforeWhen.of_contrib_le_waitParity hE hW hc hact₂ hle hallow
  · exact SyncModel.BeforeWhen.of_contrib_le_waitRound hE hR hc hact₂ hle hallow

end EvalTagged
end DlfSummary

namespace DrfSummary
section TrackedDrf
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Active dynamic occurrence of `f : ProxyFenceSummary` (`fence.proxy.async`) on thread `t` at `iters`. -/
def ActiveProxyFence (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (f : ProxyFenceSummary) (t : Nat) (iters : List (Nat × Nat)) : Prop :=
  t < S.ntid ∧
  ValidIters (cutThreadEnv cuts L cid t) M₀ f.iters iters ∧
  HoldsIn (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ f.guard

/-- An active `fence.proxy.async` on thread `t₁` occurs in program order strictly between generic
access `(a₁, t₁, iters₁)` and async access `(a₂, t₁, iters₂)` (PTX ISA §8.9.5). -/
def HasProxyFenceBetween (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (a₂ : SharedAccessSummary) (iters₂ : List (Nat × Nat)) : Prop :=
  ∃ f ∈ S.proxyFences, ∃ itF : List (Nat × Nat),
    f.group = a₁.group ∧
    S.ActiveProxyFence L cid M₀ cuts f t₁ itF ∧
    ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ f.syncPath f.syncOrder itF ∧
    ProgramOrderLt f.syncPath f.syncOrder itF a₂.syncPath a₂.syncOrder iters₂

/-- An active `fence.proxy.async` on thread `t₁` occurs in program order after generic access
`(a₁, t₁, iters₁)` and at or before CTA release event `c` on thread `t₁` (PTX ISA §8.9.5). -/
def HasProxyFenceBeforeEv (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (c : SyncEv (S.sync.numSyncThreads L cid M₀ cuts)) : Prop :=
  ∃ tag_c, S.sync.eventTag? L cid M₀ cuts c = some tag_c ∧
    tag_c.issuerTid = t₁ ∧ tag_c.isCopy = false ∧
    ∃ f ∈ S.proxyFences, ∃ itF : List (Nat × Nat),
      f.group = a₁.group ∧
      S.ActiveProxyFence L cid M₀ cuts f t₁ itF ∧
      ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ f.syncPath f.syncOrder itF ∧
      ProgramPosLe f.syncPath itF tag_c.path tag_c.iters

/-- Direct restricted `SyncModel.BeforeWhen` happens-before relation between two dynamic shared-memory
access occurrences `(a₁, t₁, iters₁)` and `(a₂, t₂, iters₂)` in `S.sync.syncModel` / `S.sync.syncPlan`,
enforcing PTX ISA §8.9.1.1 (non-cumulative async edges) and §8.9.5 (generic-to-async proxy fence). -/
def SyncBefore (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (a₂ : SharedAccessSummary) (t₂ : Nat) (iters₂ : List (Nat × Nat)) : Prop :=
  let M := S.sync.syncModel L cid M₀ cuts
  let P := S.sync.syncPlan L cid M₀ cuts
  (a₁.engine = false ∧ a₁.group = a₂.group ∧ t₁ = t₂ ∧
    ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ a₂.syncPath a₂.syncOrder iters₂ ∧
    (a₁.async = false → a₂.async = true → S.HasProxyFenceBetween L cid M₀ cuts a₁ t₁ iters₁ a₂ iters₂)) ∨
  (∃ c w : SyncEv (S.sync.numSyncThreads L cid M₀ cuts),
    S.sync.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ iters₁ c ∧
    S.sync.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ iters₂ w ∧
    M.BeforeWhen P (S.sync.memPhaseAllow L cid M₀ cuts) c w ∧
    (a₁.async = false → a₂.async = true → S.HasProxyFenceBeforeEv L cid M₀ cuts a₁ t₁ iters₁ c))

/-- Symmetric `SyncModel.BeforeWhen` happens-before ordering between two dynamic shared-memory accesses. -/
def SyncHbOrdered (S : DrfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (a₂ : SharedAccessSummary) (t₂ : Nat) (iters₂ : List (Nat × Nat)) : Prop :=
  S.SyncBefore L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
  S.SyncBefore L cid M₀ cuts a₂ t₂ iters₂ a₁ t₁ iters₁

theorem SyncHbOrdered.symm {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ : SharedAccessSummary} {t₁ : Nat} {iters₁ : List (Nat × Nat)}
    {a₂ : SharedAccessSummary} {t₂ : Nat} {iters₂ : List (Nat × Nat)}
    (h : S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂) :
    S.SyncHbOrdered L cid M₀ cuts a₂ t₂ iters₂ a₁ t₁ iters₁ :=
  Or.symm h

/-- Same-thread program order from a synchronous access (`a₁.engine = false`) to any later
access issued by the same thread directly yields `SyncBefore` (with proxy-fence check when
crossing generic→async). -/
theorem syncBefore_of_progOrder {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    (he₁ : a₁.engine = false)
    (hg : a₁.group = a₂.group) (ht : t₁ = t₂)
    (hpo : ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ a₂.syncPath a₂.syncOrder iters₂)
    (hfence : a₁.async = false → a₂.async = true → S.HasProxyFenceBetween L cid M₀ cuts a₁ t₁ iters₁ a₂ iters₂) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ :=
  Or.inl ⟨he₁, hg, ht, hpo, hfence⟩

/-- One-hop restricted `SyncModel.BeforeWhen` witness directly from tagged evaluated threads
(`contrib` → `wait` on `o` at `n₁ ≤ n₂` via `Exact` plus equal-round, `WellNumbered`, or `RoundPrev`). -/
theorem syncBefore_of_tagged_one_hop {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {tid₁ idx₁ tid₂ idx₂ o a : Nat} {n₁ n₂ : ℤ}
    {xs₁ xs₂ : List (SyncActTag × SyncAct × ℤ)} {tag₁ tag₂ : SyncActTag} {act₂ : SyncAct}
    (ht₁ : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tid₁]? = some xs₁)
    (hi₁ : xs₁[idx₁]? = some (tag₁, .contrib o a, n₁))
    (hrel₁ : tag₁.releasing = true)
    (htag₁ : tag₁.issuerTid = t₁ ∧
      if a₁.engine then (tag₁.isCopy = true ∧ tag₁.path = a₁.syncPath ∧ tag₁.iters = iters₁)
      else (tag₁.isCopy = false ∧ ProgramPosLe a₁.syncPath iters₁ tag₁.path tag₁.iters))
    (ht₂ : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tid₂]? = some xs₂)
    (hi₂ : xs₂[idx₂]? = some (tag₂, act₂, n₂))
    (hwait₂ : (∃ p, act₂ = .waitParity o p) ∨ act₂ = .waitRound o)
    (htag₂ : tag₂.issuerTid = t₂ ∧ tag₂.isCopy = false ∧ ProgramPosLt tag₂.path tag₂.iters a₂.syncPath iters₂)
    (hle : n₁ ≤ n₂)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hStep : n₁ = n₂ ∨
      ((∃ p, act₂ = .waitParity o p) ∧ (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) ∨
      (act₂ = .waitRound o ∧ ∀ (htLt₂ : tid₂ < S.sync.numSyncThreads L cid M₀ cuts),
        (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) o ⟨tid₂, htLt₂⟩))
    (hfence : a₁.async = false → a₂.async = true →
      ∀ (htLt₁ : tid₁ < S.sync.numSyncThreads L cid M₀ cuts),
        S.sync.eventTag? L cid M₀ cuts (⟨tid₁, htLt₁⟩, idx₁) = some tag₁ →
        S.HasProxyFenceBeforeEv L cid M₀ cuts a₁ t₁ iters₁ (⟨tid₁, htLt₁⟩, idx₁)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  obtain ⟨htLt₁, hev₁, hact₁, hnum₁⟩ := S.sync.eventTag?_act_num L cid M₀ cuts ht₁ hi₁
  obtain ⟨htLt₂, hev₂, hact₂, hnum₂⟩ := S.sync.eventTag?_act_num L cid M₀ cuts ht₂ hi₂
  let c : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) := (⟨tid₁, htLt₁⟩, idx₁)
  let w : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) := (⟨tid₂, htLt₂⟩, idx₂)
  right
  have hdone₁ : S.sync.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ iters₁ c := by
    refine Or.inl ⟨tag₁, hev₁, htag₁.1, ?_⟩
    cases he : a₁.engine <;> simp only [he] at htag₁ ⊢
    · exact ⟨htag₁.2.1, hrel₁, htag₁.2.2⟩
    · exact Or.inl htag₁.2
  have hle' : (S.sync.syncPlan L cid M₀ cuts).num c ≤ (S.sync.syncPlan L cid M₀ cuts).num w := by
    simpa [c, w, hnum₁, hnum₂] using hle
  have hStep' : (S.sync.syncPlan L cid M₀ cuts).num c = (S.sync.syncPlan L cid M₀ cuts).num w ∨
      ((∃ p, act₂ = .waitParity o p) ∧ (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) ∨
      (act₂ = .waitRound o ∧ (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) o w.1) := by
    rcases hStep with heq | hwp | ⟨hwr, hR⟩
    · exact Or.inl (by simpa [c, w, hnum₁, hnum₂] using heq)
    · exact Or.inr (Or.inl hwp)
    · exact Or.inr (Or.inr ⟨hwr, hR htLt₂⟩)
  exact ⟨c, w, hdone₁, ⟨tag₂, hev₂, htag₂⟩,
    DlfSummary.beforeWhen_of_tagged_events hev₁ hrel₁ hact₁ hev₂ htag₂.2.1 hact₂ hwait₂ hle' hE hStep',
    fun ha₁ ha₂ => hfence ha₁ ha₂ htLt₁ hev₁⟩

/-- General one-hop restricted `SyncModel.BeforeWhen` witness from tagged evaluated threads with an
explicit `EvAtOrAfterDone` proof (supporting non-copy engine `donePath` completion as well as copy ops). -/
theorem syncBefore_of_tagged_one_hop_done {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {tid₁ idx₁ tid₂ idx₂ o a : Nat} {n₁ n₂ : ℤ}
    {xs₁ xs₂ : List (SyncActTag × SyncAct × ℤ)} {tag₁ tag₂ : SyncActTag} {act₂ : SyncAct}
    (ht₁ : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tid₁]? = some xs₁)
    (hi₁ : xs₁[idx₁]? = some (tag₁, .contrib o a, n₁))
    (hrel₁ : tag₁.releasing = true)
    (hdone₁ : ∀ (htLt₁ : tid₁ < S.sync.numSyncThreads L cid M₀ cuts),
      S.sync.eventTag? L cid M₀ cuts (⟨tid₁, htLt₁⟩, idx₁) = some tag₁ →
      S.sync.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ iters₁ (⟨tid₁, htLt₁⟩, idx₁))
    (ht₂ : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tid₂]? = some xs₂)
    (hi₂ : xs₂[idx₂]? = some (tag₂, act₂, n₂))
    (hwait₂ : (∃ p, act₂ = .waitParity o p) ∨ act₂ = .waitRound o)
    (htag₂ : tag₂.issuerTid = t₂ ∧ tag₂.isCopy = false ∧ ProgramPosLt tag₂.path tag₂.iters a₂.syncPath iters₂)
    (hle : n₁ ≤ n₂)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hStep : n₁ = n₂ ∨
      ((∃ p, act₂ = .waitParity o p) ∧ (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) ∨
      (act₂ = .waitRound o ∧ ∀ (htLt₂ : tid₂ < S.sync.numSyncThreads L cid M₀ cuts),
        (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) o ⟨tid₂, htLt₂⟩))
    (hfence : a₁.async = false → a₂.async = true →
      ∀ (htLt₁ : tid₁ < S.sync.numSyncThreads L cid M₀ cuts),
        S.sync.eventTag? L cid M₀ cuts (⟨tid₁, htLt₁⟩, idx₁) = some tag₁ →
        S.HasProxyFenceBeforeEv L cid M₀ cuts a₁ t₁ iters₁ (⟨tid₁, htLt₁⟩, idx₁)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  obtain ⟨htLt₁, hev₁, hact₁, hnum₁⟩ := S.sync.eventTag?_act_num L cid M₀ cuts ht₁ hi₁
  obtain ⟨htLt₂, hev₂, hact₂, hnum₂⟩ := S.sync.eventTag?_act_num L cid M₀ cuts ht₂ hi₂
  let c : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) := (⟨tid₁, htLt₁⟩, idx₁)
  let w : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) := (⟨tid₂, htLt₂⟩, idx₂)
  right
  have hle' : (S.sync.syncPlan L cid M₀ cuts).num c ≤ (S.sync.syncPlan L cid M₀ cuts).num w := by
    simpa [c, w, hnum₁, hnum₂] using hle
  have hStep' : (S.sync.syncPlan L cid M₀ cuts).num c = (S.sync.syncPlan L cid M₀ cuts).num w ∨
      ((∃ p, act₂ = .waitParity o p) ∧ (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) ∨
      (act₂ = .waitRound o ∧ (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) o w.1) := by
    rcases hStep with heq | hwp | ⟨hwr, hR⟩
    · exact Or.inl (by simpa [c, w, hnum₁, hnum₂] using heq)
    · exact Or.inr (Or.inl hwp)
    · exact Or.inr (Or.inr ⟨hwr, hR htLt₂⟩)
  exact ⟨c, w, hdone₁ htLt₁ hev₁, ⟨tag₂, hev₂, htag₂⟩,
    DlfSummary.beforeWhen_of_tagged_events hev₁ hrel₁ hact₁ hev₂ htag₂.2.1 hact₂ hwait₂ hle' hE hStep',
    fun ha₁ ha₂ => hfence ha₁ ha₂ htLt₁ hev₁⟩

/-- Two-hop restricted `SyncModel.BeforeWhen` witness directly from tagged evaluated threads
(`c₁ --o₁--> w₁ ≤_prog c₂ --o₂--> w₂`). -/
theorem syncBefore_of_tagged_two_hops {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {tid₁ idx₁ tidM idxM₁ idxM₂ tid₂ idx₂ o₁ o₂ amt₁ amt₂ : Nat} {n₁ nM₁ nM₂ n₂ : ℤ}
    {xs₁ xsM xs₂ : List (SyncActTag × SyncAct × ℤ)} {tag₁ tagM₁ tagM₂ tag₂ : SyncActTag} {actM₁ act₂ : SyncAct}
    (ht₁ : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tid₁]? = some xs₁)
    (hi₁ : xs₁[idx₁]? = some (tag₁, .contrib o₁ amt₁, n₁))
    (hrel₁ : tag₁.releasing = true)
    (htag₁ : tag₁.issuerTid = t₁ ∧
      if a₁.engine then (tag₁.isCopy = true ∧ tag₁.path = a₁.syncPath ∧ tag₁.iters = iters₁)
      else (tag₁.isCopy = false ∧ ProgramPosLe a₁.syncPath iters₁ tag₁.path tag₁.iters))
    (htM : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tidM]? = some xsM)
    (hiM₁ : xsM[idxM₁]? = some (tagM₁, actM₁, nM₁))
    (hcopyM₁ : tagM₁.isCopy = false)
    (hwaitM : (∃ p, actM₁ = .waitParity o₁ p) ∨ actM₁ = .waitRound o₁)
    (hiM₂ : xsM[idxM₂]? = some (tagM₂, .contrib o₂ amt₂, nM₂))
    (hrelM₂ : tagM₂.releasing = true)
    (hmidLe : idxM₁ ≤ idxM₂)
    (ht₂ : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tid₂]? = some xs₂)
    (hi₂ : xs₂[idx₂]? = some (tag₂, act₂, n₂))
    (hwait₂ : (∃ p, act₂ = .waitParity o₂ p) ∨ act₂ = .waitRound o₂)
    (htag₂ : tag₂.issuerTid = t₂ ∧ tag₂.isCopy = false ∧ ProgramPosLt tag₂.path tag₂.iters a₂.syncPath iters₂)
    (hle₁ : n₁ ≤ nM₁) (hle₂ : nM₂ ≤ n₂)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hStep₁ : n₁ = nM₁ ∨
      ((∃ p, actM₁ = .waitParity o₁ p) ∧ (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) ∨
      (actM₁ = .waitRound o₁ ∧ ∀ (htLtM : tidM < S.sync.numSyncThreads L cid M₀ cuts),
        (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) o₁ ⟨tidM, htLtM⟩))
    (hStep₂ : nM₂ = n₂ ∨
      ((∃ p, act₂ = .waitParity o₂ p) ∧ (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) ∨
      (act₂ = .waitRound o₂ ∧ ∀ (htLt₂ : tid₂ < S.sync.numSyncThreads L cid M₀ cuts),
        (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) o₂ ⟨tid₂, htLt₂⟩))
    (hfence : a₁.async = false → a₂.async = true →
      ∀ (htLt₁ : tid₁ < S.sync.numSyncThreads L cid M₀ cuts),
        S.sync.eventTag? L cid M₀ cuts (⟨tid₁, htLt₁⟩, idx₁) = some tag₁ →
        S.HasProxyFenceBeforeEv L cid M₀ cuts a₁ t₁ iters₁ (⟨tid₁, htLt₁⟩, idx₁)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  obtain ⟨htLt₁, hev₁, hact₁, hnum₁⟩ := S.sync.eventTag?_act_num L cid M₀ cuts ht₁ hi₁
  obtain ⟨htLtM, hevM₁, hactM₁, hnumM₁⟩ := S.sync.eventTag?_act_num L cid M₀ cuts htM hiM₁
  obtain ⟨_, hevM₂, hactM₂, hnumM₂⟩ := S.sync.eventTag?_act_num L cid M₀ cuts htM hiM₂
  obtain ⟨htLt₂, hev₂, hact₂, hnum₂⟩ := S.sync.eventTag?_act_num L cid M₀ cuts ht₂ hi₂
  let c₁ : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) := (⟨tid₁, htLt₁⟩, idx₁)
  let w₁ : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) := (⟨tidM, htLtM⟩, idxM₁)
  let c₂ : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) := (⟨tidM, htLtM⟩, idxM₂)
  let w₂ : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) := (⟨tid₂, htLt₂⟩, idx₂)
  right
  have hdone₁ : S.sync.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ iters₁ c₁ := by
    refine Or.inl ⟨tag₁, hev₁, htag₁.1, ?_⟩
    cases he : a₁.engine <;> simp only [he] at htag₁ ⊢
    · exact ⟨htag₁.2.1, hrel₁, htag₁.2.2⟩
    · exact Or.inl htag₁.2
  have hStep₁' : (S.sync.syncPlan L cid M₀ cuts).num c₁ = (S.sync.syncPlan L cid M₀ cuts).num w₁ ∨
      ((∃ p, actM₁ = .waitParity o₁ p) ∧ (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) ∨
      (actM₁ = .waitRound o₁ ∧ (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) o₁ w₁.1) := by
    rcases hStep₁ with heq | hwp | ⟨hwr, hR⟩
    · exact Or.inl (by simpa [c₁, w₁, hnum₁, hnumM₁] using heq)
    · exact Or.inr (Or.inl hwp)
    · exact Or.inr (Or.inr ⟨hwr, hR htLtM⟩)
  have hStep₂' : (S.sync.syncPlan L cid M₀ cuts).num c₂ = (S.sync.syncPlan L cid M₀ cuts).num w₂ ∨
      ((∃ p, act₂ = .waitParity o₂ p) ∧ (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) ∨
      (act₂ = .waitRound o₂ ∧ (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) o₂ w₂.1) := by
    rcases hStep₂ with heq | hwp | ⟨hwr, hR⟩
    · exact Or.inl (by simpa [c₂, w₂, hnumM₂, hnum₂] using heq)
    · exact Or.inr (Or.inl hwp)
    · exact Or.inr (Or.inr ⟨hwr, hR htLt₂⟩)
  have hb₁ := DlfSummary.beforeWhen_of_tagged_events hev₁ hrel₁ hact₁ hevM₁ hcopyM₁ hactM₁ hwaitM
    (by simpa [c₁, w₁, hnum₁, hnumM₁] using hle₁) hE hStep₁'
  have hb₂ := DlfSummary.beforeWhen_of_tagged_events hevM₂ hrelM₂ hactM₂ hev₂ htag₂.2.1 hact₂ hwait₂
    (by simpa [c₂, w₂, hnumM₂, hnum₂] using hle₂) hE hStep₂'
  have hbef : (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts)
      (S.sync.memPhaseAllow L cid M₀ cuts) c₁ w₂ := by
    rcases Nat.eq_or_lt_of_le hmidLe with heq | hlt
    · subst heq
      exact hb₁.trans hb₂
    · exact (hb₁.trans (SyncModel.BeforeWhen.of_prog hlt (SyncModel.act_lt hactM₂))).trans hb₂
  exact ⟨c₁, w₂, hdone₁, ⟨tag₂, hev₂, htag₂⟩, hbef, fun ha₁ ha₂ => hfence ha₁ ha₂ htLt₁ hev₁⟩

/-- Proof-tracked pairwise shared-memory DRF obligation using `SyncHbOrdered` (`SyncModel.Before`). -/
def TrackedPairSafe (S : DrfSummary) (ms : MemSpec 𝕜)
    (params : List Param) (binding : Binding)
    (Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop) (i j : Nat) : Prop :=
  match S.sharedAccesses[i]?, S.sharedAccesses[j]? with
  | some a₁, some a₂ =>
    (a₁.write = true ∨ a₂.write = true) →
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz) (cuts : CutVal) (cid : Dim3),
      Safe L M₀ sz →
      S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
      S.sync.CutValSatisfies L M₀ cuts →
      cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          (if S.sync.usesExtEval then
            DlfSummary.evalIntExt S.sync.carriedFolds S.sync.hasIntReduce (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr
           else evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr) = some addr₁ →
          (if S.sync.usesExtEval then
            DlfSummary.evalIntExt S.sync.carriedFolds S.sync.hasIntReduce (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr
           else evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr) = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂)
  | _, _ => True

theorem trackedPairSafe_symm {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {i j : Nat} (h : S.TrackedPairSafe ms params binding Safe i j) :
    S.TrackedPairSafe ms params binding Safe j i := by
  unfold TrackedPairSafe at h ⊢
  cases ha₁ : S.sharedAccesses[i]? <;> cases ha₂ : S.sharedAccesses[j]?
  · trivial
  · trivial
  · trivial
  · rw [ha₁, ha₂] at h
    intro hw L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₂ p₂ it₂ t₁ p₁ it₁ hocc₂ hocc₁ hne
    rcases h hw.symm L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne.symm with hord | hdisj
    · exact Or.inl hord.symm
    · right
      intro addr₂ addr₁ hev₂ hev₁
      rcases hdisj addr₁ addr₂ hev₁ hev₂ with hd | hb
      · exact Or.inl (disjointMod_symm hd)
      · exact Or.inr hb.symm

/-- Proof-tracked intra-CTA shared-memory Data-Race-Freedom across all pairs `(i, j)`. -/
def TrackedSharedDRF (S : DrfSummary) (ms : MemSpec 𝕜)
    (params : List Param) (binding : Binding)
    (Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop := fun _ _ _ => True) : Prop :=
  ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length,
    S.TrackedPairSafe ms params binding Safe i j

theorem trackedSharedDRF_of_upper {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    (h : ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      S.TrackedPairSafe ms params binding Safe i j) :
    S.TrackedSharedDRF ms params binding Safe := by
  intro i hi j hj
  by_cases hij : i ≤ j
  · exact h i hi j hj hij
  · exact trackedPairSafe_symm (h j hj i hi (by omega))

/-- **Master Proof-Tracked Kernel DRF & DRF-SC Contract**:
1. Concrete `S.sync.syncModel` / `S.sync.syncPlan` is deadlock-free (`AllCtasDeadlockFree`);
2. Every pair of shared-memory accesses is ordered in `SyncModel.Before` (`SyncHbOrdered`) or byte-disjoint (`TrackedSharedDRF`);
3. Global writes satisfy `GlobalOneWriterUnder`;
4. Every valid PTX weak-memory execution graph admits a deterministic `IsSCTrace` (`PTXGraph.spokernel_ptx_drf_sc_end_to_end`). -/
def TrackedDRFUnder (S : DrfSummary) (ms : MemSpec 𝕜)
    (params : List Param) (binding : Binding)
    (Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop := fun _ _ _ => True) : Prop :=
  S.sync.AllCtasDeadlockFree ms params binding Safe ∧
  S.TrackedSharedDRF ms params binding Safe ∧
  S.GlobalOneWriterUnder ms Safe ∧
  (∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (i : ms.In sz) (cuts : CutVal) (cid : Dim3)
     {Ev Val : Type} [Fintype Ev] [DecidableEq Ev] (G : PTXGraph Ev Val),
     Safe L M₀ sz →
     S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
     (LoweredSpec.of (ms.spec sz) params binding L).pre s i M₀ →
     S.sync.CutValSatisfies L M₀ cuts →
     cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
     G.PTXValid →
     G.SyncModelEmbed (S.sync.syncModel L cid M₀ cuts) (S.sync.syncPlan L cid M₀ cuts) →
     G.SpoKernelDRFCond →
     (∃ tr : List Ev, G.IsSCTrace tr ∧
       ∀ tr' : List Ev, G.IsSCTrace tr' → ∀ b : ByteAddr, G.execTrace tr' b = G.execTrace tr b) ∧
     (∀ (r : Ev) (b : ByteAddr), G.isRead r → G.touches r b →
       ((∀ w, G.isWrite w → G.touches w b → ¬ G.baseCausality w r) ∧
         G.rf b none r ∧ G.valR r b = G.initMem b) ∨
       (∃ w : Ev, G.IsLastWriteBefore b w r ∧ G.rf b (some w) r ∧ G.valR r b = G.valW w b)))

abbrev TrackedDRF (S : DrfSummary) (ms : MemSpec 𝕜) (params : List Param) (binding : Binding) : Prop :=
  S.TrackedDRFUnder ms params binding (fun _ _ _ => True)

theorem trackedDRFUnder_of_parts {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hsh : S.TrackedSharedDRF ms params binding Safe)
    (hgl : S.GlobalOneWriterUnder ms Safe) :
    S.TrackedDRFUnder ms params binding Safe := by
  refine ⟨hdlf, hsh, hgl, ?_⟩
  intro L M₀ sz s i cuts cid Ev Val _ _ G hSafe hL hM hSpec hpre hcuts hcid hv E hsk
  have hO := (hdlf L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid).2.2.2.2.1
  exact G.spokernel_ptx_drf_sc_end_to_end hv E hO hsk

end TrackedDrf
end DrfSummary

/-! ## 3. General `DRF.Pairs` Address-Disjointness Lemmas -/

/-- Exact 1-to-1 soundness of `DRF/Pairs.lean`'s `spanRange` check: disjoint byte intervals within
`[0, modW)` are disjoint modulo `modW`. -/
theorem disjointMod_of_spanRange {modW a la b lb lo₁ hi₁ lo₂ hi₂ : Int}
    (hlo₁ : 0 ≤ lo₁) (hla : 0 < la) (ha : lo₁ ≤ a ∧ a + la - 1 ≤ hi₁) (hhi₁ : hi₁ < modW)
    (hlo₂ : 0 ≤ lo₂) (hlb : 0 < lb) (hb : lo₂ ≤ b ∧ b + lb - 1 ≤ hi₂) (hhi₂ : hi₂ < modW)
    (hsep : hi₁ < lo₂ ∨ hi₂ < lo₁) :
    DisjointMod modW a la b lb :=
  disjointMod_of_nonoverlap (by omega) hla (by omega) (by omega) hlb (by omega) (by omega)

/-- Exact 1-to-1 soundness of `DRF/Pairs.lean`'s `spanLowRange` check (`m ∣ modW`, e.g. `m = 2^16`,
`modW = 2^32`): if the residue intervals modulo `m` do not wrap past `m` and are disjoint, then the
full byte spans are disjoint modulo `modW`. -/
theorem disjointMod_of_spanLowRange {m modW a la b lb : Int}
    (hm : 0 < m) (hdvd : m ∣ modW) (hmodPos : 0 < modW)
    (hla : 0 < la) (hlb : 0 < lb)
    (haTop : a % m + la ≤ m) (hbTop : b % m + lb ≤ m)
    (hsep : a % m + la ≤ b % m ∨ b % m + lb ≤ a % m) :
    DisjointMod modW a la b lb := by
  have hstep : ∀ (x y lx ly : Int), 0 < lx → 0 < ly → x % m + lx ≤ m → y % m + ly ≤ m →
      (x % m + lx ≤ y % m ∨ y % m + ly ≤ x % m) → lx ≤ (y - x) % modW := by
    intro x y lx ly hlx hly hxTop hyTop hs
    have hrem : ((y - x) % modW) % m = (y - x) % m := Int.emod_emod_of_dvd (y - x) hdvd
    have hsub : (y - x) % m = (y % m - x % m) % m := by
      rw [Int.sub_emod]
    have hx0 : 0 ≤ x % m := Int.emod_nonneg x (by omega)
    have hy0 : 0 ≤ y % m := Int.emod_nonneg y (by omega)
    have hge0 : 0 ≤ (y - x) % modW := Int.emod_nonneg (y - x) (by omega)
    have hle : ((y - x) % modW) % m ≤ (y - x) % modW := by
      have hq : 0 ≤ ((y - x) % modW) / m := Int.ediv_nonneg hge0 (by omega)
      have hdm : m * (((y - x) % modW) / m) + ((y - x) % modW) % m = (y - x) % modW :=
        Int.mul_ediv_add_emod ((y - x) % modW) m
      nlinarith
    rcases hs with hxy | hyx
    · have h1 : (y % m - x % m) % m = y % m - x % m := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · have h1 : (y % m - x % m + m * 1) % m = (y % m - x % m) % m :=
        Int.add_mul_emod_self_left (y % m - x % m) m 1
      rw [mul_one] at h1
      have h2 : (y % m - x % m + m) % m = y % m - x % m + m := Int.emod_eq_of_lt (by omega) (by omega)
      omega
  exact ⟨hstep a b la lb hla hlb haTop hbTop hsep,
         hstep b a lb la hlb hla hbTop haTop hsep.symm⟩

/-- General linear stride partition (`base + stride * idx + off` for `0 ≤ idx < cap` and
`0 ≤ off`, `off + len ≤ stride`): distinct indices produce disjoint byte spans modulo `modW`. -/
theorem disjointMod_of_linearStride {modW base stride idx₁ idx₂ off₁ off₂ la lb cap : Int}
    (hstr : 0 < stride) (hla : 0 < la) (hlb : 0 < lb)
    (hi₁ : 0 ≤ idx₁ ∧ idx₁ < cap) (hi₂ : 0 ≤ idx₂ ∧ idx₂ < cap) (hne : idx₁ ≠ idx₂)
    (ho₁ : 0 ≤ off₁ ∧ off₁ + la ≤ stride) (ho₂ : 0 ≤ off₂ ∧ off₂ + lb ≤ stride)
    (hcap : stride * cap ≤ modW) :
    DisjointMod modW ((base + (stride * idx₁ + off₁)) % modW) la
                     ((base + (stride * idx₂ + off₂)) % modW) lb := by
  apply disjointMod_add_base
  apply disjointMod_of_nonoverlap
  · nlinarith
  · exact hla
  · have : stride * idx₁ + stride ≤ stride * cap := by
      have : idx₁ + 1 ≤ cap := by omega
      nlinarith
    omega
  · nlinarith
  · exact hlb
  · have : stride * idx₂ + stride ≤ stride * cap := by
      have : idx₂ + 1 ≤ cap := by omega
      nlinarith
    omega
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have : stride * (idx₁ + 1) ≤ stride * idx₂ := by nlinarith
      nlinarith
    · right
      have : stride * (idx₂ + 1) ≤ stride * idx₁ := by nlinarith
      nlinarith

/-! ## 4. General `DlfSummary` → `bar.sync 0` + `cp.async` Proof-Tracking Bridge -/

/-- Pure structural substitution of `Var.iter 0` by `rep` (`SymTerm.rec`, reducible in `decide`). -/
def substIter0Term (rep : SymTerm) : SymTerm → SymTerm
  | .const z => .const z
  | .var (.iter 0) => rep
  | .var v => .var v
  | .unknown => .unknown
  | .app1 f a => .app1 f (substIter0Term rep a)
  | .app2 f a b => .app2 f (substIter0Term rep a) (substIter0Term rep b)
  | .app3 f a b c => .app3 f (substIter0Term rep a) (substIter0Term rep b) (substIter0Term rep c)

/-- Pure structural shift of `Var.iter 0` by `delta` (`SymTerm.rec`, reducible in `decide`). -/
def shiftIter0Term (delta : ℤ) : SymTerm → SymTerm
  | .const z => .const z
  | .var (.iter 0) =>
    if delta == 0 then .var (.iter 0)
    else .app2 (.zbin .add .int) (.var (.iter 0)) (.const delta)
  | .var v => .var v
  | .unknown => .unknown
  | .app1 f a => .app1 f (shiftIter0Term delta a)
  | .app2 f a b => .app2 f (shiftIter0Term delta a) (shiftIter0Term delta b)
  | .app3 f a b c => .app3 f (shiftIter0Term delta a) (shiftIter0Term delta b) (shiftIter0Term delta c)

/-- Whether an `Fn3` constructor evaluates without binding/querying `env` (`selp`, `madLo`, etc.). -/
def isNoEnvFn3 : Fn3 → Bool
  | .wgElemOf .. | .familyReadOf .. | .reduce .. | .substHoles .. => false
  | _ => true

/-- Whether `SymTerm` contains no `Var.iter _` variable (invariant under loop-iteration bindings). -/
def noIterVar : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.iter _) => false
  | .var _ => true
  | .app1 _ a => noIterVar a
  | .app2 _ a b => noIterVar a && noIterVar b
  | .app3 f a b c => isNoEnvFn3 f && noIterVar a && noIterVar b && noIterVar c

/-- Whether `shiftIter0Term` is exact on `SymTerm` (contains no env-capturing `Fn3` binders). -/
def shiftIter0Safe : SymTerm → Bool
  | .const _ | .var _ | .unknown => true
  | .app1 _ a => shiftIter0Safe a
  | .app2 _ a b => shiftIter0Safe a && shiftIter0Safe b
  | .app3 f a b c => isNoEnvFn3 f && shiftIter0Safe a && shiftIter0Safe b && shiftIter0Safe c

/-- Complementary integer comparison predicate (`eq ↔ ne`, `lt ↔ ge`, `le ↔ gt`). -/
private def cmpIntNeg : Cmp → Option Cmp
  | .eq => some .ne | .ne => some .eq
  | .lt => some .ge | .ge => some .lt
  | .le => some .gt | .gt => some .le
  | _ => none

/-- Exact syntactic match or integer comparison complement (`setp c' ↔ pnot (setp c)`). -/
def symTermEqOrCmpNeg (w g : SymTerm) : Bool :=
  symTermEq w g ||
  match w, g with
  | .app2 (.setp c' ty') a' b', .app1 .pnot (.app2 (.setp c ty) a b) =>
    cmpIntNeg c == some c' && ty' == ty && symTermEq a' a && symTermEq b' b
  | .app1 .pnot (.app2 (.setp c' ty') a' b'), .app2 (.setp c ty) a b =>
    cmpIntNeg c == some c' && ty' == ty && symTermEq a' a && symTermEq b' b
  | _, _ => false

/-- Structural conjunction-clause lookup (`w = some 1 → g = some 1`), structural in `w` for `decide`. -/
def guardImpliesAtom (w g : SymTerm) : Bool :=
  match w with
  | .app2 (.pbin .and) w₁ w₂ =>
    if symTermEq (.app2 (.pbin .and) w₁ w₂) g then true
    else guardImpliesAtom w₁ g || guardImpliesAtom w₂ g
  | w => symTermEqOrCmpNeg w g

/-- Pure structural conjunction entailment (`w = some 1 → g = some 1`), structural in `g` for `decide`. -/
def guardImplies (w : SymTerm) : SymTerm → Bool
  | .const c => if c == 1 then true else guardImpliesAtom w (.const c)
  | .app2 (.pbin .and) g₁ g₂ =>
    if symTermEq w (.app2 (.pbin .and) g₁ g₂) then true
    else guardImplies w g₁ && guardImplies w g₂
  | g => guardImpliesAtom w g

/-- Pure structural check that guard `w` entails `d ≤ Var.iter 0`. -/
def guardImpliesLe (d : Nat) : SymTerm → Bool
  | .app2 (.zcmp .le) (.const c) (.var (.iter 0)) => decide (c = Int.ofNat d)
  | .app2 (.pbin .and) w₁ w₂ => guardImpliesLe d w₁ || guardImpliesLe d w₂
  | _ => false

/-- Match canonical top-level `cpSlotTerm`: `((const cpIdx) * 1024) + tid` with `0 ≤ cpIdx < maxCp`. -/
def matchCpSlotConst (maxCp : Nat) : SymTerm → Option Nat
  | .app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int) (.const cpIdx) (.const 1024))
      (.var .tid) =>
    if 0 ≤ cpIdx && cpIdx.toNat < maxCp then some cpIdx.toNat else none
  | _ => none

/-- Match canonical loop `cpSlotTerm`: `(((iter 0 * maxCp) + cpIdx) * 1024) + tid`. -/
def matchCpSlotIter0 (maxCp : Nat) : SymTerm → Option Nat
  | .app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int)
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int) (.var (.iter 0)) (.const m))
          (.const cpIdx))
        (.const 1024))
      (.var .tid) =>
    if m == Int.ofNat maxCp && 0 ≤ cpIdx && cpIdx.toNat < maxCp then some cpIdx.toNat else none
  | _ => none

/-- Match canonical shifted loop `cpSlotTerm`: `((((iter 0 - d) * maxCp) + cpIdx) * 1024) + tid`. -/
def matchCpSlotIter0Sub (maxCp : Nat) : SymTerm → Option (Nat × Nat)
  | .app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int)
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int)
            (.app2 (.zbin .sub .int) (.var (.iter 0)) (.const d))
            (.const m))
          (.const cpIdx))
        (.const 1024))
      (.var .tid) =>
    if m == Int.ofNat maxCp && 0 < d && 0 ≤ cpIdx && cpIdx.toNat < maxCp then
      some (cpIdx.toNat, d.toNat)
    else none
  | _ => none

/-- Match generic loop `cpSlotTerm`: `(((kTerm * maxCp) + cpIdx) * 1024) + tid`. -/
def matchCpSlotTerm (maxCp : Nat) : SymTerm → Option (Nat × SymTerm)
  | .app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int)
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int) kTerm (.const m))
          (.const cpIdx))
        (.const 1024))
      (.var .tid) =>
    if m == Int.ofNat maxCp && 0 ≤ cpIdx && cpIdx.toNat < maxCp then
      some (cpIdx.toNat, kTerm)
    else none
  | _ => none

/-- Pure structural shift of `Var.iter 1` by `delta` (`SymTerm.rec`, reducible in `decide`). -/
def shiftIter1Term (delta : ℤ) : SymTerm → SymTerm
  | .const z => .const z
  | .var (.iter 1) =>
    if delta == 0 then .var (.iter 1)
    else .app2 (.zbin .add .int) (.var (.iter 1)) (.const delta)
  | .var v => .var v
  | .unknown => .unknown
  | .app1 f a => .app1 f (shiftIter1Term delta a)
  | .app2 f a b => .app2 f (shiftIter1Term delta a) (shiftIter1Term delta b)
  | .app3 f a b c => .app3 f (shiftIter1Term delta a) (shiftIter1Term delta b) (shiftIter1Term delta c)

/-- Whether `SymTerm` contains no `Var.iter 1` variable (invariant under inner loop iteration bindings). -/
def noIter1Var : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.iter 1) => false
  | .var _ => true
  | .app1 _ a => noIter1Var a
  | .app2 _ a b => noIter1Var a && noIter1Var b
  | .app3 f a b c => isNoEnvFn3 f && noIter1Var a && noIter1Var b && noIter1Var c

/-- Pure structural check that guard `w` entails `d ≤ Var.iter 1`. -/
def guardImpliesLeIter1 (d : Nat) : SymTerm → Bool
  | .app2 (.zcmp .le) (.const c) (.var (.iter 1)) => decide (c = Int.ofNat d)
  | .app2 (.pbin .and) w₁ w₂ => guardImpliesLeIter1 d w₁ || guardImpliesLeIter1 d w₂
  | _ => false

/-- Match canonical nested depth-1 `cpSlotTerm`: `((((iter 0 * tr1 + iter 1) * maxCp) + cpIdx) * 1024) + tid`. -/
def matchCpSlotIter01 (maxCp : Nat) (tr1 : SymTerm) : SymTerm → Option Nat
  | .app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int)
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int)
            (.app2 (.zbin .add .int)
              (.app2 (.zbin .mul .int) (.var (.iter 0)) tr)
              (.var (.iter 1)))
            (.const m))
          (.const cpIdx))
        (.const 1024))
      (.var .tid) =>
    if symTermEq tr tr1 && m == Int.ofNat maxCp && 0 ≤ cpIdx && cpIdx.toNat < maxCp then
      some cpIdx.toNat
    else none
  | _ => none

/-- Match canonical shifted nested depth-1 `cpSlotTerm`:
`((((iter 0 * tr1 + (iter 1 - d)) * maxCp) + cpIdx) * 1024) + tid`. -/
def matchCpSlotIter01Sub (maxCp : Nat) (tr1 : SymTerm) : SymTerm → Option (Nat × Nat)
  | .app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int)
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int)
            (.app2 (.zbin .add .int)
              (.app2 (.zbin .mul .int) (.var (.iter 0)) tr)
              (.app2 (.zbin .sub .int) (.var (.iter 1)) (.const d)))
            (.const m))
          (.const cpIdx))
        (.const 1024))
      (.var .tid) =>
    if symTermEq tr tr1 && m == Int.ofNat maxCp && 0 < d && 0 ≤ cpIdx && cpIdx.toNat < maxCp then
      some (cpIdx.toNat, d.toNat)
    else none
  | _ => none

/-- Fuel-bounded structural helper for `inferMaxCpItems` (reducible in `decide`). -/
def inferMaxCpItemsGo : Nat → List SyncItemSummary → Nat
  | 0, _ => 1
  | _, [] => 1
  | fuel + 1, .op _ _ _ (.cpIssue sl _) _ :: rest =>
    let cur := match sl with
      | .app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int)
            (.app2 (.zbin .add .int)
              (.app2 (.zbin .mul .int) _ (.const m))
              (.const cpIdx))
            (.const 1024))
          (.var .tid) => max m.toNat (cpIdx.toNat + 1)
      | .app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int) (.const cpIdx) (.const 1024))
          (.var .tid) => cpIdx.toNat + 1
      | _ => 1
    max cur (inferMaxCpItemsGo fuel rest)
  | fuel + 1, .loop _ _ _ _ _ _ body :: rest =>
    max (inferMaxCpItemsGo fuel body) (inferMaxCpItemsGo fuel rest)
  | fuel + 1, _ :: rest => inferMaxCpItemsGo fuel rest

/-- Infer `maxCp` for a group's `cpIssue` items from its slot expressions (≥ 1 and > every `cpIdx`). -/
def inferMaxCpItems (items : List SyncItemSummary) : Nat :=
  inferMaxCpItemsGo 256 items

/-- Recursive skeleton of CTA-uniform `bar.sync 0` operations inside a group at arbitrary loop
nesting depth (ignoring `warpCollective` and `cpIssue`/`cpWait`). -/
inductive Bar0SkelItem where
  | bar (guard : SymTerm)
  | loop (depth : Nat) (guard trips : SymTerm) (body : List Bar0SkelItem)
  deriving Inhabited

def bar0SkelEqGo : Nat → List Bar0SkelItem → List Bar0SkelItem → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | fuel + 1, .bar g₁ :: xs, .bar g₂ :: ys =>
    symTermEq g₁ g₂ && bar0SkelEqGo fuel xs ys
  | fuel + 1, .loop d₁ g₁ t₁ b₁ :: xs, .loop d₂ g₂ t₂ b₂ :: ys =>
    d₁ == d₂ && symTermEq g₁ g₂ && symTermEq t₁ t₂ && bar0SkelEqGo fuel b₁ b₂ && bar0SkelEqGo fuel xs ys
  | _ + 1, _, _ => false

def bar0SkelEq (sk₁ sk₂ : List Bar0SkelItem) : Bool :=
  bar0SkelEqGo 256 sk₁ sk₂

def extractBar0SkelGo (ntid : Nat) : Nat → List SyncItemSummary → Option (List Bar0SkelItem)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, .op _ _ g (.barSync 0 cnt?) _ :: rest =>
    if isCtaUniformTerm g && cnt?.all (· == ntid) then
      (extractBar0SkelGo ntid fuel rest).map (.bar g :: ·)
    else none
  | fuel + 1, .op _ _ _ (.warpCollective _ _) _ :: rest
  | fuel + 1, .op _ _ _ (.cpIssue _ _) _ :: rest
  | fuel + 1, .op _ _ _ (.cpWait _) _ :: rest =>
    extractBar0SkelGo ntid fuel rest
  | fuel + 1, .loop d _ _ lg trips _ body :: rest =>
    if DlfSummary.itemsNoBarSync body then
      extractBar0SkelGo ntid fuel rest
    else
      match extractBar0SkelGo ntid fuel body with
      | none => none
      | some [] => extractBar0SkelGo ntid fuel rest
      | some bSkel =>
        if isCtaUniformTerm lg && isCtaUniformTerm trips then
          (extractBar0SkelGo ntid fuel rest).map (.loop d lg trips bSkel :: ·)
        else none
  | _ + 1, _ :: _ => none

def extractBar0Skel (ntid : Nat) (items : List SyncItemSummary) : Option (List Bar0SkelItem) :=
  extractBar0SkelGo ntid 256 items

/-- Collect all `cpIssue`s inside a nested depth-1 loop body, verifying unique `cpIdx < maxCp`
disjoint from `seenCps`. -/
def collectInnerLoopCpIssues (maxCp : Nat) (tr1 : SymTerm) (seenCps : List Nat) :
    List SyncItemSummary → Option (List (Nat × SymTerm) × List Nat)
  | [] => some ([], seenCps)
  | .op _ _ g (.cpIssue sl gr) _ :: rest =>
    if symTermEq sl gr then
      match matchCpSlotIter01 maxCp tr1 sl with
      | some cpIdx =>
        if !seenCps.contains cpIdx then
          (collectInnerLoopCpIssues maxCp tr1 (cpIdx :: seenCps) rest).map fun (iss, seen') =>
            ((cpIdx, g) :: iss, seen')
        else none
      | none => none
    else none
  | .op _ _ _ (.barSync 0 _) _ :: rest
  | .op _ _ _ (.warpCollective _ _) _ :: rest
  | .op _ _ _ (.cpWait _) _ :: rest =>
    collectInnerLoopCpIssues maxCp tr1 seenCps rest
  | .loop _ _ _ _ _ _ body :: rest =>
    if DlfSummary.itemsNoBarSync body then collectInnerLoopCpIssues maxCp tr1 seenCps rest else none
  | _ :: _ => none

/-- Verify every `cpWait` inside a nested depth-1 loop body matches a straight `cpIssue`, an
earlier outer-iteration (`depth = 0`) `cpIssue` in `outerPfxIss`, an earlier same-inner-iteration
`cpIssue`, or a `later d > 0` `cpIssue` in the same inner loop body. -/
def checkInnerLoopBodyCpWaits (maxCp ntid : Nat) (tr1 : SymTerm)
    (straightIss : List (Nat × SymTerm))
    (outerPfxIss : List (Nat × SymTerm))
    (innerLoopIss : List (Nat × SymTerm)) :
    List (Nat × SymTerm) → List SyncItemSummary → Bool
  | _, [] => true
  | pfxIss, .op _ _ g (.cpIssue sl _) _ :: rest =>
    match matchCpSlotIter01 maxCp tr1 sl with
    | some cpIdx => checkInnerLoopBodyCpWaits maxCp ntid tr1 straightIss outerPfxIss innerLoopIss ((cpIdx, g) :: pfxIss) rest
    | none => false
  | pfxIss, .op _ _ g (.cpWait gr) _ :: rest =>
    let okStraight := match matchCpSlotConst maxCp gr with
      | some cpIdx => straightIss.any (fun (c, gIss) => c == cpIdx && noIterVar gIss && guardImplies g gIss)
      | none => false
    let okOuterPfx := match matchCpSlotIter0 maxCp gr with
      | some cpIdx => outerPfxIss.any (fun (c, gIss) => c == cpIdx && noIter1Var gIss && guardImplies g gIss)
      | none => false
    let okSameInner := match matchCpSlotIter01 maxCp tr1 gr with
      | some cpIdx => pfxIss.any (fun (c, gIss) => c == cpIdx && guardImplies g gIss)
      | none => false
    let okPrevInner := match matchCpSlotIter01Sub maxCp tr1 gr with
      | some (cpIdx, delta) =>
        decide (0 < delta) && guardImpliesLeIter1 delta g &&
        innerLoopIss.any (fun (c, gIss) => c == cpIdx && shiftIter0Safe gIss && guardImplies g (shiftIter1Term (-Int.ofNat delta) gIss))
      | none => false
    (okStraight || okOuterPfx || okSameInner || okPrevInner) &&
      checkInnerLoopBodyCpWaits maxCp ntid tr1 straightIss outerPfxIss innerLoopIss pfxIss rest
  | pfxIss, .op _ _ g (.barSync 0 cnt?) _ :: rest =>
    isCtaUniformTerm g && cnt?.all (· == ntid) &&
      checkInnerLoopBodyCpWaits maxCp ntid tr1 straightIss outerPfxIss innerLoopIss pfxIss rest
  | pfxIss, .op _ _ _ (.warpCollective _ _) _ :: rest =>
    checkInnerLoopBodyCpWaits maxCp ntid tr1 straightIss outerPfxIss innerLoopIss pfxIss rest
  | pfxIss, .loop _ _ _ _ _ _ body :: rest =>
    DlfSummary.itemsNoBarSync body &&
      checkInnerLoopBodyCpWaits maxCp ntid tr1 straightIss outerPfxIss innerLoopIss pfxIss rest
  | _, _ :: _ => false

/-- Collect all `cpIssue`s inside a depth-0 loop body (including nested depth-1 loops with
`noIterVar` trip count), returning `(outerLoopIss, innerCpTrips, seen')`. -/
def collectLoopCpIssues (maxCp : Nat) (seenCps : List Nat) :
    List SyncItemSummary → Option (List (Nat × SymTerm) × List (Nat × SymTerm) × List Nat)
  | [] => some ([], [], seenCps)
  | .op _ _ g (.cpIssue sl gr) _ :: rest =>
    if symTermEq sl gr then
      match matchCpSlotIter0 maxCp sl with
      | some cpIdx =>
        if !seenCps.contains cpIdx then
          (collectLoopCpIssues maxCp (cpIdx :: seenCps) rest).map fun (iss, inn, seen') =>
            ((cpIdx, g) :: iss, inn, seen')
        else none
      | none => none
    else none
  | .op _ _ _ (.barSync 0 _) _ :: rest
  | .op _ _ _ (.warpCollective _ _) _ :: rest
  | .op _ _ _ (.cpWait _) _ :: rest =>
    collectLoopCpIssues maxCp seenCps rest
  | .loop d _ _ _ tr1 _ body :: rest =>
    if DlfSummary.itemsNoBarSync body then collectLoopCpIssues maxCp seenCps rest
    else if d == 1 && noIterVar tr1 then
      match collectInnerLoopCpIssues maxCp tr1 seenCps body with
      | some (innerIss, seen1) =>
        (collectLoopCpIssues maxCp seen1 rest).map fun (iss, inn, seen') =>
          (iss, innerIss.map (fun (c, _) => (c, tr1)) ++ inn, seen')
      | none => none
    else none
  | _ :: _ => none

/-- Verify every `cpWait` inside a depth-0 loop body (and any nested depth-1 loop) matches an
earlier `cpIssue`. -/
def checkLoopBodyCpWaits (maxCp ntid : Nat)
    (straightIss : List (Nat × SymTerm))
    (prevLoops : List (SymTerm × SymTerm × List (Nat × SymTerm)))
    (loopIss : List (Nat × SymTerm)) :
    List (Nat × SymTerm) → List SyncItemSummary → Bool
  | _, [] => true
  | pfxIss, .op _ _ g (.cpIssue sl _) _ :: rest =>
    match matchCpSlotIter0 maxCp sl with
    | some cpIdx => checkLoopBodyCpWaits maxCp ntid straightIss prevLoops loopIss ((cpIdx, g) :: pfxIss) rest
    | none => false
  | pfxIss, .op _ _ g (.cpWait gr) _ :: rest =>
    let okStraight := match matchCpSlotConst maxCp gr with
      | some cpIdx => straightIss.any (fun (c, gIss) => c == cpIdx && noIterVar gIss && guardImplies g gIss)
      | none => false
    let okSameIter := match matchCpSlotIter0 maxCp gr with
      | some cpIdx => pfxIss.any (fun (c, gIss) => c == cpIdx && guardImplies g gIss)
      | none => false
    let okPrevIter := match matchCpSlotIter0Sub maxCp gr with
      | some (cpIdx, delta) =>
        decide (0 < delta) && guardImpliesLe delta g &&
        loopIss.any (fun (c, gIss) => c == cpIdx && shiftIter0Safe gIss && guardImplies g (shiftIter0Term (-Int.ofNat delta) gIss))
      | none => false
    let okPrevLoop := match matchCpSlotTerm maxCp gr with
      | some (cpIdx, kTerm) =>
        prevLoops.any fun (lg₁, trips₁, loopIss₁) =>
          noIterVar lg₁ && noIterVar trips₁ &&
          symTermEq kTerm (.app2 (.zbin .sub .int) trips₁ (.const 1)) &&
          guardImplies g lg₁ &&
          guardImplies g (.app2 (.zcmp .lt) (.const 0) trips₁) &&
          loopIss₁.any fun (c, gIss) =>
            c == cpIdx && shiftIter0Safe gIss && guardImplies g (substIter0Term kTerm gIss)
      | none => false
    (okStraight || okSameIter || okPrevIter || okPrevLoop) &&
      checkLoopBodyCpWaits maxCp ntid straightIss prevLoops loopIss pfxIss rest
  | pfxIss, .op _ _ g (.barSync 0 cnt?) _ :: rest =>
    isCtaUniformTerm g && cnt?.all (· == ntid) &&
      checkLoopBodyCpWaits maxCp ntid straightIss prevLoops loopIss pfxIss rest
  | pfxIss, .op _ _ _ (.warpCollective _ _) _ :: rest =>
    checkLoopBodyCpWaits maxCp ntid straightIss prevLoops loopIss pfxIss rest
  | pfxIss, .loop d _ _ _ tr1 _ body :: rest =>
    if DlfSummary.itemsNoBarSync body then
      checkLoopBodyCpWaits maxCp ntid straightIss prevLoops loopIss pfxIss rest
    else if d == 1 && noIterVar tr1 then
      match collectInnerLoopCpIssues maxCp tr1 [] body with
      | some (innerIss, _) =>
        checkInnerLoopBodyCpWaits maxCp ntid tr1 straightIss pfxIss innerIss [] body &&
          checkLoopBodyCpWaits maxCp ntid straightIss prevLoops loopIss pfxIss rest
      | none => false
    else false
  | _, _ :: _ => false

/-- Check top-level items of one thread group for well-formed `bar.sync 0` + `cp.async`. -/
def checkGroupCpAsyncGo (maxCp ntid : Nat) :
    List Nat → List (Nat × SymTerm) → List (SymTerm × SymTerm × List (Nat × SymTerm)) →
    List SyncItemSummary → Bool
  | _, _, _, [] => true
  | seenCps, straightIss, prevLoops, .op _ _ g (.barSync 0 cnt?) _ :: rest =>
    isCtaUniformTerm g && cnt?.all (· == ntid) &&
      checkGroupCpAsyncGo maxCp ntid seenCps straightIss prevLoops rest
  | seenCps, straightIss, prevLoops, .op _ _ _ (.warpCollective _ _) _ :: rest =>
    checkGroupCpAsyncGo maxCp ntid seenCps straightIss prevLoops rest
  | seenCps, straightIss, prevLoops, .op _ _ g (.cpIssue sl gr) _ :: rest =>
    if symTermEq sl gr then
      match matchCpSlotConst maxCp sl with
      | some cpIdx =>
        if !seenCps.contains cpIdx then
          checkGroupCpAsyncGo maxCp ntid (cpIdx :: seenCps) ((cpIdx, g) :: straightIss) prevLoops rest
        else false
      | none => false
    else false
  | seenCps, straightIss, prevLoops, .op _ _ g (.cpWait gr) _ :: rest =>
    let ok := match matchCpSlotConst maxCp gr with
      | some cpIdx => straightIss.any (fun (c, gIss) => c == cpIdx && guardImplies g gIss)
      | none => false
    ok && checkGroupCpAsyncGo maxCp ntid seenCps straightIss prevLoops rest
  | seenCps, straightIss, prevLoops, .loop d _ _ lg trips _ body :: rest =>
    if DlfSummary.itemsNoBarSync body then
      checkGroupCpAsyncGo maxCp ntid seenCps straightIss prevLoops rest
    else if d == 0 then
      match collectLoopCpIssues maxCp seenCps body with
      | some (loopIss, _, seen') =>
        checkLoopBodyCpWaits maxCp ntid straightIss prevLoops loopIss [] body &&
          checkGroupCpAsyncGo maxCp ntid seen' straightIss ((lg, trips, loopIss) :: prevLoops) rest
      | none => false
    else false
  | _, _, _, _ :: _ => false

/-- General computable DLF checker for CTA-wide `bar.sync 0` + per-thread `cp.async` (`cpIssue`/`cpWait`)
synchronization summaries (covering in-round and cross-barrier prefetched pipelines). -/
def DlfSummary.checkBarSyncCpAsync (S : DlfSummary) : Bool :=
  (!S.dynamicCopyWg && !S.usesExtEval && !S.explicitWarpSync) &&
  decide (0 < S.ntid) &&
  decide (S.ntid ≤ 1024) &&
  S.objects.isEmpty &&
  S.hasDynamicObjects &&
  (List.range S.ntid).all (fun t => (S.groups.find? (fun g => g.threads.contains t)).isSome) &&
  match S.groups with
  | [] => true
  | g0 :: rest =>
    match extractBar0Skel S.ntid g0.items with
    | none => false
    | some skel0 =>
      let checkOne (g : SyncGroupSummary) : Bool :=
        let maxCp := inferMaxCpItems g.items
        (match extractBar0Skel S.ntid g.items with
         | some skel => bar0SkelEq skel skel0
         | none => false) &&
        checkGroupCpAsyncGo maxCp S.ntid [] [] [] g.items
      checkOne g0 && rest.all checkOne

section BarSyncCpAsyncProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem fn2_evalVal_env_congr {env₁ env₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    (hnonIter : ∀ v, (∀ d, v ≠ .iter d) → env₁ v = env₂ v)
    (f : Fn2) (u v : Val 𝕜) :
    Fn2.evalVal env₁ M₀ f u v = Fn2.evalVal env₂ M₀ f u v := by
  cases f with
  | initElem tr w =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal, TensorRef.cell]
    cases tr <;> simp [hnonIter]
  | carried s c i =>
    cases u <;> cases v <;> try rfl
    exact hnonIter _ (by intro d h; cases h)
  | cutValue s w =>
    cases u <;> cases v <;> try rfl
    exact hnonIter _ (by intro d h; cases h)
  | readOf g s j =>
    cases u <;> cases v <;> try rfl
    exact hnonIter _ (by intro d h; cases h)
  | _ => cases u <;> cases v <;> rfl

private theorem evalVal_noIterVar {env₁ env₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    (hnonIter : ∀ v, (∀ d, v ≠ .iter d) → env₁ v = env₂ v) :
    ∀ {x : SymTerm}, noIterVar x = true → x.evalVal env₁ M₀ = x.evalVal env₂ M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, hv => by
    cases v with
    | iter _ => simp [noIterVar] at hv
    | _ => exact hnonIter _ (by intro d h; cases h)
  | .app1 f a, h => by
    simp only [noIterVar] at h
    simp only [SymTerm.evalVal, evalVal_noIterVar M₀ hnonIter h]
  | .app2 f a b, h => by
    simp only [noIterVar, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal, evalVal_noIterVar M₀ hnonIter h.1, evalVal_noIterVar M₀ hnonIter h.2]
    cases a.evalVal env₂ M₀ <;> cases b.evalVal env₂ M₀ <;> try rfl
    exact fn2_evalVal_env_congr M₀ hnonIter f _ _
  | .app3 f a b c, h => by
    simp only [noIterVar, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    cases f <;> try simp [isNoEnvFn3] at hf
    all_goals simp only [SymTerm.evalVal, evalVal_noIterVar M₀ hnonIter ha,
      evalVal_noIterVar M₀ hnonIter hb, evalVal_noIterVar M₀ hnonIter hc]

theorem evalInt_noIterVar {env : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {x : SymTerm} (h : noIterVar x = true) :
    evalInt (iterListEnv env iters) M₀ x = evalInt env M₀ x := by
  have hcongr : ∀ v, (∀ d, v ≠ .iter d) → iterListEnv env iters v = env v := by
    intro v hv
    cases v with
    | iter d => exact absurd rfl (hv d)
    | _ => rfl
  simp [evalInt, evalVal_noIterVar M₀ hcongr h]

private theorem evalVal_shiftIter0Term (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {k d : Nat} (hdk : d ≤ k) :
    ∀ {x : SymTerm}, shiftIter0Safe x = true →
      (shiftIter0Term (-Int.ofNat d) x).evalVal (iterListEnv env ((0, k) :: iters)) M₀ =
        x.evalVal (iterListEnv env ((0, k - d) :: iters)) M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, _ => by
    cases v with
    | iter idx =>
      cases idx with
      | zero =>
        simp only [shiftIter0Term]
        by_cases hd0 : (-Int.ofNat d == 0) = true
        · have hd : d = 0 := by
            simp only [beq_iff_eq] at hd0
            change -(d : ℤ) = 0 at hd0; omega
          subst hd
          simp [SymTerm.evalVal, iterListEnv]
        · have hd0f : (-Int.ofNat d == 0) = false := Bool.eq_false_iff.mpr hd0
          simp only [hd0f, Bool.false_eq_true, ↓reduceIte, SymTerm.evalVal, iterListEnv, List.lookup,
            beq_self_eq_true, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, ZBin.evalInt,
            ZTy.holds, Bool.and_self, Bool.not_true, Option.map_some, Option.some.injEq, Val.int.injEq]
          change (k : ℤ) + -(d : ℤ) = ((k - d : Nat) : ℤ)
          omega
      | succ idx' =>
        simp [shiftIter0Term, SymTerm.evalVal, iterListEnv, List.lookup]
    | _ => rfl
  | .app1 f a, h => by
    simp only [shiftIter0Safe] at h
    simp only [shiftIter0Term, SymTerm.evalVal, evalVal_shiftIter0Term env M₀ iters hdk h]
  | .app2 f a b, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    have hnonIter : ∀ v, (∀ idx, v ≠ .iter idx) →
        iterListEnv env ((0, k) :: iters) v = iterListEnv env ((0, k - d) :: iters) v := by
      intro v hv
      cases v with
      | iter idx => exact absurd rfl (hv idx)
      | _ => rfl
    simp only [shiftIter0Term, SymTerm.evalVal,
      evalVal_shiftIter0Term env M₀ iters hdk h.1, evalVal_shiftIter0Term env M₀ iters hdk h.2]
    cases a.evalVal (iterListEnv env ((0, k - d) :: iters)) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (iterListEnv env ((0, k - d) :: iters)) M₀ with
      | none => rfl
      | some vb =>
        exact fn2_evalVal_env_congr M₀ hnonIter f va vb
  | .app3 f a b c, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    cases f <;> try simp [isNoEnvFn3] at hf
    all_goals simp only [shiftIter0Term, SymTerm.evalVal,
      evalVal_shiftIter0Term env M₀ iters hdk ha,
      evalVal_shiftIter0Term env M₀ iters hdk hb,
      evalVal_shiftIter0Term env M₀ iters hdk hc]

theorem evalInt_shiftIter0Term (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {k d : Nat} (hdk : d ≤ k) {x : SymTerm} (hx : shiftIter0Safe x = true) :
    evalInt (iterListEnv env ((0, k) :: iters)) M₀ (shiftIter0Term (-Int.ofNat d) x) =
      evalInt (iterListEnv env ((0, k - d) :: iters)) M₀ x := by
  unfold evalInt
  rw [evalVal_shiftIter0Term env M₀ iters hdk hx]

private theorem evalVal_substIter0Term (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {rep : SymTerm} {k₀ : Nat}
    (hrep : rep.evalVal (iterListEnv env iters) M₀ = some (.int (k₀ : ℤ))) :
    ∀ {x : SymTerm}, shiftIter0Safe x = true →
      (substIter0Term rep x).evalVal (iterListEnv env iters) M₀ =
        x.evalVal (iterListEnv env ((0, k₀) :: iters)) M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, _ => by
    cases v with
    | iter idx =>
      cases idx with
      | zero => simp [substIter0Term, hrep, SymTerm.evalVal, iterListEnv, List.lookup]
      | succ idx' => simp [substIter0Term, SymTerm.evalVal, iterListEnv, List.lookup]
    | _ => rfl
  | .app1 f a, h => by
    simp only [shiftIter0Safe] at h
    simp only [substIter0Term, SymTerm.evalVal, evalVal_substIter0Term env M₀ iters hrep h]
  | .app2 f a b, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    have hnonIter : ∀ v, (∀ idx, v ≠ .iter idx) →
        iterListEnv env iters v = iterListEnv env ((0, k₀) :: iters) v := by
      intro v hv; cases v with | iter idx => exact absurd rfl (hv idx) | _ => rfl
    simp only [substIter0Term, SymTerm.evalVal,
      evalVal_substIter0Term env M₀ iters hrep h.1, evalVal_substIter0Term env M₀ iters hrep h.2]
    cases a.evalVal (iterListEnv env ((0, k₀) :: iters)) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (iterListEnv env ((0, k₀) :: iters)) M₀ with
      | none => rfl
      | some vb => exact fn2_evalVal_env_congr M₀ hnonIter f va vb
  | .app3 f a b c, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    cases f <;> try simp [isNoEnvFn3] at hf
    all_goals simp only [substIter0Term, SymTerm.evalVal,
      evalVal_substIter0Term env M₀ iters hrep ha,
      evalVal_substIter0Term env M₀ iters hrep hb,
      evalVal_substIter0Term env M₀ iters hrep hc]

theorem evalInt_substIter0Term (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {rep : SymTerm} {k₀ : Nat}
    (hrep : evalInt (iterListEnv env iters) M₀ rep = some (k₀ : ℤ))
    {x : SymTerm} (hx : shiftIter0Safe x = true) :
    evalInt (iterListEnv env iters) M₀ (substIter0Term rep x) =
      evalInt (iterListEnv env ((0, k₀) :: iters)) M₀ x := by
  have hrepVal : rep.evalVal (iterListEnv env iters) M₀ = some (.int (k₀ : ℤ)) := by
    unfold evalInt at hrep
    cases h : rep.evalVal (iterListEnv env iters) M₀ with
    | none => rw [h] at hrep; cases hrep
    | some v =>
      rw [h] at hrep
      cases v with
      | int z => simp only [Option.some.injEq] at hrep; subst hrep; rfl
      | num _ _ | pair _ _ => cases hrep
  unfold evalInt
  rw [evalVal_substIter0Term env M₀ iters hrepVal hx]

theorem evalInt_matchCpSlotTerm {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t maxCp cpIdx k₀ : Nat} {iters : List (Nat × Nat)} {gr kTerm : SymTerm}
    (hm : matchCpSlotTerm maxCp gr = some (cpIdx, kTerm))
    (hk : evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ kTerm = some (k₀ : ℤ)) :
    cpIdx < maxCp ∧
    ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr).getD (0 : ℤ)).toNat =
      (k₀ * maxCp + cpIdx) * 1024 + t := by
  unfold matchCpSlotTerm at hm
  split at hm
  · rename_i kt m c
    split_ifs at hm with hc
    injection hm with h1; injection h1 with hcp hkt; subst hcp; subst hkt
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hmEq, hc0⟩, hclt⟩ := hc
    have hktVal : kt.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ = some (.int (k₀ : ℤ)) := by
      unfold evalInt at hk
      cases hv : kt.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ with
      | none => rw [hv] at hk; cases hk
      | some v =>
        rw [hv] at hk
        cases v with
        | int z => simp only [Option.some.injEq] at hk; subst hk; rfl
        | num _ _ | pair _ _ => cases hk
    have htid : iterListEnv (cutThreadEnv cuts L cid t) iters .tid = some (.int (t : ℤ)) := rfl
    refine ⟨hclt, ?_⟩
    simp only [evalInt, SymTerm.evalVal, hktVal, htid, Option.bind_eq_bind, Option.bind_some,
      Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Option.map_some, Option.getD_some, hmEq]
    have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
    have heq : (((k₀ * maxCp + c.toNat) * 1024 + t : Nat) : ℤ) =
        ((k₀ : ℤ) * Int.ofNat maxCp + c) * 1024 + (t : ℤ) := by
      push_cast; rw [hc_eq]; rfl
    rw [← heq, Int.toNat_natCast]
  · cases hm

private theorem fn2_pbin_and_eq_one {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {va vb : Val 𝕜}
    (h : Fn2.evalVal env M₀ (.pbin .and) va vb = some (.int 1)) :
    va = .int 1 ∧ vb = .int 1 := by
  cases va with
  | int xa =>
    cases vb with
    | int xb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq] at h
      split_ifs at h with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨by rw [hc.1], by rw [hc.2]⟩
      · omega
    | num f x =>
      have h0 : Fn2.evalVal env M₀ (.pbin .and) (.int xa) (.num f x) = some (.int 0) := by
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
          Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd]
      rw [h0] at h; cases h
    | pair a b =>
      have h0 : Fn2.evalVal env M₀ (.pbin .and) (.int xa) (.pair a b) = some (.int 0) := by
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
          Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd]
      rw [h0] at h; cases h
  | num f x =>
    have h0 : Fn2.evalVal env M₀ (.pbin .and) (.num f x) vb = some (.int 0) := by
      simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
        Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd]
    rw [h0] at h; cases h
  | pair a b =>
    have h0 : Fn2.evalVal env M₀ (.pbin .and) (.pair a b) vb = some (.int 0) := by
      simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
        Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd]
    rw [h0] at h; cases h

private theorem evalInt_pbin_and {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (h : evalInt env M₀ (.app2 (.pbin .and) a b) = some 1) :
    evalInt env M₀ a = some 1 ∧ evalInt env M₀ b = some 1 := by
  unfold evalInt at h ⊢
  simp only [SymTerm.evalVal] at h
  cases ha : a.evalVal env M₀ with
  | none => rw [ha] at h; cases h
  | some va =>
    rw [ha] at h
    cases hb : b.evalVal env M₀ with
    | none => rw [hb] at h; cases h
    | some vb =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      cases hf : Fn2.evalVal env M₀ (.pbin .and) va vb with
      | none => rw [hf] at h; cases h
      | some vr =>
        rw [hf] at h
        cases vr with
        | int zr =>
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨rfl, rfl⟩ := fn2_pbin_and_eq_one hf
          exact ⟨rfl, rfl⟩
        | num _ _ | pair _ _ => cases h

private theorem cmpIntNeg_eval {c c' : Cmp} (h : cmpIntNeg c = some c') (x y : ℤ) :
    c.eval x y = !(c'.eval x y) := by
  cases c <;> simp only [cmpIntNeg, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [Cmp.eval]
  · simp [ne_eq]
  · simp [ne_eq]
  · by_cases h1 : x < y <;> simp [h1, show ¬(y ≤ x) ↔ x < y by omega] <;> omega
  · by_cases h1 : x ≤ y <;> simp [h1, show ¬(y < x) ↔ x ≤ y by omega] <;> omega
  · by_cases h1 : y < x <;> simp [h1, show ¬(x ≤ y) ↔ y < x by omega] <;> omega
  · by_cases h1 : y ≤ x <;> simp [h1, show ¬(x < y) ↔ y ≤ x by omega] <;> omega

private theorem decide_lt_eq_not_decide_le (a b : ℤ) :
    decide (a < b) = !decide (b ≤ a) := by
  by_cases h : a < b
  · simp [h, show ¬(b ≤ a) by omega]
  · simp [h, show b ≤ a by omega]

private theorem decide_le_eq_not_decide_lt (a b : ℤ) :
    decide (b ≤ a) = !decide (a < b) := by
  rw [decide_lt_eq_not_decide_le, Bool.not_not]

private theorem floatCodeCmp_cmpIntNeg {c c' : Cmp} (h : cmpIntNeg c = some c')
    (ty : ITy) (va vb : Val 𝕜) :
    floatCodeCmp c ty va vb = (floatCodeCmp c' ty va vb).map (!·) := by
  cases va with
  | int _ | pair _ _ => rfl
  | num f x =>
    cases vb with
    | num _ _ | pair _ _ => rfl
    | int m =>
      unfold floatCodeCmp
      by_cases hfw : f.regWidth? ≠ some ty.width
      · simp [hfw]
      · simp only [hfw, ↓reduceIte]
        by_cases hm0 : m % 2 ^ ty.width.bits = 0
        · simp only [hm0, ↓reduceIte, Option.map_some, Option.some.injEq]
          exact cmpIntNeg_eval h _ _
        · simp only [hm0, ↓reduceIte]
          cases c <;> simp only [cmpIntNeg, Option.some.injEq, reduceCtorEq] at h <;> subst h
          · by_cases hni : m % 2 ^ ty.width.bits = FP.negInf f
            · simp only [hni, true_and, true_or, or_true, ↓reduceIte, Option.map_some, Option.some.injEq]
              exact cmpIntNeg_eval (c := .eq) (c' := .ne) rfl _ _
            · simp only [hni, false_and, ↓reduceIte]
              split_ifs <;> cases x.toReal? <;> rfl
          · by_cases hni : m % 2 ^ ty.width.bits = FP.negInf f
            · simp only [hni, true_and, true_or, or_true, ↓reduceIte, Option.map_some, Option.some.injEq]
              exact cmpIntNeg_eval (c := .ne) (c' := .eq) rfl _ _
            · simp only [hni, false_and, ↓reduceIte]
              split_ifs <;> cases x.toReal? <;> rfl
          · simp only [reduceCtorEq, or_self, and_false, ↓reduceIte]
            by_cases hmb : (m % 2 ^ ty.width.bits) % 2 ^ f.mbits = 0
            · simp only [hmb, ↓reduceIte]
              cases x.toReal? with
              | none => rfl
              | some y => simp only [Option.map_some, Option.some.injEq]; exact decide_lt_eq_not_decide_le _ _
            · simp [hmb]
          · simp only [reduceCtorEq, or_self, and_false, ↓reduceIte]
            by_cases hmb : (m % 2 ^ ty.width.bits) % 2 ^ f.mbits = 0
            · simp only [hmb, ↓reduceIte]
              cases x.toReal? with
              | none => rfl
              | some y => simp only [Option.map_some, Option.some.injEq]; exact decide_lt_eq_not_decide_le _ _
            · simp [hmb]
          · simp only [reduceCtorEq, or_self, and_false, ↓reduceIte]
            by_cases hmb : (m % 2 ^ ty.width.bits) % 2 ^ f.mbits = 0
            · simp only [hmb, ↓reduceIte]
              cases x.toReal? with
              | none => rfl
              | some y => simp only [Option.map_some, Option.some.injEq]; exact decide_le_eq_not_decide_lt _ _
            · simp [hmb]
          · simp only [reduceCtorEq, or_self, and_false, ↓reduceIte]
            by_cases hmb : (m % 2 ^ ty.width.bits) % 2 ^ f.mbits = 0
            · simp only [hmb, ↓reduceIte]
              cases x.toReal? with
              | none => rfl
              | some y => simp only [Option.map_some, Option.some.injEq]; exact decide_le_eq_not_decide_lt _ _
            · simp [hmb]

private theorem scratch_setp_cmpIntNeg {c c' : Cmp} (h : cmpIntNeg c = some c')
    (ty : ITy) (va vb vr : Val 𝕜)
    (hr : Scratch.run (.setp c' ty ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [va, vb] = some vr) :
    (vr = .int 1 ∧ Scratch.run (.setp c ty ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [va, vb] = some (.int 0)) ∨
    (vr = .int 0 ∧ Scratch.run (.setp c ty ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [va, vb] = some (.int 1)) := by
  have hev1 : (Scratch.thread [va, vb]).eval (Scratch.r (τ := .bits ty.width) 1) = va := by
    cases ty.width <;> rfl
  have hev2 : (Scratch.thread [va, vb]).eval (Scratch.r (τ := .bits ty.width) 2) = vb := by
    cases ty.width <;> rfl
  have hpred : ∀ b : Bool,
      ((Scratch.thread [va, vb]).set (⟨0⟩ : Reg .pred) b).next.regs.pred 0 = b := fun _ => rfl
  unfold Scratch.run at hr ⊢
  simp only [exec, withIntOr, withSome, hev1, hev2] at hr ⊢
  by_cases hbf : ty.basic = .f
  · simp [hbf] at hr
  · simp only [hbf, ↓reduceIte] at hr ⊢
    cases hva : va.bits? ty.width with
    | some x =>
      cases hvb : vb.bits? ty.width with
      | some y =>
        simp only [hva, hvb, hpred, Option.some.injEq] at hr ⊢
        set pr := if ty.basic = .s then (toSigned ty.width x, toSigned ty.width y) else (x, y)
        cases hce : c'.eval pr.1 pr.2 with
        | true =>
          have hc : c.eval pr.1 pr.2 = false := by rw [cmpIntNeg_eval h, hce]; rfl
          simp only [hce, ↓reduceIte] at hr; subst hr
          left; exact ⟨rfl, by simp [hc]⟩
        | false =>
          have hc : c.eval pr.1 pr.2 = true := by rw [cmpIntNeg_eval h, hce]; rfl
          simp only [hce, Bool.false_eq_true, ↓reduceIte] at hr; subst hr
          right; exact ⟨rfl, by simp [hc]⟩
      | none =>
        simp only [hva, hvb] at hr ⊢
        rw [floatCodeCmp_cmpIntNeg h]
        cases hfc : floatCodeCmp c' ty va vb with
        | none => simp [hfc] at hr
        | some b =>
          simp only [hfc, hpred, Option.map_some, Option.some.injEq] at hr ⊢
          cases b with
          | true => simp only [↓reduceIte] at hr; subst hr; left; exact ⟨rfl, by simp⟩
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hr; subst hr; right; exact ⟨rfl, by simp⟩
    | none =>
      simp only [hva] at hr ⊢
      rw [floatCodeCmp_cmpIntNeg h]
      cases hfc : floatCodeCmp c' ty va vb with
      | none => simp [hfc] at hr
      | some b =>
        simp only [hfc, hpred, Option.map_some, Option.some.injEq] at hr ⊢
        cases b with
        | true => simp only [↓reduceIte] at hr; subst hr; left; exact ⟨rfl, by simp⟩
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hr; subst hr; right; exact ⟨rfl, by simp⟩

private theorem evalVal_setp_cmpIntNeg {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c c' : Cmp} (h : cmpIntNeg c = some c') (ty : ITy) (va vb vr : Val 𝕜)
    (hr : Fn2.evalVal env M₀ (.setp c' ty) va vb = some vr) :
    (vr = .int 1 ∧ Fn2.evalVal env M₀ (.setp c ty) va vb = some (.int 0)) ∨
    (vr = .int 0 ∧ Fn2.evalVal env M₀ (.setp c ty) va vb = some (.int 1)) := by
  cases va with
  | int za =>
    cases vb with
    | int zb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq] at hr ⊢
      set pr := if ty.basic = .s then (toSigned ty.width za, toSigned ty.width zb) else (za, zb)
      cases hce : c'.eval pr.1 pr.2 with
      | true =>
        have hc : c.eval pr.1 pr.2 = false := by rw [cmpIntNeg_eval h, hce]; rfl
        simp only [hce, ↓reduceIte] at hr; subst hr
        left; exact ⟨rfl, by simp [hc]⟩
      | false =>
        have hc : c.eval pr.1 pr.2 = true := by rw [cmpIntNeg_eval h, hce]; rfl
        simp only [hce, Bool.false_eq_true, ↓reduceIte] at hr; subst hr
        right; exact ⟨rfl, by simp [hc]⟩
    | num _ _ | pair _ _ =>
      simp only [Fn2.evalVal, Fn2.instr] at hr ⊢
      exact scratch_setp_cmpIntNeg h ty _ _ _ hr
  | num _ _ | pair _ _ =>
    simp only [Fn2.evalVal, Fn2.instr] at hr ⊢
    exact scratch_setp_cmpIntNeg h ty _ _ _ hr

private theorem evalInt_symTermEqOrCmpNeg {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {w g : SymTerm} (h : symTermEqOrCmpNeg w g = true)
    (hw : evalInt env M₀ w = some 1) : evalInt env M₀ g = some 1 := by
  unfold symTermEqOrCmpNeg at h
  rcases Bool.or_eq_true_iff.mp h with heq | hneg
  · rw [(symTermEq_iff _ _).mp heq] at hw; exact hw
  · cases w with
    | app2 fw a' b' =>
      cases fw with
      | setp c' ty' =>
        cases g with
        | app1 fg inner =>
          cases fg with
          | pnot =>
            cases inner with
            | app2 fg2 a b =>
              cases fg2 with
              | setp c ty =>
                simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_iff] at hneg
                obtain ⟨⟨⟨hc, rfl⟩, rfl⟩, rfl⟩ := hneg
                unfold evalInt at hw ⊢
                cases hva : a'.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva] at hw
                | some va =>
                  cases hvb : b'.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva, hvb] at hw
                  | some vb =>
                    rw [SymTerm.evalVal, hva, hvb] at hw
                    simp only [Option.bind_eq_bind, Option.bind_some] at hw
                    cases hfv : Fn2.evalVal env M₀ (.setp c' ty') va vb with
                    | none => rw [hfv] at hw; cases hw
                    | some vr =>
                      rw [hfv] at hw
                      rcases evalVal_setp_cmpIntNeg hc ty' va vb vr hfv with ⟨rfl, h0⟩ | ⟨rfl, _⟩
                      · rw [SymTerm.evalVal, SymTerm.evalVal, hva, hvb]
                        simp [Option.bind_eq_bind, h0, Fn1.evalVal, Fn1.isData, Fn1.eval]
                      · simp at hw
              | _ => cases hneg
            | _ => cases hneg
          | _ => cases hneg
        | _ => cases hneg
      | _ => cases hneg
    | app1 fw inner =>
      cases fw with
      | pnot =>
        cases inner with
        | app2 fw2 a' b' =>
          cases fw2 with
          | setp c' ty' =>
            cases g with
            | app2 fg a b =>
              cases fg with
              | setp c ty =>
                simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_iff] at hneg
                obtain ⟨⟨⟨hc, rfl⟩, rfl⟩, rfl⟩ := hneg
                unfold evalInt at hw ⊢
                cases hva : a'.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva] at hw
                | some va =>
                  cases hvb : b'.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva, hvb] at hw
                  | some vb =>
                    rw [SymTerm.evalVal, SymTerm.evalVal, hva, hvb] at hw
                    simp only [Option.bind_eq_bind, Option.bind_some] at hw
                    cases hfv : Fn2.evalVal env M₀ (.setp c' ty') va vb with
                    | none => rw [hfv] at hw; cases hw
                    | some vr =>
                      rw [hfv] at hw
                      rcases evalVal_setp_cmpIntNeg hc ty' va vb vr hfv with ⟨rfl, _⟩ | ⟨rfl, h1⟩
                      · simp [Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.eval] at hw
                      · rw [SymTerm.evalVal, hva, hvb]
                        simp [Option.bind_eq_bind, h1]
              | _ => cases hneg
            | _ => cases hneg
          | _ => cases hneg
        | _ => cases hneg
      | _ => cases hneg
    | _ => cases hneg

private theorem evalInt_guardImpliesAtom {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {g : SymTerm} :
    ∀ {w : SymTerm}, guardImpliesAtom w g = true →
      evalInt env M₀ w = some 1 → evalInt env M₀ g = some 1 := by
  intro w
  induction w with
  | app2 fw w₁ w₂ ih₁ ih₂ =>
    intro himp hw
    cases fw with
    | pbin opw =>
      cases opw with
      | and =>
        simp only [guardImpliesAtom] at himp
        split_ifs at himp with heq
        · rw [(symTermEq_iff _ _).mp heq] at hw; exact hw
        · obtain ⟨hw₁, hw₂⟩ := evalInt_pbin_and hw
          rcases Bool.or_eq_true_iff.mp himp with h₁ | h₂
          · exact ih₁ h₁ hw₁
          · exact ih₂ h₂ hw₂
      | or | xor =>
        simp only [guardImpliesAtom] at himp
        exact evalInt_symTermEqOrCmpNeg himp hw
    | _ =>
      simp only [guardImpliesAtom] at himp
      exact evalInt_symTermEqOrCmpNeg himp hw
  | const _ | var _ | unknown | app1 _ _ | app3 _ _ _ _ =>
    intro himp hw
    simp only [guardImpliesAtom] at himp
    exact evalInt_symTermEqOrCmpNeg himp hw

theorem evalInt_guardImplies {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {w g : SymTerm}, guardImplies w g = true →
      evalInt env M₀ w = some 1 → evalInt env M₀ g = some 1 := by
  intro w g
  induction g generalizing w with
  | app2 f g₁ g₂ ih₁ ih₂ =>
    cases f with
    | pbin op =>
      cases op with
      | and =>
        intro himp hw
        simp only [guardImplies] at himp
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
      | or | xor => exact evalInt_guardImpliesAtom
    | _ => exact evalInt_guardImpliesAtom
  | const c =>
    intro himp hw
    by_cases hc : c = 1
    · subst hc; rfl
    · have h1 : guardImpliesAtom w (.const c) = true := by
        simpa [guardImplies, hc] using himp
      exact evalInt_guardImpliesAtom h1 hw
  | var _ | unknown | app1 _ _ | app3 _ _ _ _ =>
    exact evalInt_guardImpliesAtom

theorem evalInt_guardImpliesLe {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {iters : List (Nat × Nat)} {k d : Nat} :
    ∀ {w : SymTerm}, guardImpliesLe d w = true →
      evalInt (iterListEnv env ((0, k) :: iters)) M₀ w = some 1 → d ≤ k := by
  intro w
  induction w with
  | app2 f a b iha ihb =>
    intro himp hw
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [guardImpliesLe, Bool.or_eq_true] at himp
        obtain ⟨hw₁, hw₂⟩ := evalInt_pbin_and hw
        rcases himp with h₁ | h₂
        · exact iha h₁ hw₁
        · exact ihb h₂ hw₂
      | or | xor => simp [guardImpliesLe] at himp
    | zcmp cmp =>
      cases cmp with
      | le =>
        cases a with
        | const c =>
          cases b with
          | var v =>
            cases v with
            | iter idx =>
              cases idx with
              | zero =>
                simp only [guardImpliesLe, decide_eq_true_eq] at himp
                subst himp
                simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, Fn2.evalVal, Cmp.eval] at hw
                omega
              | succ _ => simp [guardImpliesLe] at himp
            | _ => simp [guardImpliesLe] at himp
          | _ => simp [guardImpliesLe] at himp
        | _ => simp [guardImpliesLe] at himp
      | _ => simp [guardImpliesLe] at himp
    | _ => simp [guardImpliesLe] at himp
  | _ => intro himp _; simp [guardImpliesLe] at himp

private theorem evalInt_matchCpSlotConst {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t maxCp cpIdx : Nat} {iters : List (Nat × Nat)} {x : SymTerm}
    (hm : matchCpSlotConst maxCp x = some cpIdx) :
    cpIdx < maxCp ∧
    ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ x).getD 0).toNat = cpIdx * 1024 + t := by
  unfold matchCpSlotConst at hm
  split at hm
  · rename_i c1
    split_ifs at hm with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    injection hm with hcp; subst hcp
    refine ⟨hc.2, ?_⟩
    have hev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀
        (.app2 (.zbin .add .int) (.app2 (.zbin .mul .int) (.const c1) (.const 1024)) (.var .tid)) =
        some (c1 * 1024 + (t : ℤ)) := by
      simp [evalInt, SymTerm.evalVal, iterListEnv, cutThreadEnv, withCutVal, threadEnv,
        Fn2.evalVal, ZBin.evalInt, ZTy.holds]
    rw [hev]
    simp only [Option.getD_some]
    have hc1 : (c1.toNat : ℤ) = c1 := Int.toNat_of_nonneg hc.1
    omega
  · cases hm

theorem evalInt_matchCpSlotIter0 {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t maxCp cpIdx k : Nat} {iters : List (Nat × Nat)} {x : SymTerm}
    (hm : matchCpSlotIter0 maxCp x = some cpIdx) :
    cpIdx < maxCp ∧
    ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) ((0, k) :: iters)) M₀ x).getD 0).toNat =
      (k * maxCp + cpIdx) * 1024 + t := by
  unfold matchCpSlotIter0 at hm
  split at hm
  · rename_i m c
    split_ifs at hm with hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    injection hm with hcp; subst hcp
    obtain ⟨⟨hmEq, hc0⟩, hclt⟩ := hc
    subst hmEq
    refine ⟨hclt, ?_⟩
    have hev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) ((0, k) :: iters)) M₀
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int)
            (.app2 (.zbin .add .int)
              (.app2 (.zbin .mul .int) (.var (.iter 0)) (.const (Int.ofNat maxCp)))
              (.const c))
            (.const 1024))
          (.var .tid)) =
        some ((((k : ℤ) * (maxCp : ℤ) + c) * 1024) + (t : ℤ)) := by
      simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, cutThreadEnv, withCutVal, threadEnv,
        Fn2.evalVal, ZBin.evalInt, ZTy.holds]
    rw [hev]
    simp only [Option.getD_some]
    have hc1 : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
    have hnonneg : (0 : ℤ) ≤ (k : ℤ) * (maxCp : ℤ) := by positivity
    omega
  · cases hm

theorem evalInt_matchCpSlotIter0Sub {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t maxCp cpIdx d k : Nat} {iters : List (Nat × Nat)} {x : SymTerm}
    (hm : matchCpSlotIter0Sub maxCp x = some (cpIdx, d)) (hdk : d ≤ k) :
    cpIdx < maxCp ∧ 0 < d ∧
    ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) ((0, k) :: iters)) M₀ x).getD 0).toNat =
      ((k - d) * maxCp + cpIdx) * 1024 + t := by
  unfold matchCpSlotIter0Sub at hm
  split at hm
  · rename_i di m c
    split_ifs at hm with hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    injection hm with hp
    injection hp with hcp hd
    subst hcp; subst hd
    obtain ⟨⟨⟨hmEq, hdpos⟩, hc0⟩, hclt⟩ := hc
    subst hmEq
    have hdi : (di.toNat : ℤ) = di := Int.toNat_of_nonneg (by omega)
    refine ⟨hclt, by omega, ?_⟩
    have hev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) ((0, k) :: iters)) M₀
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int)
            (.app2 (.zbin .add .int)
              (.app2 (.zbin .mul .int)
                (.app2 (.zbin .sub .int) (.var (.iter 0)) (.const di))
                (.const (Int.ofNat maxCp)))
              (.const c))
            (.const 1024))
          (.var .tid)) =
        some (((((k : ℤ) - di) * (maxCp : ℤ) + c) * 1024) + (t : ℤ)) := by
      simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, cutThreadEnv, withCutVal, threadEnv,
        Fn2.evalVal, ZBin.evalInt, ZTy.holds]
    rw [hev]
    simp only [Option.getD_some]
    have hc1 : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
    have hkd : ((k : ℤ) - di) = (((k - di.toNat : Nat) : ℤ)) := by omega
    rw [hkd]
    have hnonneg : (0 : ℤ) ≤ ((k - di.toNat : Nat) : ℤ) * (maxCp : ℤ) := by positivity
    omega
  · cases hm

private theorem fn2_evalVal_env_congr_nonIter1 {env₁ env₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    (hnonIter1 : ∀ v, v ≠ .iter 1 → env₁ v = env₂ v)
    (f : Fn2) (u v : Val 𝕜) :
    Fn2.evalVal env₁ M₀ f u v = Fn2.evalVal env₂ M₀ f u v := by
  cases f with
  | initElem tr w =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal, TensorRef.cell]
    cases tr <;> simp [hnonIter1]
  | carried s c i =>
    cases u <;> cases v <;> try rfl
    exact hnonIter1 _ (by intro h; cases h)
  | cutValue s w =>
    cases u <;> cases v <;> try rfl
    exact hnonIter1 _ (by intro h; cases h)
  | readOf g s j =>
    cases u <;> cases v <;> try rfl
    exact hnonIter1 _ (by intro h; cases h)
  | _ => cases u <;> cases v <;> rfl

private theorem evalVal_noIter1Var {env₁ env₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    (hnonIter1 : ∀ v, v ≠ .iter 1 → env₁ v = env₂ v) :
    ∀ {x : SymTerm}, noIter1Var x = true → x.evalVal env₁ M₀ = x.evalVal env₂ M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, hv => by
    cases v with
    | iter d =>
      cases d with
      | zero => exact hnonIter1 _ (by intro h; cases h)
      | succ d' =>
        cases d' with
        | zero => simp [noIter1Var] at hv
        | succ _ => exact hnonIter1 _ (by intro h; cases h)
    | _ => exact hnonIter1 _ (by intro h; cases h)
  | .app1 f a, h => by
    simp only [noIter1Var] at h
    simp only [SymTerm.evalVal, evalVal_noIter1Var M₀ hnonIter1 h]
  | .app2 f a b, h => by
    simp only [noIter1Var, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal, evalVal_noIter1Var M₀ hnonIter1 h.1, evalVal_noIter1Var M₀ hnonIter1 h.2]
    cases a.evalVal env₂ M₀ <;> cases b.evalVal env₂ M₀ <;> try rfl
    exact fn2_evalVal_env_congr_nonIter1 M₀ hnonIter1 f _ _
  | .app3 f a b c, h => by
    simp only [noIter1Var, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    cases f <;> try simp [isNoEnvFn3] at hf
    all_goals simp only [SymTerm.evalVal, evalVal_noIter1Var M₀ hnonIter1 ha,
      evalVal_noIter1Var M₀ hnonIter1 hb, evalVal_noIter1Var M₀ hnonIter1 hc]

theorem evalInt_noIter1Var {env : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    (k₁ k₀ : Nat) {x : SymTerm} (h : noIter1Var x = true) :
    evalInt (iterListEnv env [(1, k₁), (0, k₀)]) M₀ x = evalInt (iterListEnv env [(0, k₀)]) M₀ x := by
  have hcongr : ∀ v, v ≠ .iter 1 → iterListEnv env [(1, k₁), (0, k₀)] v = iterListEnv env [(0, k₀)] v := by
    intro v hv
    cases v with
    | iter d =>
      cases d with
      | zero => rfl
      | succ d' =>
        cases d' with
        | zero => exact absurd rfl hv
        | succ _ => rfl
    | _ => rfl
  simp [evalInt, evalVal_noIter1Var M₀ hcongr h]

private theorem evalVal_shiftIter1Term (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {k d : Nat} (hdk : d ≤ k) :
    ∀ {x : SymTerm}, shiftIter0Safe x = true →
      (shiftIter1Term (-Int.ofNat d) x).evalVal (iterListEnv env ((1, k) :: iters)) M₀ =
        x.evalVal (iterListEnv env ((1, k - d) :: iters)) M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, _ => by
    cases v with
    | iter idx =>
      cases idx with
      | zero => rfl
      | succ idx' =>
        cases idx' with
        | zero =>
          change (shiftIter1Term (-Int.ofNat d) (.var (.iter 1))).evalVal (iterListEnv env ((1, k) :: iters)) M₀ =
            (SymTerm.var (.iter 1)).evalVal (iterListEnv env ((1, k - d) :: iters)) M₀
          simp only [shiftIter1Term]
          by_cases hd0 : (-Int.ofNat d == 0) = true
          · have hd : d = 0 := by
              simp only [beq_iff_eq] at hd0
              change -(d : ℤ) = 0 at hd0; omega
            subst hd
            simp [SymTerm.evalVal, iterListEnv]
          · have hd0f : (-Int.ofNat d == 0) = false := Bool.eq_false_iff.mpr hd0
            simp only [hd0f, Bool.false_eq_true, ↓reduceIte, SymTerm.evalVal, iterListEnv, List.lookup,
              beq_self_eq_true, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, ZBin.evalInt,
              ZTy.holds, Bool.and_self, Bool.not_true, Option.map_some, Option.some.injEq, Val.int.injEq]
            change (k : ℤ) + -(d : ℤ) = ((k - d : Nat) : ℤ)
            omega
        | succ _ => rfl
    | _ => rfl
  | .app1 f a, h => by
    simp only [shiftIter0Safe] at h
    simp only [shiftIter1Term, SymTerm.evalVal, evalVal_shiftIter1Term env M₀ iters hdk h]
  | .app2 f a b, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    simp only [shiftIter1Term, SymTerm.evalVal,
      evalVal_shiftIter1Term env M₀ iters hdk h.1, evalVal_shiftIter1Term env M₀ iters hdk h.2]
    cases a.evalVal (iterListEnv env ((1, k - d) :: iters)) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (iterListEnv env ((1, k - d) :: iters)) M₀ with
      | none => rfl
      | some vb =>
        exact fn2_evalVal_env_congr_nonIter1 M₀ (fun v hv => by
          cases v with
          | iter idx =>
            cases idx with
            | zero => rfl
            | succ idx' => cases idx' with | zero => exact absurd rfl hv | succ _ => rfl
          | _ => rfl) f va vb
  | .app3 f a b c, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    cases f <;> try simp [isNoEnvFn3] at hf
    all_goals simp only [shiftIter1Term, SymTerm.evalVal,
      evalVal_shiftIter1Term env M₀ iters hdk ha,
      evalVal_shiftIter1Term env M₀ iters hdk hb,
      evalVal_shiftIter1Term env M₀ iters hdk hc]

theorem evalInt_shiftIter1Term (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {k d : Nat} (hdk : d ≤ k) {x : SymTerm} (h : shiftIter0Safe x = true) :
    evalInt (iterListEnv env ((1, k) :: iters)) M₀ (shiftIter1Term (-Int.ofNat d) x) =
      evalInt (iterListEnv env ((1, k - d) :: iters)) M₀ x := by
  unfold evalInt
  rw [evalVal_shiftIter1Term env M₀ iters hdk h]

theorem evalInt_guardImpliesLeIter1 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {d k : Nat} {iters : List (Nat × Nat)} :
    ∀ {w : SymTerm}, guardImpliesLeIter1 d w = true →
      evalInt (iterListEnv env ((1, k) :: iters)) M₀ w = some 1 → d ≤ k := by
  intro w
  induction w with
  | app2 f a b iha ihb =>
    intro himp hw
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [guardImpliesLeIter1, Bool.or_eq_true] at himp
        obtain ⟨hw₁, hw₂⟩ := evalInt_pbin_and hw
        rcases himp with h₁ | h₂
        · exact iha h₁ hw₁
        · exact ihb h₂ hw₂
      | or | xor => simp [guardImpliesLeIter1] at himp
    | zcmp cmp =>
      cases cmp with
      | le =>
        cases a with
        | const c =>
          cases b with
          | var v =>
            cases v with
            | iter idx =>
              cases idx with
              | zero => simp [guardImpliesLeIter1] at himp
              | succ idx' =>
                cases idx' with
                | zero =>
                  change guardImpliesLeIter1 d (.app2 (.zcmp .le) (.const c) (.var (.iter 1))) = true at himp
                  change evalInt (iterListEnv env ((1, k) :: iters)) M₀ (.app2 (.zcmp .le) (.const c) (.var (.iter 1))) = some 1 at hw
                  simp only [guardImpliesLeIter1, decide_eq_true_eq] at himp
                  subst himp
                  simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, Fn2.evalVal, Cmp.eval] at hw
                  omega
                | succ _ => simp [guardImpliesLeIter1] at himp
            | _ => simp [guardImpliesLeIter1] at himp
          | _ => simp [guardImpliesLeIter1] at himp
        | _ => simp [guardImpliesLeIter1] at himp
      | _ => simp [guardImpliesLeIter1] at himp
    | _ => simp [guardImpliesLeIter1] at himp
  | const _ | var _ | unknown | app1 _ _ | app3 _ _ _ _ =>
    intro himp _; simp [guardImpliesLeIter1] at himp

theorem evalInt_matchCpSlotIter01 {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t maxCp cpIdx k₀ k₁ n₁ : Nat} {tr1 x : SymTerm}
    (hno : noIterVar tr1 = true)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ tr1 = some (n₁ : ℤ))
    (hm : matchCpSlotIter01 maxCp tr1 x = some cpIdx) :
    cpIdx < maxCp ∧
    ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ x).getD 0).toNat =
      ((k₀ * n₁ + k₁) * maxCp + cpIdx) * 1024 + t := by
  unfold matchCpSlotIter01 at hm
  split at hm
  · rename_i tr m c
    split_ifs at hm with hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    injection hm with hcp; subst hcp
    obtain ⟨⟨⟨htrEq, hmEq⟩, hc0⟩, hclt⟩ := hc
    have htr' : tr = tr1 := (symTermEq_iff _ _).mp htrEq
    subst tr; subst hmEq
    refine ⟨hclt, ?_⟩
    have htr_ev : tr1.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ = some (.int n₁) := by
      have h1 := evalInt_noIterVar (env := cutThreadEnv cuts L cid t) M₀ [(1, k₁), (0, k₀)] hno
      rw [htr] at h1
      unfold evalInt at h1
      cases h2 : tr1.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ with
      | none => rw [h2] at h1; cases h1
      | some v => rw [h2] at h1; cases v with | int z => simp at h1; subst h1; rfl | _ => cases h1
    have hev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int)
            (.app2 (.zbin .add .int)
              (.app2 (.zbin .mul .int)
                (.app2 (.zbin .add .int)
                  (.app2 (.zbin .mul .int) (.var (.iter 0)) tr1)
                  (.var (.iter 1)))
                (.const (Int.ofNat maxCp)))
              (.const c))
            (.const 1024))
          (.var .tid)) =
        some ((((((k₀ : ℤ) * (n₁ : ℤ) + (k₁ : ℤ)) * (maxCp : ℤ)) + c) * 1024) + (t : ℤ)) := by
      simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, cutThreadEnv, withCutVal, threadEnv,
        htr_ev, Fn2.evalVal, ZBin.evalInt, ZTy.holds]
    rw [hev]
    simp only [Option.getD_some]
    have hc1 : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
    have hnn1 : (0 : ℤ) ≤ ((k₀ : ℤ) * (n₁ : ℤ) + (k₁ : ℤ)) * (maxCp : ℤ) := by positivity
    have hmul : (((k₀ * n₁ + k₁) * maxCp : Nat) : ℤ) = ((k₀ : ℤ) * (n₁ : ℤ) + (k₁ : ℤ)) * (maxCp : ℤ) := by push_cast; ring
    omega
  · cases hm

theorem evalInt_matchCpSlotIter01Sub {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t maxCp cpIdx d k₀ k₁ n₁ : Nat} {tr1 x : SymTerm}
    (hno : noIterVar tr1 = true)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ tr1 = some (n₁ : ℤ))
    (hm : matchCpSlotIter01Sub maxCp tr1 x = some (cpIdx, d)) (hdk : d ≤ k₁) :
    cpIdx < maxCp ∧ 0 < d ∧
    ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ x).getD 0).toNat =
      ((k₀ * n₁ + (k₁ - d)) * maxCp + cpIdx) * 1024 + t := by
  unfold matchCpSlotIter01Sub at hm
  split at hm
  · rename_i tr di m c
    split_ifs at hm with hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    injection hm with hp; injection hp with hcp hd; subst hcp; subst hd
    obtain ⟨⟨⟨⟨htrEq, hmEq⟩, hdpos⟩, hc0⟩, hclt⟩ := hc
    have htr' : tr = tr1 := (symTermEq_iff _ _).mp htrEq
    subst tr; subst hmEq
    have hdi : (di.toNat : ℤ) = di := Int.toNat_of_nonneg (by omega)
    refine ⟨hclt, by omega, ?_⟩
    have htr_ev : tr1.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ = some (.int n₁) := by
      have h1 := evalInt_noIterVar (env := cutThreadEnv cuts L cid t) M₀ [(1, k₁), (0, k₀)] hno
      rw [htr] at h1
      unfold evalInt at h1
      cases h2 : tr1.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ with
      | none => rw [h2] at h1; cases h1
      | some v => rw [h2] at h1; cases v with | int z => simp at h1; subst h1; rfl | _ => cases h1
    have hev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int)
            (.app2 (.zbin .add .int)
              (.app2 (.zbin .mul .int)
                (.app2 (.zbin .add .int)
                  (.app2 (.zbin .mul .int) (.var (.iter 0)) tr1)
                  (.app2 (.zbin .sub .int) (.var (.iter 1)) (.const di)))
                (.const (Int.ofNat maxCp)))
              (.const c))
            (.const 1024))
          (.var .tid)) =
        some ((((((k₀ : ℤ) * (n₁ : ℤ) + ((k₁ : ℤ) - di)) * (maxCp : ℤ)) + c) * 1024) + (t : ℤ)) := by
      simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, cutThreadEnv, withCutVal, threadEnv,
        htr_ev, Fn2.evalVal, ZBin.evalInt, ZTy.holds]
    rw [hev]
    simp only [Option.getD_some]
    have hc1 : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
    have hkd : ((k₁ : ℤ) - di) = (((k₁ - di.toNat : Nat) : ℤ)) := by omega
    rw [hkd]
    have hnn1 : (0 : ℤ) ≤ ((k₀ : ℤ) * (n₁ : ℤ) + ((k₁ - di.toNat : Nat) : ℤ)) * (maxCp : ℤ) := by positivity
    have hmul : (((k₀ * n₁ + (k₁ - di.toNat)) * maxCp : Nat) : ℤ) =
        ((k₀ : ℤ) * (n₁ : ℤ) + ((k₁ - di.toNat : Nat) : ℤ)) * (maxCp : ℤ) := by push_cast; ring
    omega
  · cases hm

private theorem evalItems_of_noBarSync_pt (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) :
    ∀ (fuel : Nat) (items : List SyncItemSummary) (iters : List (Nat × Nat)),
      DlfSummary.itemsNoBarSyncGo fuel items = true →
      DlfSummary.evalItems env M₀ iters items = ([], [])
  | 0, _, _, h => by simp [DlfSummary.itemsNoBarSyncGo] at h
  | _ + 1, [], _, _ => by simp [DlfSummary.evalItems]
  | fuel + 1, .op _ _ _ op _ :: rest, iters, h => by
    cases op with
    | warpCollective _ _ =>
      have hr := evalItems_of_noBarSync_pt env M₀ fuel rest iters h
      simp only [DlfSummary.evalItems, hr]
      split <;> rfl
    | _ => simp [DlfSummary.itemsNoBarSyncGo] at h
  | fuel + 1, .loop depth _ _ _ _ _ body :: rest, iters, h => by
    simp only [DlfSummary.itemsNoBarSyncGo, Bool.and_eq_true] at h
    have hr := evalItems_of_noBarSync_pt env M₀ fuel rest iters h.2
    have hfold : ∀ (ks : List Nat),
        ks.foldl (fun (aA, cA) k =>
          let (bA, bC) := DlfSummary.evalItems env M₀ ((depth, k) :: iters) body
          (aA ++ bA, cA ++ bC)) ([], []) = ([], []) := by
      intro ks
      induction ks with
      | nil => rfl
      | cons k ks' ihk =>
        dsimp only [List.foldl_cons]
        rw [evalItems_of_noBarSync_pt env M₀ fuel body ((depth, k) :: iters) h.1]
        simpa using ihk
    simp only [DlfSummary.evalItems, hr]
    split
    · rfl
    · simp [hfold]

/-- Expected spawned copy threads for a raw action sequence of `bar.sync 0` + `cp.async`. -/
private def expectedCopiesOfRaw : List (SyncAct × ℤ × Bool) → List (List (SyncAct × ℤ))
  | [] => []
  | (act, n, isSym) :: rest =>
    match act, n, isSym with
    | .contrib o 1, 0, false =>
      [(.waitParity o 0, 0), (.contrib (o + 5) 1, 0)] :: expectedCopiesOfRaw rest
    | _, _, _ => expectedCopiesOfRaw rest

private theorem expectedCopiesOfRaw_append (a b : List (SyncAct × ℤ × Bool)) :
    expectedCopiesOfRaw (a ++ b) = expectedCopiesOfRaw a ++ expectedCopiesOfRaw b := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨act, n, isSym⟩
    simp only [List.cons_append, expectedCopiesOfRaw]
    split <;> simp [ih]

/-- Extract the list of issued `sl` slots from a raw `bar.sync 0` + `cp.async` sequence. -/
private def issuedSlotsOfRaw : List (SyncAct × ℤ × Bool) → List Nat
  | [] => []
  | (act, n, isSym) :: rest =>
    match act, n, isSym with
    | .contrib o 1, 0, false => ((o - 2) / 10) :: issuedSlotsOfRaw rest
    | _, _, _ => issuedSlotsOfRaw rest

private theorem issuedSlotsOfRaw_append (a b : List (SyncAct × ℤ × Bool)) :
    issuedSlotsOfRaw (a ++ b) = issuedSlotsOfRaw a ++ issuedSlotsOfRaw b := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨act, n, isSym⟩
    simp only [List.cons_append, issuedSlotsOfRaw]
    split <;> simp [ih]

private theorem copyObjId_even_add_five (sl : Nat) :
    copyObjId (2 * sl) + 5 = copyObjId (2 * sl + 1) := by
  simp only [copyObjId]; omega

private theorem copyObjId_even_inv (sl : Nat) :
    (copyObjId (2 * sl) - 2) / 10 = sl := by
  simp only [copyObjId]; omega

/-- Raw invariant of one CTA thread `t < 1024` evaluating a `bar.sync 0` + `cp.async` program. -/
private structure RawBarCpInv (t : Nat) (raw : List (SyncAct × ℤ × Bool)) (copies : List (List (SyncAct × ℤ))) : Prop where
  shape : ∀ x ∈ raw,
    x = (SyncAct.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
    (∃ sl, sl % 1024 = t ∧ x = (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
    (∃ gr, gr % 1024 = t ∧ x = (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false))
  copies_eq : copies = expectedCopiesOfRaw raw
  slots_nodup : (issuedSlotsOfRaw raw).Nodup
  waits_after : ∀ (j gr : Nat),
    raw[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
    ∃ i < j, raw[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false)

mutual
private def Bar0SkelItemUniform : Bar0SkelItem → Prop
  | .bar g => isCtaUniformTerm g = true
  | .loop _ lg tr body =>
    isCtaUniformTerm lg = true ∧ isCtaUniformTerm tr = true ∧ Bar0SkelUniform body

private def Bar0SkelUniform : List Bar0SkelItem → Prop
  | [] => True
  | it :: rest => Bar0SkelItemUniform it ∧ Bar0SkelUniform rest
end

mutual
/-- Number of `bar.sync 0` rounds emitted by a recursive `Bar0SkelItem`. -/
private def evalBar0SkelItemCount (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (t : Nat)
    (iters : List (Nat × Nat)) : Bar0SkelItem → Nat
  | .bar g =>
    if evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g == some 1 then 1 else 0
  | .loop d lg trips body =>
    if evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ lg != some 1 then 0
    else
      let nTrips := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ trips).getD 0).toNat
      (List.range nTrips).foldl (init := 0) fun acc k =>
        acc + evalBar0SkelCount cuts L cid M₀ t ((d, k) :: iters) body

/-- Number of `bar.sync 0` rounds emitted by a recursive `Bar0SkelItem` list. -/
private def evalBar0SkelCount (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (t : Nat)
    (iters : List (Nat × Nat)) : List Bar0SkelItem → Nat
  | [] => 0
  | it :: rest =>
    evalBar0SkelItemCount cuts L cid M₀ t iters it +
      evalBar0SkelCount cuts L cid M₀ t iters rest
end

private theorem evalBar0SkelCount_uniform_go (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (t₁ t₂ : Nat) :
    ∀ (fuel : Nat) (iters : List (Nat × Nat)) {sk₁ sk₂ : List Bar0SkelItem},
      bar0SkelEqGo fuel sk₁ sk₂ = true →
      Bar0SkelUniform sk₁ →
      evalBar0SkelCount cuts L cid M₀ t₁ iters sk₁ =
        evalBar0SkelCount cuts L cid M₀ t₂ iters sk₂
  | 0, _, _, _, h, _ => by cases h
  | _ + 1, _, [], [], _, _ => rfl
  | fuel + 1, iters, .bar g₁ :: xs, .bar g₂ :: ys, heq, huni => by
    simp only [bar0SkelEqGo, Bool.and_eq_true] at heq
    have hg : g₁ = g₂ := (symTermEq_iff _ _).mp heq.1
    subst hg
    have hev := evalInt_ctaUniform_eq cuts L cid M₀ t₁ t₂ iters huni.1
    have ih := evalBar0SkelCount_uniform_go cuts L cid M₀ t₁ t₂ fuel iters heq.2 huni.2
    simp only [evalBar0SkelCount, evalBar0SkelItemCount, hev, ih]
  | fuel + 1, iters, .loop d₁ lg₁ tr₁ b₁ :: xs, .loop d₂ lg₂ tr₂ b₂ :: ys, heq, huni => by
    simp only [bar0SkelEqGo, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨⟨hd, hlg⟩, htr⟩, hb⟩, hrest⟩ := heq
    subst hd
    have hlg' : lg₁ = lg₂ := (symTermEq_iff _ _).mp hlg
    have htr' : tr₁ = tr₂ := (symTermEq_iff _ _).mp htr
    subst hlg'; subst htr'
    obtain ⟨⟨hlg_u, htr_u, hb_u⟩, hrest_u⟩ := huni
    have hlg_ev := evalInt_ctaUniform_eq cuts L cid M₀ t₁ t₂ iters hlg_u
    have htr_ev := evalInt_ctaUniform_eq cuts L cid M₀ t₁ t₂ iters htr_u
    have ihRest := evalBar0SkelCount_uniform_go cuts L cid M₀ t₁ t₂ fuel iters hrest hrest_u
    simp only [evalBar0SkelCount, evalBar0SkelItemCount, hlg_ev, htr_ev, ihRest]
    congr 1
    split
    · rfl
    · congr 1
      funext acc k
      rw [evalBar0SkelCount_uniform_go cuts L cid M₀ t₁ t₂ fuel ((d₁, k) :: iters) hb hb_u]
  | _ + 1, _, [], _ :: _, h, _ => by simp [bar0SkelEqGo] at h
  | _ + 1, _, _ :: _, [], h, _ => by simp [bar0SkelEqGo] at h
  | _ + 1, _, .bar _ :: _, .loop _ _ _ _ :: _, h, _ => by simp [bar0SkelEqGo] at h
  | _ + 1, _, .loop _ _ _ _ :: _, .bar _ :: _, h, _ => by simp [bar0SkelEqGo] at h

private theorem evalBar0SkelCount_uniform (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (t₁ t₂ : Nat) (iters : List (Nat × Nat)) {sk₁ sk₂ : List Bar0SkelItem}
    (heq : bar0SkelEq sk₁ sk₂ = true) (huni : Bar0SkelUniform sk₁) :
    evalBar0SkelCount cuts L cid M₀ t₁ iters sk₁ =
      evalBar0SkelCount cuts L cid M₀ t₂ iters sk₂ :=
  evalBar0SkelCount_uniform_go cuts L cid M₀ t₁ t₂ 256 iters heq huni

private theorem extractBar0SkelGo_count (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (t ntid : Nat) :
    ∀ (fuel : Nat) (iters : List (Nat × Nat)) {items : List SyncItemSummary} {sk : List Bar0SkelItem},
      extractBar0SkelGo ntid fuel items = some sk →
      Bar0SkelUniform sk ∧
      (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ iters items).1.count (.contrib (barObjId 0) 1, 0, true) =
        evalBar0SkelCount cuts L cid M₀ t iters sk
  | 0, _, _, _, h => by simp [extractBar0SkelGo] at h
  | _ + 1, _, [], sk, h => by
    simp only [extractBar0SkelGo, Option.some.injEq] at h; subst h
    exact ⟨trivial, by simp [DlfSummary.evalItems, evalBar0SkelCount]⟩
  | fuel + 1, iters, .op site place g op num :: rest, sk, h => by
    cases op with
    | barSync id cnt? =>
      cases id with
      | zero =>
        simp only [extractBar0SkelGo, Bool.and_eq_true] at h
        split_ifs at h with hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨sk', hrest, rfl⟩ := h
        obtain ⟨huni', hcnt'⟩ := extractBar0SkelGo_count cuts L cid M₀ t ntid fuel iters hrest
        refine ⟨⟨hc.1, huni'⟩, ?_⟩
        simp only [DlfSummary.evalItems, evalBar0SkelCount, evalBar0SkelItemCount]
        by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g = some 1
        · simp [hgd, hcnt', Nat.add_comm]
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true := by simp [bne, hgd]
          have hbeq : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g == some 1) = false := by simp [hgd]
          simp [hne, hbeq, hcnt']
      | succ _ => simp [extractBar0SkelGo] at h
    | warpCollective _ _ =>
      simp only [extractBar0SkelGo] at h
      obtain ⟨huni', hcnt'⟩ := extractBar0SkelGo_count cuts L cid M₀ t ntid fuel iters h
      refine ⟨huni', ?_⟩
      simp only [DlfSummary.evalItems]
      split_ifs <;> simp [hcnt']
    | cpIssue _ _ =>
      simp only [extractBar0SkelGo] at h
      obtain ⟨huni', hcnt'⟩ := extractBar0SkelGo_count cuts L cid M₀ t ntid fuel iters h
      refine ⟨huni', ?_⟩
      simp only [DlfSummary.evalItems]
      split_ifs <;> simp [hcnt']
    | cpWait _ =>
      simp only [extractBar0SkelGo] at h
      obtain ⟨huni', hcnt'⟩ := extractBar0SkelGo_count cuts L cid M₀ t ntid fuel iters h
      refine ⟨huni', ?_⟩
      simp only [DlfSummary.evalItems]
      split_ifs <;> simp [hcnt']
    | _ => simp [extractBar0SkelGo] at h
  | fuel + 1, iters, .loop d site place lg trips th body :: rest, sk, h => by
    simp only [extractBar0SkelGo] at h
    by_cases hnb : DlfSummary.itemsNoBarSync body = true
    · simp only [hnb, ↓reduceIte] at h
      obtain ⟨huni', hcnt'⟩ := extractBar0SkelGo_count cuts L cid M₀ t ntid fuel iters (items := rest) h
      refine ⟨huni', ?_⟩
      have hfold : ∀ (ks : List Nat),
          ks.foldl (fun (aAcc, cAcc) k =>
            let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ ((d, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)) ([], []) = ([], []) := by
        intro ks
        induction ks with
        | nil => rfl
        | cons k ks' ihk =>
          dsimp only [List.foldl_cons]
          rw [evalItems_of_noBarSync_pt _ _ (DlfSummary.syncItemsFuel body) body _ hnb]
          simpa using ihk
      simp only [DlfSummary.evalItems]
      split_ifs
      · simp [hcnt']
      · simp [hfold, hcnt']
    · have hnbf : DlfSummary.itemsNoBarSync body = false := Bool.eq_false_iff.mpr hnb
      simp only [hnbf, Bool.false_eq_true, ↓reduceIte] at h
      cases hbg : extractBar0SkelGo ntid fuel body with
      | none => rw [hbg] at h; cases h
      | some bSkel =>
        rw [hbg] at h
        cases bSkel with
        | nil =>
          obtain ⟨huni', hcnt'⟩ := extractBar0SkelGo_count cuts L cid M₀ t ntid fuel iters (items := rest) h
          refine ⟨huni', ?_⟩
          have hzero : ∀ k, (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ ((d, k) :: iters) body).1.count
              (.contrib (barObjId 0) 1, 0, true) = 0 := by
            intro k
            have := (extractBar0SkelGo_count cuts L cid M₀ t ntid fuel ((d, k) :: iters) hbg).2
            simpa [evalBar0SkelCount] using this
          have hfold0 : ∀ (ks : List Nat) (acc : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))),
              acc.1.count (SyncAct.contrib (barObjId 0) 1, (0 : ℤ), true) = 0 →
              (ks.foldl (fun (aAcc, cAcc) k =>
                let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ ((d, k) :: iters) body
                (aAcc ++ bA, cAcc ++ bC)) acc).1.count (SyncAct.contrib (barObjId 0) 1, (0 : ℤ), true) = 0 := by
            intro ks
            induction ks with
            | nil => intro acc ha; exact ha
            | cons k ks' ihk =>
              intro acc ha
              dsimp only [List.foldl_cons]
              apply ihk
              simp [List.count_append, ha, hzero k]
          simp only [DlfSummary.evalItems]
          split_ifs
          · simp [hcnt']
          · simp [List.count_append, hfold0 _ ([], []) rfl, hcnt']
        | cons b0 bs' =>
          by_cases hlt_uni : (isCtaUniformTerm lg && isCtaUniformTerm trips) = true
          · simp only [hlt_uni, ↓reduceIte, Option.map_eq_some_iff] at h
            simp only [Bool.and_eq_true] at hlt_uni
            obtain ⟨sk', hrest, rfl⟩ := h
            obtain ⟨huni', hcnt'⟩ := extractBar0SkelGo_count cuts L cid M₀ t ntid fuel iters (items := rest) hrest
            have hb_uni : Bar0SkelUniform (b0 :: bs') :=
              (extractBar0SkelGo_count cuts L cid M₀ t ntid fuel ((d, 0) :: iters) hbg).1
            refine ⟨⟨⟨hlt_uni.1, hlt_uni.2, hb_uni⟩, huni'⟩, ?_⟩
            have hfold_cnt : ∀ (ks : List Nat) (acc : List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))) (nAcc : Nat),
                acc.1.count (SyncAct.contrib (barObjId 0) 1, (0 : ℤ), true) = nAcc →
                (ks.foldl (fun (aAcc, cAcc) k =>
                  let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ ((d, k) :: iters) body
                  (aAcc ++ bA, cAcc ++ bC)) acc).1.count (SyncAct.contrib (barObjId 0) 1, (0 : ℤ), true) =
                ks.foldl (fun a k =>
                  a + evalBar0SkelCount cuts L cid M₀ t ((d, k) :: iters) (b0 :: bs')) nAcc := by
              intro ks
              induction ks with
              | nil => intro acc nAcc hacc; exact hacc
              | cons k ks' ihk =>
                intro acc nAcc hacc
                dsimp only [List.foldl_cons]
                apply ihk
                rw [List.count_append, hacc, (extractBar0SkelGo_count cuts L cid M₀ t ntid fuel ((d, k) :: iters) hbg).2]
            simp only [DlfSummary.evalItems, evalBar0SkelCount, evalBar0SkelItemCount]
            split_ifs
            · simp [hcnt']
            · simp only [List.count_append, hcnt']
              congr 1
              exact hfold_cnt _ ([], []) 0 rfl
          · have hltf : (isCtaUniformTerm lg && isCtaUniformTerm trips) = false := Bool.eq_false_iff.mpr hlt_uni
            simp only [hltf, Bool.false_eq_true, ↓reduceIte] at h
            cases h

private theorem extractBar0Skel_count (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (t ntid : Nat) (iters : List (Nat × Nat)) {items : List SyncItemSummary} {sk : List Bar0SkelItem}
    (h : extractBar0Skel ntid items = some sk) :
    Bar0SkelUniform sk ∧
    (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ iters items).1.count (.contrib (barObjId 0) 1, 0, true) =
      evalBar0SkelCount cuts L cid M₀ t iters sk :=
  extractBar0SkelGo_count cuts L cid M₀ t ntid 256 iters h

/-! ### `RawBarCpInv` preservation through `evalItems` under `checkGroupCpAsyncGo` -/

private theorem collectInnerLoopCpIssues_spec {maxCp : Nat} {tr1 : SymTerm} :
    ∀ {body : List SyncItemSummary} {seenCps : List Nat} {innerIss : List (Nat × SymTerm)} {seen' : List Nat},
      collectInnerLoopCpIssues maxCp tr1 seenCps body = some (innerIss, seen') →
      (∀ c ∈ seenCps, c ∈ seen') ∧
      (∀ c g, (c, g) ∈ innerIss → c < maxCp ∧ c ∈ seen' ∧ c ∉ seenCps) ∧
      (innerIss.map (·.1)).Nodup ∧
      (∀ c ∈ seen', c ∈ seenCps ∨ ∃ g, (c, g) ∈ innerIss) := by
  intro body
  induction body with
  | nil =>
    intro seenCps innerIss seen' h
    simp only [collectInnerLoopCpIssues, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => h, (fun _ _ h => by cases h), List.nodup_nil, fun _ h => Or.inl h⟩
  | cons item rest ih =>
    intro seenCps innerIss seen' h
    cases item with
    | op _ _ g op _ =>
      cases op with
      | cpIssue sl gr =>
        simp only [collectInnerLoopCpIssues] at h
        split_ifs at h with hseq
        cases hm : matchCpSlotIter01 maxCp tr1 sl with
        | none => rw [hm] at h; cases h
        | some cpIdx =>
          rw [hm] at h
          dsimp only at h
          split_ifs at h with hnot
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨iss', sn'⟩, hrest, heq⟩ := h
          injection heq with his hsn; subst his; subst hsn
          have hcp_lt : cpIdx < maxCp := by
            unfold matchCpSlotIter01 at hm
            split at hm
            · split_ifs at hm with hc
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              injection hm with h1; omega
            · cases hm
          have hcp_not : cpIdx ∉ seenCps := by
            intro hmem
            have h1 : seenCps.contains cpIdx = true := List.contains_iff_mem.mpr hmem
            rw [h1] at hnot; cases hnot
          obtain ⟨hsub, hmem, hnd, hcov⟩ := ih hrest
          refine ⟨fun c hc => hsub c (List.mem_cons_of_mem _ hc), ?_, ?_, ?_⟩
          · intro c g' hcg
            rcases List.mem_cons.mp hcg with h0 | h0
            · injection h0 with h1 _; rw [h1]
              exact ⟨hcp_lt, hsub cpIdx (List.mem_cons_self ..), hcp_not⟩
            · obtain ⟨hlt, hsn_m, hnot'⟩ := hmem c g' h0
              exact ⟨hlt, hsn_m, fun h => hnot' (List.mem_cons_of_mem _ h)⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hnd⟩
            intro hmem_m
            obtain ⟨⟨c, g'⟩, hcg, rfl⟩ := List.mem_map.mp hmem_m
            exact (hmem c g' hcg).2.2 (List.mem_cons_self ..)
          · intro c hc
            rcases hcov c hc with h1 | ⟨g', h2⟩
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact Or.inr ⟨g, List.mem_cons_self ..⟩
              · exact Or.inl h1'
            · exact Or.inr ⟨g', List.mem_cons_of_mem _ h2⟩
      | barSync id _ =>
        cases id with
        | zero => exact ih h
        | succ _ => simp [collectInnerLoopCpIssues] at h
      | warpCollective _ _ | cpWait _ => exact ih h
      | _ => simp [collectInnerLoopCpIssues] at h
    | loop _ _ _ _ _ _ inner =>
      simp only [collectInnerLoopCpIssues] at h
      split_ifs at h
      exact ih h

private theorem collectInnerLoopCpIssues_mono_seen {maxCp : Nat} {tr1 : SymTerm} :
    ∀ {body : List SyncItemSummary} {seen1 seen2 : List Nat} {innerIss : List (Nat × SymTerm)} {seen' : List Nat},
      (∀ x ∈ seen1, x ∈ seen2) →
      collectInnerLoopCpIssues maxCp tr1 seen2 body = some (innerIss, seen') →
      ∃ seen1', collectInnerLoopCpIssues maxCp tr1 seen1 body = some (innerIss, seen1') := by
  intro body
  induction body with
  | nil =>
    intro seen1 seen2 innerIss seen' _ h
    simp only [collectInnerLoopCpIssues, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨seen1, rfl⟩
  | cons item rest ih =>
    intro seen1 seen2 innerIss seen' hsub h
    cases item with
    | op _ _ g op _ =>
      cases op with
      | cpIssue sl gr =>
        simp only [collectInnerLoopCpIssues] at h ⊢
        split_ifs at h with hseq
        simp only [hseq, ↓reduceIte]
        cases hm : matchCpSlotIter01 maxCp tr1 sl with
        | none => rw [hm] at h; cases h
        | some cpIdx =>
          rw [hm] at h
          dsimp only at h ⊢
          split_ifs at h with hnot
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨iss', sn'⟩, hrest, heq⟩ := h
          injection heq with his hsn; subst his; subst hsn
          have hnot1 : (!seen1.contains cpIdx) = true := by
            by_cases hm1 : seen1.contains cpIdx = true
            · have h2 : seen2.contains cpIdx = true := List.contains_iff_mem.mpr (hsub cpIdx (List.contains_iff_mem.mp hm1))
              rw [h2] at hnot; cases hnot
            · rw [Bool.eq_false_iff.mpr hm1]; rfl
          simp only [hnot1, ↓reduceIte]
          obtain ⟨sn1', hrest1⟩ := ih (seen1 := cpIdx :: seen1) (seen2 := cpIdx :: seen2)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (hsub x hx))
            hrest
          exact ⟨sn1', by simp [hrest1]⟩
      | barSync id _ =>
        cases id with
        | zero => exact ih hsub h
        | succ _ => simp [collectInnerLoopCpIssues] at h
      | warpCollective _ _ | cpWait _ => exact ih hsub h
      | _ => simp [collectInnerLoopCpIssues] at h
    | loop _ _ _ _ _ _ inner =>
      simp only [collectInnerLoopCpIssues] at h ⊢
      split_ifs at h with hnb
      simp only [hnb, ↓reduceIte]
      exact ih hsub h

private theorem collectInnerLoopCpIssues_eval_mem (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    {t k₀ k₁ n₁ maxCp : Nat} {tr1 : SymTerm}
    (hno : noIterVar tr1 = true)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ tr1 = some (n₁ : ℤ)) :
    ∀ {body : List SyncItemSummary} {seenCps : List Nat} {innerIss : List (Nat × SymTerm)} {seen' : List Nat},
      collectInnerLoopCpIssues maxCp tr1 seenCps body = some (innerIss, seen') →
      ∀ c g, (c, g) ∈ innerIss →
        evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g = some 1 →
        (SyncAct.contrib (copyObjId (2 * (((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈
          (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(1, k₁), (0, k₀)] body).1 := by
  intro body
  induction body with
  | nil =>
    intro seenCps innerIss seen' h c g hmem _
    simp only [collectInnerLoopCpIssues, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; cases hmem
  | cons item rest ih =>
    intro seenCps innerIss seen' h c g' hmem hgd
    cases item with
    | op site place g op num =>
      cases op with
      | cpIssue sl gr =>
        simp only [collectInnerLoopCpIssues] at h
        split_ifs at h with hseq
        cases hm : matchCpSlotIter01 maxCp tr1 sl with
        | none => rw [hm] at h; cases h
        | some cpIdx =>
          rw [hm] at h
          dsimp only at h
          split_ifs at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨iss', sn'⟩, hrest, heq⟩ := h
          injection heq with his _; subst his
          rcases List.mem_cons.mp hmem with h0 | h0
          · injection h0 with hc hg; subst hc; rw [hg] at hgd
            have hval := (evalInt_matchCpSlotIter01 (k₀ := k₀) (k₁ := k₁) hno htr hm).2
            simp only [DlfSummary.evalItems]
            have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g != some 1) = false := by
              simp [hgd]
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hval, List.cons_append, List.nil_append]
            exact List.mem_cons_self ..
          · have hih := ih hrest c g' h0 hgd
            simp only [DlfSummary.evalItems]
            split <;> exact List.mem_append_right _ hih
      | barSync id _ =>
        cases id with
        | zero =>
          have hih := ih h c g' hmem hgd
          simp only [DlfSummary.evalItems]
          split <;> exact List.mem_append_right _ hih
        | succ _ => simp [collectInnerLoopCpIssues] at h
      | warpCollective _ _ | cpWait _ =>
        have hih := ih h c g' hmem hgd
        simp only [DlfSummary.evalItems]
        split <;> exact List.mem_append_right _ hih
      | _ => simp [collectInnerLoopCpIssues] at h
    | loop _ _ _ _ _ _ inner =>
      simp only [collectInnerLoopCpIssues] at h
      split_ifs at h
      have hih := ih h c g' hmem hgd
      simp only [DlfSummary.evalItems]
      split <;> exact List.mem_append_right _ hih

private theorem evalInnerLoopBody_inv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    {t k₀ k₁ n₁ maxCp ntid : Nat} {tr1 : SymTerm} (ht : t < 1024)
    (hno : noIterVar tr1 = true)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ tr1 = some (n₁ : ℤ))
    {straightIss outerPfxIss innerLoopIss : List (Nat × SymTerm)}
    {prevRaw : List (SyncAct × ℤ × Bool)}
    (hstraight : ∀ c g, (c, g) ∈ straightIss →
      evalInt (cutThreadEnv cuts L cid t) M₀ g = some 1 →
      (.contrib (copyObjId (2 * (c * 1024 + t))) 1, (0 : ℤ), false) ∈ prevRaw)
    (houterPfx : ∀ c g, (c, g) ∈ outerPfxIss →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀)]) M₀ g = some 1 →
      (.contrib (copyObjId (2 * ((k₀ * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ prevRaw)
    (hprevInner : ∀ d, 0 < d → d ≤ k₁ → ∀ c g, (c, g) ∈ innerLoopIss →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁ - d), (0, k₀)]) M₀ g = some 1 →
      (.contrib (copyObjId (2 * (((k₀ * n₁ + (k₁ - d)) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ prevRaw) :
    ∀ {seenCps seen' : List Nat} {pfxIss issTail : List (Nat × SymTerm)}
      {pfxRaw : List (SyncAct × ℤ × Bool)} {body : List SyncItemSummary},
      collectInnerLoopCpIssues maxCp tr1 seenCps body = some (issTail, seen') →
      checkInnerLoopBodyCpWaits maxCp ntid tr1 straightIss outerPfxIss innerLoopIss pfxIss body = true →
      (∀ c g, (c, g) ∈ pfxIss →
        evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g = some 1 →
        (.contrib (copyObjId (2 * (((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw) →
      let (raw, cps) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(1, k₁), (0, k₀)] body
      (∀ x ∈ raw,
        x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
        (∃ c < maxCp, c ∈ seen' ∧ c ∉ seenCps ∧
          x = (.contrib (copyObjId (2 * (((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false)) ∨
        (∃ gr, gr % 1024 = t ∧ x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false))) ∧
      cps = expectedCopiesOfRaw raw ∧
      (issuedSlotsOfRaw raw).Nodup ∧
      (∀ sl ∈ issuedSlotsOfRaw raw, ∃ c < maxCp, c ∈ seen' ∧ c ∉ seenCps ∧ sl = ((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t) ∧
      (∀ (j gr : Nat),
        raw[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
        (.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false) ∈ prevRaw ++ pfxRaw ∨
        ∃ i < j, raw[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false)) := by
  intro seenCps seen' pfxIss issTail pfxRaw body
  induction body generalizing seenCps seen' pfxIss issTail pfxRaw with
  | nil =>
    intro _ _ _
    simp only [DlfSummary.evalItems]
    exact ⟨(fun _ h => by cases h), rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons item rest ih =>
    intro hcol hchk hpfx
    cases item with
    | op site place g op num =>
      cases op with
      | barSync id cnt? =>
        cases id with
        | zero =>
          simp only [collectInnerLoopCpIssues] at hcol
          simp only [checkInnerLoopBodyCpWaits, Bool.and_eq_true] at hchk
          obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hcol hchk.2 hpfx
          simp only [DlfSummary.evalItems]
          by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g != some 1) = false := by simp [hgd]
            simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inl rfl
              · exact hsh x hx
            · simpa [expectedCopiesOfRaw] using hcp
            · simpa [issuedSlotsOfRaw] using hnd
            · simpa [issuedSlotsOfRaw] using hsl
            · intro j gr hj
              cases j with
              | zero => simp at hj
              | succ j' =>
                rcases hwt j' gr (by simpa using hj) with hm | ⟨i, hij, hi⟩
                · exact Or.inl hm
                · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g != some 1) = true := by simp [bne, hgd]
            simp only [hne, ↓reduceIte, List.nil_append]
            exact ⟨hsh, hcp, hnd, hsl, hwt⟩
        | succ _ => simp [collectInnerLoopCpIssues] at hcol
      | warpCollective _ _ =>
        simp only [collectInnerLoopCpIssues] at hcol
        simp only [checkInnerLoopBodyCpWaits] at hchk
        obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hcol hchk hpfx
        simp only [DlfSummary.evalItems]
        split_ifs <;> exact ⟨hsh, hcp, hnd, hsl, hwt⟩
      | cpIssue sl gr =>
        simp only [collectInnerLoopCpIssues] at hcol
        split_ifs at hcol with hseq
        have hslEq : sl = gr := (symTermEq_iff _ _).mp hseq
        subst hslEq
        cases hm : matchCpSlotIter01 maxCp tr1 sl with
        | none => rw [hm] at hcol; cases hcol
        | some cpIdx =>
          rw [hm] at hcol
          dsimp only at hcol
          split_ifs at hcol with hnot
          simp only [Option.map_eq_some_iff] at hcol
          obtain ⟨⟨iss', sn'⟩, hrestCol, heq⟩ := hcol
          injection heq with _ hsn; subst hsn
          simp only [checkInnerLoopBodyCpWaits, hm] at hchk
          have hcp_not : cpIdx ∉ seenCps := by
            intro hmem
            have h1 : seenCps.contains cpIdx = true := List.contains_iff_mem.mpr hmem
            rw [h1] at hnot; cases hnot
          obtain ⟨hcp_lt, hval⟩ := evalInt_matchCpSlotIter01 (k₀ := k₀) (k₁ := k₁) hno htr hm
          have hsub := (collectInnerLoopCpIssues_spec hrestCol).1
          by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g != some 1) = false := by simp [hgd]
            let curAct : SyncAct × ℤ × Bool := (.contrib (copyObjId (2 * (((k₀ * n₁ + k₁) * maxCp + cpIdx) * 1024 + t))) 1, (0 : ℤ), false)
            have hpfx' : ∀ c g', (c, g') ∈ (cpIdx, g) :: pfxIss →
                evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g' = some 1 →
                (.contrib (copyObjId (2 * (((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ [curAct] := by
              intro c g' hcg hg'
              rcases List.mem_cons.mp hcg with h0 | h0
              · injection h0 with h1 _; subst h1
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              · exact List.mem_append_left _ (hpfx c g' h0 hg')
            obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hrestCol hchk hpfx'
            simp only [DlfSummary.evalItems, hne, Bool.false_eq_true, ↓reduceIte, hval,
              List.cons_append, List.nil_append]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr (Or.inl ⟨cpIdx, hcp_lt, hsub cpIdx (List.mem_cons_self ..), hcp_not, rfl⟩)
              · rcases hsh x hx with h1 | ⟨c, hclt, hcsn, hcnot, rfl⟩ | h3
                · exact Or.inl h1
                · exact Or.inr (Or.inl ⟨c, hclt, hcsn, fun hm => hcnot (List.mem_cons_of_mem _ hm), rfl⟩)
                · exact Or.inr (Or.inr h3)
            · simp only [expectedCopiesOfRaw, copyObjId_even_add_five, hcp]
            · simp only [issuedSlotsOfRaw, copyObjId_even_inv, List.nodup_cons]
              refine ⟨?_, hnd⟩
              intro hmem_sl
              obtain ⟨c, hclt, _, hcnot, heq_sl⟩ := hsl _ hmem_sl
              have hc_eq : c = cpIdx := by
                have hdiv : (((k₀ * n₁ + k₁) * maxCp + cpIdx) * 1024 + t) / 1024 =
                    (((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t) / 1024 := congrArg (· / 1024) heq_sl
                have h1 : (((k₀ * n₁ + k₁) * maxCp + cpIdx) * 1024 + t) / 1024 = (k₀ * n₁ + k₁) * maxCp + cpIdx := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                have h2 : (((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t) / 1024 = (k₀ * n₁ + k₁) * maxCp + c := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                omega
              subst hc_eq
              exact hcnot (List.mem_cons_self ..)
            · intro sl0 hsl0
              simp only [issuedSlotsOfRaw, copyObjId_even_inv, List.mem_cons] at hsl0
              rcases hsl0 with rfl | hsl0
              · exact ⟨cpIdx, hcp_lt, hsub cpIdx (List.mem_cons_self ..), hcp_not, rfl⟩
              · obtain ⟨c, hclt, hcsn, hcnot, rfl⟩ := hsl sl0 hsl0
                exact ⟨c, hclt, hcsn, fun hm => hcnot (List.mem_cons_of_mem _ hm), rfl⟩
            · intro j gr hj
              cases j with
              | zero => simp at hj
              | succ j' =>
                rcases hwt j' gr (by simpa using hj) with hm | ⟨i, hij, hi⟩
                · rw [← List.append_assoc] at hm
                  rcases List.mem_append.mp hm with hm' | hm'
                  · exact Or.inl hm'
                  · simp only [List.mem_singleton] at hm'
                    refine Or.inr ⟨0, by omega, ?_⟩
                    simp only [List.getElem?_cons_zero, Option.some.injEq]
                    exact hm'.symm
                · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g != some 1) = true := by simp [bne, hgd]
            have hpfx' : ∀ c g', (c, g') ∈ (cpIdx, g) :: pfxIss →
                evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g' = some 1 →
                (.contrib (copyObjId (2 * (((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw := by
              intro c g' hcg hg'
              rcases List.mem_cons.mp hcg with h0 | h0
              · injection h0 with _ hgEq; subst hgEq; exact absurd hg' hgd
              · exact hpfx c g' h0 hg'
            obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hrestCol hchk hpfx'
            simp only [DlfSummary.evalItems, hne, ↓reduceIte, List.nil_append]
            refine ⟨?_, hcp, hnd, ?_, hwt⟩
            · intro x hx
              rcases hsh x hx with h1 | ⟨c, hclt, hcsn, hcnot, rfl⟩ | h3
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨c, hclt, hcsn, fun hm => hcnot (List.mem_cons_of_mem _ hm), rfl⟩)
              · exact Or.inr (Or.inr h3)
            · intro sl0 hsl0
              obtain ⟨c, hclt, hcsn, hcnot, rfl⟩ := hsl sl0 hsl0
              exact ⟨c, hclt, hcsn, fun hm => hcnot (List.mem_cons_of_mem _ hm), rfl⟩
      | cpWait gr =>
        simp only [collectInnerLoopCpIssues] at hcol
        simp only [checkInnerLoopBodyCpWaits, Bool.and_eq_true] at hchk
        obtain ⟨hwaitOk, hchkRest⟩ := hchk
        obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hcol hchkRest hpfx
        simp only [DlfSummary.evalItems]
        by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g = some 1
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g != some 1) = false := by simp [hgd]
          set grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ gr).getD (0 : ℤ)).toNat
          have hgr_info : grVal % 1024 = t ∧
              (.contrib (copyObjId (2 * grVal)) 1, (0 : ℤ), false) ∈ prevRaw ++ pfxRaw := by
            rcases Bool.or_eq_true_iff.mp hwaitOk with h123 | h4
            · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
              · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
                · cases hm : matchCpSlotConst maxCp gr with
                  | none => rw [hm] at h1; cases h1
                  | some c =>
                    rw [hm] at h1
                    obtain ⟨⟨c', gIss⟩, hmem_s, hcond⟩ := List.any_eq_true.mp h1
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    obtain ⟨⟨hcEq, hnoIt⟩, himp⟩ := hcond
                    have hv := (evalInt_matchCpSlotConst (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                      (t := t) (iters := [(1, k₁), (0, k₀)]) hm).2
                    have hgd_iss := evalInt_guardImplies himp hgd
                    rw [evalInt_noIterVar M₀ [(1, k₁), (0, k₀)] hnoIt] at hgd_iss
                    refine ⟨by rw [show grVal = c * 1024 + t from hv]; omega, ?_⟩
                    rw [show grVal = c * 1024 + t from hv, ← hcEq]
                    exact List.mem_append_left _ (hstraight c' gIss hmem_s hgd_iss)
                · cases hm : matchCpSlotIter0 maxCp gr with
                  | none => rw [hm] at h2; cases h2
                  | some c =>
                    rw [hm] at h2
                    obtain ⟨⟨c', gIss⟩, hmem_o, hcond⟩ := List.any_eq_true.mp h2
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    obtain ⟨⟨hcEq, hno1⟩, himp⟩ := hcond
                    have hswap : iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)] =
                        iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀), (1, k₁)] := by
                      funext v; cases v with
                      | iter d => cases d with | zero => rfl | succ d' => cases d' <;> rfl
                      | _ => rfl
                    have hv : grVal = (k₀ * maxCp + c) * 1024 + t := by
                      have h1 := (evalInt_matchCpSlotIter0 (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                        (t := t) (k := k₀) (iters := [(1, k₁)]) hm).2
                      simpa [grVal, hswap] using h1
                    have hgd_iss := evalInt_guardImplies himp hgd
                    rw [evalInt_noIter1Var M₀ k₁ k₀ hno1] at hgd_iss
                    refine ⟨by rw [hv]; omega, ?_⟩
                    rw [hv, ← hcEq]
                    exact List.mem_append_left _ (houterPfx c' gIss hmem_o hgd_iss)
              · cases hm : matchCpSlotIter01 maxCp tr1 gr with
                | none => rw [hm] at h3; cases h3
                | some c =>
                  rw [hm] at h3
                  obtain ⟨⟨c', gIss⟩, hmem_p, hcond⟩ := List.any_eq_true.mp h3
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨hcEq, himp⟩ := hcond
                  have hv := (evalInt_matchCpSlotIter01 (k₀ := k₀) (k₁ := k₁) hno htr hm).2
                  have hgd_iss := evalInt_guardImplies himp hgd
                  refine ⟨by rw [show grVal = ((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t from hv]; omega, ?_⟩
                  rw [show grVal = ((k₀ * n₁ + k₁) * maxCp + c) * 1024 + t from hv, ← hcEq]
                  exact List.mem_append_right _ (hpfx c' gIss hmem_p hgd_iss)
            · cases hm : matchCpSlotIter01Sub maxCp tr1 gr with
              | none => rw [hm] at h4; cases h4
              | some cd =>
                rcases cd with ⟨c, delta⟩
                rw [hm] at h4
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
                obtain ⟨⟨hdpos, hle_g⟩, hany⟩ := h4
                obtain ⟨⟨c', gIss⟩, hmem_l, hcond⟩ := List.any_eq_true.mp hany
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨⟨hcEq, hsafe⟩, himp⟩ := hcond
                have hdk : delta ≤ k₁ := evalInt_guardImpliesLeIter1 hle_g hgd
                have hv := (evalInt_matchCpSlotIter01Sub (k₀ := k₀) (k₁ := k₁) hno htr hm hdk).2.2
                have hgd_shift := evalInt_guardImplies himp hgd
                rw [evalInt_shiftIter1Term _ _ [(0, k₀)] hdk hsafe] at hgd_shift
                refine ⟨by rw [show grVal = ((k₀ * n₁ + (k₁ - delta)) * maxCp + c) * 1024 + t from hv]; omega, ?_⟩
                rw [show grVal = ((k₀ * n₁ + (k₁ - delta)) * maxCp + c) * 1024 + t from hv, ← hcEq]
                exact List.mem_append_left _ (hprevInner delta hdpos hdk c' gIss hmem_l hgd_shift)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr (Or.inr ⟨grVal, hgr_info.1, rfl⟩)
            · exact hsh x hx
          · simpa [expectedCopiesOfRaw] using hcp
          · simpa [issuedSlotsOfRaw] using hnd
          · simpa [issuedSlotsOfRaw] using hsl
          · intro j gr' hj
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
                SyncAct.waitParity.injEq] at hj
              have hgrEq : grVal = gr' := by
                have := hj.1.1; simp only [copyObjId] at this; omega
              subst hgrEq
              exact Or.inl hgr_info.2
            | succ j' =>
              rcases hwt j' gr' (by simpa using hj) with hm | ⟨i, hij, hi⟩
              · exact Or.inl hm
              · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ g != some 1) = true := by simp [bne, hgd]
          simp only [hne, ↓reduceIte, List.nil_append]
          exact ⟨hsh, hcp, hnd, hsl, hwt⟩
      | _ => simp [collectInnerLoopCpIssues] at hcol
    | loop d _ _ _ _ _ inner =>
      simp only [collectInnerLoopCpIssues] at hcol
      split_ifs at hcol with hnb
      simp only [checkInnerLoopBodyCpWaits, hnb, Bool.true_and] at hchk
      obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hcol hchk hpfx
      have hfold : ∀ (ks : List Nat),
          ks.foldl (fun (aA, cA) k' =>
            let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ ((d, k') :: [(1, k₁), (0, k₀)]) inner
            (aA ++ bA, cA ++ bC)) ([], []) = ([], []) := by
        intro ks
        induction ks with
        | nil => rfl
        | cons k' ks' ihk =>
          dsimp only [List.foldl_cons]
          rw [evalItems_of_noBarSync_pt _ _ (DlfSummary.syncItemsFuel inner) inner _ hnb]
          simpa using ihk
      simp only [DlfSummary.evalItems]
      split_ifs
      · simp only [List.nil_append]; exact ⟨hsh, hcp, hnd, hsl, hwt⟩
      · simp only [hfold, List.nil_append]; exact ⟨hsh, hcp, hnd, hsl, hwt⟩

private theorem collectLoopCpIssues_spec {maxCp : Nat} :
    ∀ {body : List SyncItemSummary} {seenCps : List Nat}
      {loopIss innerCpTrips : List (Nat × SymTerm)} {seen' : List Nat},
      collectLoopCpIssues maxCp seenCps body = some (loopIss, innerCpTrips, seen') →
      (∀ c ∈ seenCps, c ∈ seen') ∧
      (∀ c g, (c, g) ∈ loopIss → c < maxCp ∧ c ∈ seen' ∧ c ∉ seenCps) ∧
      (∀ c tr1, (c, tr1) ∈ innerCpTrips → c < maxCp ∧ c ∈ seen' ∧ c ∉ seenCps ∧ noIterVar tr1 = true) ∧
      (∀ c tr1 tr2, (c, tr1) ∈ innerCpTrips → (c, tr2) ∈ innerCpTrips → tr1 = tr2) ∧
      (∀ c g tr1, (c, g) ∈ loopIss → (c, tr1) ∈ innerCpTrips → False) := by
  intro body
  induction body with
  | nil =>
    intro seenCps loopIss innerCpTrips seen' h
    simp only [collectLoopCpIssues, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ h => h, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | cons item rest ih =>
    intro seenCps loopIss innerCpTrips seen' h
    cases item with
    | op _ _ g op _ =>
      cases op with
      | cpIssue sl gr =>
        simp only [collectLoopCpIssues] at h
        split_ifs at h with hseq
        cases hm : matchCpSlotIter0 maxCp sl with
        | none => rw [hm] at h; cases h
        | some cpIdx =>
          rw [hm] at h
          dsimp only at h
          split_ifs at h with hnot
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨iss', inn', sn'⟩, hrest, heq⟩ := h
          injection heq with his hrest2; injection hrest2 with hinn hsn
          subst his; subst hinn; subst hsn
          have hcp_lt : cpIdx < maxCp := by
            unfold matchCpSlotIter0 at hm
            split at hm
            · split_ifs at hm with hc
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              injection hm with h1; omega
            · cases hm
          have hcp_not : cpIdx ∉ seenCps := by
            intro hmem
            have h1 : seenCps.contains cpIdx = true := List.contains_iff_mem.mpr hmem
            rw [h1] at hnot; cases hnot
          obtain ⟨hsub, hmem, hinn_m, hunq, hdisj⟩ := ih hrest
          refine ⟨fun c hc => hsub c (List.mem_cons_of_mem _ hc), ?_, ?_, hunq, ?_⟩
          · intro c g' hcg
            rcases List.mem_cons.mp hcg with h0 | h0
            · injection h0 with h1 _; rw [h1]
              exact ⟨hcp_lt, hsub cpIdx (List.mem_cons_self ..), hcp_not⟩
            · obtain ⟨hlt, hsn_m, hnot'⟩ := hmem c g' h0
              exact ⟨hlt, hsn_m, fun h => hnot' (List.mem_cons_of_mem _ h)⟩
          · intro c tr1 hct
            obtain ⟨hlt, hsn_m, hnot', hno⟩ := hinn_m c tr1 hct
            exact ⟨hlt, hsn_m, fun h => hnot' (List.mem_cons_of_mem _ h), hno⟩
          · intro c g' tr1 hcg hct
            rcases List.mem_cons.mp hcg with h0 | h0
            · injection h0 with h1 _; subst h1
              exact (hinn_m c tr1 hct).2.2.1 (List.mem_cons_self ..)
            · exact hdisj c g' tr1 h0 hct
      | barSync id _ =>
        cases id with
        | zero => exact ih h
        | succ _ => simp [collectLoopCpIssues] at h
      | warpCollective _ _ | cpWait _ => exact ih h
      | _ => simp [collectLoopCpIssues] at h
    | loop d _ _ _ tr1 _ inner =>
      simp only [collectLoopCpIssues] at h
      split_ifs at h with hnb hd1
      · exact ih h
      · simp only [Bool.and_eq_true, beq_iff_eq] at hd1
        obtain ⟨hd1', hnoTr1⟩ := hd1
        cases hin : collectInnerLoopCpIssues maxCp tr1 seenCps inner with
        | none => rw [hin] at h; cases h
        | some p =>
          rcases p with ⟨innerIss, seen1⟩
          rw [hin] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨iss', inn', sn'⟩, hrest, heq⟩ := h
          injection heq with his hrest2; injection hrest2 with hinn hsn
          subst his; subst hinn; subst hsn
          obtain ⟨hsub1, hmem1, _, _⟩ := collectInnerLoopCpIssues_spec hin
          obtain ⟨hsub2, hmem2, hinn2, hunq2, hdisj2⟩ := ih hrest
          refine ⟨fun c hc => hsub2 c (hsub1 c hc), ?_, ?_, ?_, ?_⟩
          · intro c g' hcg
            obtain ⟨hlt, hsn_m, hnot1⟩ := hmem2 c g' hcg
            exact ⟨hlt, hsn_m, fun h => hnot1 (hsub1 c h)⟩
          · intro c tr hct
            rcases List.mem_append.mp hct with h1 | h2
            · obtain ⟨⟨c', g'⟩, hmem_i, heq_c⟩ := List.mem_map.mp h1
              injection heq_c with hcEq htrEq; subst hcEq; subst htrEq
              obtain ⟨hlt, hsn1, hnot0⟩ := hmem1 c' g' hmem_i
              exact ⟨hlt, hsub2 c' hsn1, hnot0, hnoTr1⟩
            · obtain ⟨hlt, hsn_m, hnot1, hno⟩ := hinn2 c tr h2
              exact ⟨hlt, hsn_m, fun h => hnot1 (hsub1 c h), hno⟩
          · intro c t1 t2 h1 h2
            rcases List.mem_append.mp h1 with ha | hb <;> rcases List.mem_append.mp h2 with hc | hd
            · obtain ⟨⟨_, _⟩, _, he1⟩ := List.mem_map.mp ha
              obtain ⟨⟨_, _⟩, _, he2⟩ := List.mem_map.mp hc
              injection he1 with _ ht1; injection he2 with _ ht2; rw [← ht1, ← ht2]
            · obtain ⟨⟨c', g'⟩, hmi, he1⟩ := List.mem_map.mp ha
              injection he1 with hcEq _; subst hcEq
              exact absurd (hmem1 c' g' hmi).2.1 (hinn2 c' t2 hd).2.2.1
            · obtain ⟨⟨c', g'⟩, hmi, he2⟩ := List.mem_map.mp hc
              injection he2 with hcEq _; subst hcEq
              exact absurd (hmem1 c' g' hmi).2.1 (hinn2 c' t1 hb).2.2.1
            · exact hunq2 c t1 t2 hb hd
          · intro c g' tr hcg hct
            rcases List.mem_append.mp hct with h1 | h2
            · obtain ⟨⟨c', g1⟩, hmi, he1⟩ := List.mem_map.mp h1
              injection he1 with hcEq _; subst hcEq
              exact (hmem2 c' g' hcg).2.2 (hmem1 c' g1 hmi).2.1
            · exact hdisj2 c g' tr hcg h2

/-- Any outer `cpIssue` recorded in `collectLoopCpIssues` whose guard holds at iteration `k` actually
appears in `(evalItems ... [(0, k)] body).1` at slot `(k * maxCp + cpIdx) * 1024 + t`. -/
private theorem collectLoopCpIssues_eval_mem (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    {t k maxCp : Nat} :
    ∀ {body : List SyncItemSummary} {seenCps : List Nat}
      {loopIss innerCpTrips : List (Nat × SymTerm)} {seen' : List Nat},
      collectLoopCpIssues maxCp seenCps body = some (loopIss, innerCpTrips, seen') →
      ∀ c g, (c, g) ∈ loopIss →
        evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g = some 1 →
        (SyncAct.contrib (copyObjId (2 * ((k * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈
          (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, k)] body).1 := by
  intro body
  induction body with
  | nil =>
    intro seenCps loopIss innerCpTrips seen' h c g hmem _
    simp only [collectLoopCpIssues, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; cases hmem
  | cons item rest ih =>
    intro seenCps loopIss innerCpTrips seen' h c g' hmem hgd
    cases item with
    | op site place g op num =>
      cases op with
      | cpIssue sl gr =>
        simp only [collectLoopCpIssues] at h
        split_ifs at h with hseq
        cases hm : matchCpSlotIter0 maxCp sl with
        | none => rw [hm] at h; cases h
        | some cpIdx =>
          rw [hm] at h
          dsimp only at h
          split_ifs at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨iss', inn', sn'⟩, hrest, heq⟩ := h
          injection heq with his _; subst his
          rcases List.mem_cons.mp hmem with h0 | h0
          · injection h0 with hc hg; subst hc; rw [hg] at hgd
            have hval := (evalInt_matchCpSlotIter0 (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
              (t := t) (k := k) (iters := []) hm).2
            simp only [DlfSummary.evalItems]
            have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g != some 1) = false := by
              simp [hgd]
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hval, List.cons_append, List.nil_append]
            exact List.mem_cons_self ..
          · have hih := ih hrest c g' h0 hgd
            simp only [DlfSummary.evalItems]
            split <;> exact List.mem_append_right _ hih
      | barSync id _ =>
        cases id with
        | zero =>
          have hih := ih h c g' hmem hgd
          simp only [DlfSummary.evalItems]
          split <;> exact List.mem_append_right _ hih
        | succ _ => simp [collectLoopCpIssues] at h
      | warpCollective _ _ | cpWait _ =>
        have hih := ih h c g' hmem hgd
        simp only [DlfSummary.evalItems]
        split <;> exact List.mem_append_right _ hih
      | _ => simp [collectLoopCpIssues] at h
    | loop d _ _ _ tr1 _ inner =>
      simp only [collectLoopCpIssues] at h
      split_ifs at h with hnb hd1
      · have hih := ih h c g' hmem hgd
        simp only [DlfSummary.evalItems]
        split <;> exact List.mem_append_right _ hih
      · cases hin : collectInnerLoopCpIssues maxCp tr1 seenCps inner with
        | none => rw [hin] at h; cases h
        | some p =>
          rcases p with ⟨innerIss, seen1⟩
          rw [hin] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨iss', inn', sn'⟩, hrest, heq⟩ := h
          injection heq with his _; subst his
          have hih := ih hrest c g' hmem hgd
          simp only [DlfSummary.evalItems]
          split <;> exact List.mem_append_right _ hih

/-- Single-iteration evaluation invariant of a depth-0 loop body (possibly containing nested depth-1
loops) passing `collectLoopCpIssues` + `checkLoopBodyCpWaits`. -/
private theorem evalLoopBody_inv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    {t k maxCp ntid : Nat} (ht : t < 1024)
    {straightIss : List (Nat × SymTerm)}
    {prevLoops : List (SymTerm × SymTerm × List (Nat × SymTerm))}
    {loopIss : List (Nat × SymTerm)}
    {prevRaw : List (SyncAct × ℤ × Bool)}
    (hstraight : ∀ c g, (c, g) ∈ straightIss →
      evalInt (cutThreadEnv cuts L cid t) M₀ g = some 1 →
      (.contrib (copyObjId (2 * (c * 1024 + t))) 1, (0 : ℤ), false) ∈ prevRaw)
    (hprevLoops : ∀ lg₁ trips₁ loopIss₁, (lg₁, trips₁, loopIss₁) ∈ prevLoops →
      evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 →
      ∀ k₁ < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₁).getD (0 : ℤ)).toNat,
      ∀ c g, (c, g) ∈ loopIss₁ →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ g = some 1 →
      (.contrib (copyObjId (2 * ((k₁ * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ prevRaw)
    (hprevIter : ∀ d, 0 < d → d ≤ k → ∀ c g, (c, g) ∈ loopIss →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k - d)]) M₀ g = some 1 →
      (.contrib (copyObjId (2 * (((k - d) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ prevRaw) :
    ∀ {seenCps seen' : List Nat} {pfxIss issTail innerTail : List (Nat × SymTerm)}
      {pfxRaw : List (SyncAct × ℤ × Bool)} {body : List SyncItemSummary},
      collectLoopCpIssues maxCp seenCps body = some (issTail, innerTail, seen') →
      checkLoopBodyCpWaits maxCp ntid straightIss prevLoops loopIss pfxIss body = true →
      (∀ c g, (c, g) ∈ pfxIss →
        evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g = some 1 →
        (.contrib (copyObjId (2 * ((k * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw) →
      let (raw, cps) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, k)] body
      (∀ x ∈ raw,
        x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
        (∃ sl, sl % 1024 = t ∧ x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
        (∃ gr, gr % 1024 = t ∧ x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false))) ∧
      cps = expectedCopiesOfRaw raw ∧
      (issuedSlotsOfRaw raw).Nodup ∧
      (∀ sl ∈ issuedSlotsOfRaw raw, ∃ c < maxCp, c ∈ seen' ∧ c ∉ seenCps ∧
        ((sl = (k * maxCp + c) * 1024 + t ∧ ∀ tr1, (c, tr1) ∉ innerTail) ∨
         (∃ tr1, (c, tr1) ∈ innerTail ∧
           ∃ j < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat,
             sl = ((k * ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat + j) * maxCp + c) * 1024 + t))) ∧
      (∀ (j gr : Nat),
        raw[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
        (.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false) ∈ prevRaw ++ pfxRaw ∨
        ∃ i < j, raw[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false)) := by
  intro seenCps seen' pfxIss issTail innerTail pfxRaw body
  induction body generalizing seenCps seen' pfxIss issTail innerTail pfxRaw with
  | nil =>
    intro hcol _ _
    simp only [DlfSummary.evalItems]
    exact ⟨(fun _ h => by cases h), rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons item rest ih =>
    intro hcol hchk hpfx
    cases item with
    | op site place g op num =>
      cases op with
      | barSync id cnt? =>
        cases id with
        | zero =>
          simp only [collectLoopCpIssues] at hcol
          simp only [checkLoopBodyCpWaits, Bool.and_eq_true] at hchk
          obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hcol hchk.2 hpfx
          simp only [DlfSummary.evalItems]
          by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g != some 1) = false := by simp [hgd]
            simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inl rfl
              · exact hsh x hx
            · simpa [expectedCopiesOfRaw] using hcp
            · simpa [issuedSlotsOfRaw] using hnd
            · simpa [issuedSlotsOfRaw] using hsl
            · intro j gr hj
              cases j with
              | zero => simp at hj
              | succ j' =>
                rcases hwt j' gr (by simpa using hj) with hm | ⟨i, hij, hi⟩
                · exact Or.inl hm
                · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g != some 1) = true := by simp [bne, hgd]
            simp only [hne, ↓reduceIte, List.nil_append]
            exact ⟨hsh, hcp, hnd, hsl, hwt⟩
        | succ _ => simp [collectLoopCpIssues] at hcol
      | warpCollective _ _ =>
        simp only [collectLoopCpIssues] at hcol
        simp only [checkLoopBodyCpWaits] at hchk
        obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hcol hchk hpfx
        simp only [DlfSummary.evalItems]
        split_ifs <;> exact ⟨hsh, hcp, hnd, hsl, hwt⟩
      | cpIssue sl gr =>
        simp only [collectLoopCpIssues] at hcol
        split_ifs at hcol with hseq
        have hslEq : sl = gr := (symTermEq_iff _ _).mp hseq
        subst hslEq
        cases hm : matchCpSlotIter0 maxCp sl with
        | none => rw [hm] at hcol; cases hcol
        | some cpIdx =>
          rw [hm] at hcol
          dsimp only at hcol
          split_ifs at hcol with hnot
          simp only [Option.map_eq_some_iff] at hcol
          obtain ⟨⟨iss', inn', sn'⟩, hrestCol, heq⟩ := hcol
          injection heq with _ hrest2; injection hrest2 with hinn hsn
          dsimp only at hinn hsn; subst inn'; subst sn'
          simp only [checkLoopBodyCpWaits, hm] at hchk
          have hcp_not : cpIdx ∉ seenCps := by
            intro hmem
            have h1 : seenCps.contains cpIdx = true := List.contains_iff_mem.mpr hmem
            rw [h1] at hnot; cases hnot
          obtain ⟨hcp_lt, hval⟩ := evalInt_matchCpSlotIter0 (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
            (t := t) (k := k) (iters := []) hm
          have hrestSpec := collectLoopCpIssues_spec hrestCol
          have hsub := hrestSpec.1
          have hcp_not_inn : ∀ tr1, (cpIdx, tr1) ∉ innerTail := by
            intro tr1 hmem
            exact (hrestSpec.2.2.1 cpIdx tr1 hmem).2.2.1 (List.mem_cons_self ..)
          by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g != some 1) = false := by simp [hgd]
            let curAct : SyncAct × ℤ × Bool := (.contrib (copyObjId (2 * ((k * maxCp + cpIdx) * 1024 + t))) 1, (0 : ℤ), false)
            have hpfx' : ∀ c g', (c, g') ∈ (cpIdx, g) :: pfxIss →
                evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g' = some 1 →
                (.contrib (copyObjId (2 * ((k * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ [curAct] := by
              intro c g' hcg hg'
              rcases List.mem_cons.mp hcg with h0 | h0
              · injection h0 with h1 _; subst h1
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              · exact List.mem_append_left _ (hpfx c g' h0 hg')
            obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hrestCol hchk hpfx'
            simp only [DlfSummary.evalItems, hne, Bool.false_eq_true, ↓reduceIte, hval,
              List.cons_append, List.nil_append]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr (Or.inl ⟨(k * maxCp + cpIdx) * 1024 + t, by omega, rfl⟩)
              · exact hsh x hx
            · simp only [expectedCopiesOfRaw, copyObjId_even_add_five, hcp]
            · simp only [issuedSlotsOfRaw, copyObjId_even_inv, List.nodup_cons]
              refine ⟨?_, hnd⟩
              intro hmem_sl
              obtain ⟨c, hclt, _, hcnot, hform⟩ := hsl _ hmem_sl
              have hq : ∃ q, (k * maxCp + cpIdx) * 1024 + t = (q * maxCp + c) * 1024 + t := by
                rcases hform with ⟨heq_sl, _⟩ | ⟨tr1, _, j, _, heq_sl⟩
                · exact ⟨k, heq_sl⟩
                · exact ⟨k * ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat + j, heq_sl⟩
              obtain ⟨q, heq_sl⟩ := hq
              have hdiv : ((k * maxCp + cpIdx) * 1024 + t) / 1024 = ((q * maxCp + c) * 1024 + t) / 1024 :=
                congrArg (· / 1024) heq_sl
              have h1 : ((k * maxCp + cpIdx) * 1024 + t) / 1024 = k * maxCp + cpIdx := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
              have h2 : ((q * maxCp + c) * 1024 + t) / 1024 = q * maxCp + c := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
              have hmod : (k * maxCp + cpIdx) % maxCp = (q * maxCp + c) % maxCp := by
                rw [← h1, ← h2, hdiv]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcp_lt,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hclt] at hmod
              subst hmod
              exact hcnot (List.mem_cons_self ..)
            · intro sl0 hsl0
              simp only [issuedSlotsOfRaw, copyObjId_even_inv, List.mem_cons] at hsl0
              rcases hsl0 with rfl | hsl0
              · exact ⟨cpIdx, hcp_lt, hsub cpIdx (List.mem_cons_self ..), hcp_not, Or.inl ⟨rfl, hcp_not_inn⟩⟩
              · obtain ⟨c, hclt, hcsn, hcnot, hform⟩ := hsl sl0 hsl0
                exact ⟨c, hclt, hcsn, fun hm => hcnot (List.mem_cons_of_mem _ hm), hform⟩
            · intro j gr hj
              cases j with
              | zero => simp at hj
              | succ j' =>
                rcases hwt j' gr (by simpa using hj) with hm | ⟨i, hij, hi⟩
                · rw [← List.append_assoc] at hm
                  rcases List.mem_append.mp hm with hm' | hm'
                  · exact Or.inl hm'
                  · simp only [List.mem_singleton] at hm'
                    refine Or.inr ⟨0, by omega, ?_⟩
                    simp only [List.getElem?_cons_zero, Option.some.injEq]
                    exact hm'.symm
                · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g != some 1) = true := by simp [bne, hgd]
            have hpfx' : ∀ c g', (c, g') ∈ (cpIdx, g) :: pfxIss →
                evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g' = some 1 →
                (.contrib (copyObjId (2 * ((k * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw := by
              intro c g' hcg hg'
              rcases List.mem_cons.mp hcg with h0 | h0
              · injection h0 with _ hgEq; subst hgEq; exact absurd hg' hgd
              · exact hpfx c g' h0 hg'
            obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hrestCol hchk hpfx'
            simp only [DlfSummary.evalItems, hne, ↓reduceIte, List.nil_append]
            refine ⟨hsh, hcp, hnd, ?_, hwt⟩
            intro sl0 hsl0
            obtain ⟨c, hclt, hcsn, hcnot, hform⟩ := hsl sl0 hsl0
            exact ⟨c, hclt, hcsn, fun hm => hcnot (List.mem_cons_of_mem _ hm), hform⟩
      | cpWait gr =>
        simp only [collectLoopCpIssues] at hcol
        simp only [checkLoopBodyCpWaits, Bool.and_eq_true] at hchk
        obtain ⟨hwaitOk, hchkRest⟩ := hchk
        obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hcol hchkRest hpfx
        simp only [DlfSummary.evalItems]
        by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g = some 1
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g != some 1) = false := by simp [hgd]
          set grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ gr).getD (0 : ℤ)).toNat
          have hgr_info : grVal % 1024 = t ∧
              (.contrib (copyObjId (2 * grVal)) 1, (0 : ℤ), false) ∈ prevRaw ++ pfxRaw := by
            rcases Bool.or_eq_true_iff.mp hwaitOk with h123 | h4
            · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
              · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
                · cases hm : matchCpSlotConst maxCp gr with
                  | none => rw [hm] at h1; cases h1
                  | some c =>
                    rw [hm] at h1
                    obtain ⟨⟨c', gIss⟩, hmem_s, hcond⟩ := List.any_eq_true.mp h1
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    obtain ⟨⟨hcEq, hnoIt⟩, himp⟩ := hcond
                    have hv := (evalInt_matchCpSlotConst (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                      (t := t) (iters := [(0, k)]) hm).2
                    have hgd_iss := evalInt_guardImplies himp hgd
                    rw [evalInt_noIterVar M₀ [(0, k)] hnoIt] at hgd_iss
                    refine ⟨by rw [show grVal = c * 1024 + t from hv]; omega, ?_⟩
                    rw [show grVal = c * 1024 + t from hv, ← hcEq]
                    exact List.mem_append_left _ (hstraight c' gIss hmem_s hgd_iss)
                · cases hm : matchCpSlotIter0 maxCp gr with
                  | none => rw [hm] at h2; cases h2
                  | some c =>
                    rw [hm] at h2
                    obtain ⟨⟨c', gIss⟩, hmem_p, hcond⟩ := List.any_eq_true.mp h2
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    obtain ⟨hcEq, himp⟩ := hcond
                    have hv := (evalInt_matchCpSlotIter0 (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                      (t := t) (k := k) (iters := []) hm).2
                    have hgd_iss := evalInt_guardImplies himp hgd
                    refine ⟨by rw [show grVal = (k * maxCp + c) * 1024 + t from hv]; omega, ?_⟩
                    rw [show grVal = (k * maxCp + c) * 1024 + t from hv, ← hcEq]
                    exact List.mem_append_right _ (hpfx c' gIss hmem_p hgd_iss)
              · cases hm : matchCpSlotIter0Sub maxCp gr with
                | none => rw [hm] at h3; cases h3
                | some cd =>
                  rcases cd with ⟨c, delta⟩
                  rw [hm] at h3
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
                  obtain ⟨⟨hdpos, hle_g⟩, hany⟩ := h3
                  obtain ⟨⟨c', gIss⟩, hmem_l, hcond⟩ := List.any_eq_true.mp hany
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨⟨hcEq, hsafe⟩, himp⟩ := hcond
                  have hdk : delta ≤ k := evalInt_guardImpliesLe hle_g hgd
                  have hv := (evalInt_matchCpSlotIter0Sub (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                    (t := t) (k := k) (iters := []) hm hdk).2.2
                  have hgd_shift := evalInt_guardImplies himp hgd
                  rw [evalInt_shiftIter0Term _ _ [] hdk hsafe] at hgd_shift
                  refine ⟨by rw [show grVal = ((k - delta) * maxCp + c) * 1024 + t from hv]; omega, ?_⟩
                  rw [show grVal = ((k - delta) * maxCp + c) * 1024 + t from hv, ← hcEq]
                  exact List.mem_append_left _ (hprevIter delta hdpos hdk c' gIss hmem_l hgd_shift)
            · cases hm : matchCpSlotTerm maxCp gr with
              | none => rw [hm] at h4; cases h4
              | some cpK =>
                rcases cpK with ⟨c, kTerm⟩
                rw [hm] at h4
                obtain ⟨⟨lg₁, trips₁, loopIss₁⟩, hmem_pl, hpl⟩ := List.any_eq_true.mp h4
                simp only [Bool.and_eq_true] at hpl
                obtain ⟨⟨⟨⟨⟨hnoLg, hnoTr⟩, hkEq⟩, himpLg⟩, himpPos⟩, hany⟩ := hpl
                obtain ⟨⟨c', gIss⟩, hmem_li, hli⟩ := List.any_eq_true.mp hany
                simp only [Bool.and_eq_true, beq_iff_eq] at hli
                obtain ⟨⟨hcEq, hsafe⟩, himpIss⟩ := hli
                have hkTerm_eq : kTerm = .app2 (.zbin .sub .int) trips₁ (.const 1) := (symTermEq_iff _ _).mp hkEq
                have hlg₁_ev : evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 := by
                  have := evalInt_guardImplies himpLg hgd
                  rwa [evalInt_noIterVar M₀ [(0, k)] hnoLg] at this
                have hpos_ev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀
                    (.app2 (.zcmp .lt) (.const 0) trips₁) = some 1 :=
                  evalInt_guardImplies himpPos hgd
                have htr_pos : ∃ z : ℤ, evalInt (cutThreadEnv cuts L cid t) M₀ trips₁ = some z ∧ 0 < z := by
                  unfold evalInt at hpos_ev ⊢
                  cases htv : trips₁.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ with
                  | none => simp [SymTerm.evalVal, htv] at hpos_ev
                  | some v =>
                    cases v with
                    | int z =>
                      simp [SymTerm.evalVal, htv, Fn2.evalVal, Cmp.eval] at hpos_ev
                      have htv' : evalInt (cutThreadEnv cuts L cid t) M₀ trips₁ = some z := by
                        rw [← evalInt_noIterVar M₀ [(0, k)] hnoTr]
                        unfold evalInt; rw [htv]
                      exact ⟨z, htv', hpos_ev⟩
                    | num _ _ | pair _ _ => simp [SymTerm.evalVal, htv, Fn2.evalVal] at hpos_ev
                obtain ⟨zTr, htr_eq, hzPos⟩ := htr_pos
                let kLast : Nat := zTr.toNat - 1
                have hkLast_lt : kLast < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₁).getD (0 : ℤ)).toNat := by
                  rw [htr_eq]; dsimp [kLast]; omega
                have hkTerm_val : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ kTerm = some (kLast : ℤ) := by
                  rw [hkTerm_eq]
                  have htr_it : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ trips₁ = some zTr := by
                    rw [evalInt_noIterVar M₀ [(0, k)] hnoTr]; exact htr_eq
                  unfold evalInt at htr_it ⊢
                  cases htv : trips₁.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ with
                  | none => rw [htv] at htr_it; cases htr_it
                  | some v =>
                    rw [htv] at htr_it
                    cases v with
                    | int z =>
                      simp only [Option.some.injEq] at htr_it; subst htr_it
                      simp only [SymTerm.evalVal, htv, Option.bind_eq_bind, Option.bind_some,
                        Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq]
                      dsimp [kLast]; omega
                    | num _ _ | pair _ _ => cases htr_it
                have hv := (evalInt_matchCpSlotTerm (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                  (t := t) (iters := [(0, k)]) hm hkTerm_val).2
                have hgd_sub := evalInt_guardImplies himpIss hgd
                rw [evalInt_substIter0Term _ _ [(0, k)] hkTerm_val hsafe] at hgd_sub
                have hgd_kLast : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kLast)]) M₀ gIss = some 1 := by
                  have hsame : ∀ v, iterListEnv (cutThreadEnv cuts L cid t) [(0, kLast), (0, k)] v =
                      iterListEnv (cutThreadEnv cuts L cid t) [(0, kLast)] v := by
                    intro v; cases v with
                    | iter d => cases d <;> rfl
                    | _ => rfl
                  have : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kLast), (0, k)]) M₀ gIss =
                      evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kLast)]) M₀ gIss := by
                    congr 1; funext v; exact hsame v
                  rw [← this]; exact hgd_sub
                refine ⟨by rw [show grVal = (kLast * maxCp + c) * 1024 + t from hv]; omega, ?_⟩
                rw [show grVal = (kLast * maxCp + c) * 1024 + t from hv, ← hcEq]
                exact List.mem_append_left _ (hprevLoops lg₁ trips₁ loopIss₁ hmem_pl hlg₁_ev kLast hkLast_lt c' gIss hmem_li hgd_kLast)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr (Or.inr ⟨grVal, hgr_info.1, rfl⟩)
            · exact hsh x hx
          · simpa [expectedCopiesOfRaw] using hcp
          · simpa [issuedSlotsOfRaw] using hnd
          · simpa [issuedSlotsOfRaw] using hsl
          · intro j gr' hj
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
                SyncAct.waitParity.injEq] at hj
              have hgrEq : grVal = gr' := by
                have := hj.1.1; simp only [copyObjId] at this; omega
              subst hgrEq
              exact Or.inl hgr_info.2
            | succ j' =>
              rcases hwt j' gr' (by simpa using hj) with hm | ⟨i, hij, hi⟩
              · exact Or.inl hm
              · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g != some 1) = true := by simp [bne, hgd]
          simp only [hne, ↓reduceIte, List.nil_append]
          exact ⟨hsh, hcp, hnd, hsl, hwt⟩
      | _ => simp [collectLoopCpIssues] at hcol
    | loop d lsite1 lplace1 lg1 tr1 th1 inner =>
      simp only [collectLoopCpIssues] at hcol
      split_ifs at hcol with hnb hd1
      · simp only [checkLoopBodyCpWaits, hnb, ↓reduceIte] at hchk
        obtain ⟨hsh, hcp, hnd, hsl, hwt⟩ := ih hcol hchk hpfx
        have hfold : ∀ (ks : List Nat),
            ks.foldl (fun (aA, cA) k' =>
              let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ ((d, k') :: [(0, k)]) inner
              (aA ++ bA, cA ++ bC)) ([], []) = ([], []) := by
          intro ks
          induction ks with
          | nil => rfl
          | cons k' ks' ihk =>
            dsimp only [List.foldl_cons]
            rw [evalItems_of_noBarSync_pt _ _ (DlfSummary.syncItemsFuel inner) inner _ hnb]
            simpa using ihk
        simp only [DlfSummary.evalItems]
        split_ifs
        · simp only [List.nil_append]; exact ⟨hsh, hcp, hnd, hsl, hwt⟩
        · simp only [hfold, List.nil_append]; exact ⟨hsh, hcp, hnd, hsl, hwt⟩
      · have hnbf : DlfSummary.itemsNoBarSync inner = false := Bool.eq_false_iff.mpr hnb
        simp only [checkLoopBodyCpWaits, hnbf, Bool.false_eq_true, ↓reduceIte, hd1] at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hd1
        obtain ⟨hd1', hnoTr1⟩ := hd1
        subst hd1'
        cases hin : collectInnerLoopCpIssues maxCp tr1 seenCps inner with
        | none => rw [hin] at hcol; cases hcol
        | some p =>
          rcases p with ⟨innerIss, seen1⟩
          rw [hin] at hcol
          simp only [Option.map_eq_some_iff] at hcol
          obtain ⟨⟨iss', inn', sn'⟩, hrestCol, heq⟩ := hcol
          injection heq with _ hrest2; injection hrest2 with hinn hsn
          subst hinn; subst hsn
          obtain ⟨s0, hin0⟩ := collectInnerLoopCpIssues_mono_seen (seen1 := []) (seen2 := seenCps)
            (fun _ h => by cases h) hin
          rw [hin0] at hchk
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨hinnChk, hrestChk⟩ := hchk
          have hinSpec := collectInnerLoopCpIssues_spec hin
          have hsub1 := hinSpec.1
          have hsub2 := (collectLoopCpIssues_spec hrestCol).1
          by_cases hlg1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ lg1 = some 1
          · have hne1 : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ lg1 != some 1) = false := by simp [hlg1]
            set nTr1 := ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat
            have htr1_eq_env : ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ tr1).getD (0 : ℤ)).toNat = nTr1 := by
              rw [evalInt_noIterVar M₀ [(0, k)] hnoTr1]
            have htr1_pos_val : 0 < nTr1 → evalInt (cutThreadEnv cuts L cid t) M₀ tr1 = some (nTr1 : ℤ) := by
              intro hpos
              cases htv : evalInt (cutThreadEnv cuts L cid t) M₀ tr1 with
              | none => simp [nTr1, htv] at hpos
              | some z =>
                have hzn : z.toNat = nTr1 := by simp [nTr1, htv]
                have hz0 : 0 ≤ z := by omega
                rw [show (nTr1 : ℤ) = z by omega]
            -- Prove inner loop fold over `0 .. m-1` (`m ≤ nTr1`)
            have hinner_inv : ∀ m : Nat, m ≤ nTr1 →
                let inn := (List.range m).foldl (init := ([], [])) fun (aA, cA) k₁ =>
                  let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(1, k₁), (0, k)] inner
                  (aA ++ bA, cA ++ bC)
                (∀ x ∈ inn.1,
                  x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
                  (∃ sl, sl % 1024 = t ∧ x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
                  (∃ gr, gr % 1024 = t ∧ x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false))) ∧
                inn.2 = expectedCopiesOfRaw inn.1 ∧
                (issuedSlotsOfRaw inn.1).Nodup ∧
                (∀ sl ∈ issuedSlotsOfRaw inn.1,
                  ∃ j < m, ∃ c < maxCp, c ∈ seen1 ∧ c ∉ seenCps ∧
                    sl = ((k * nTr1 + j) * maxCp + c) * 1024 + t) ∧
                (∀ j < m, ∀ c g, (c, g) ∈ innerIss →
                  evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, j), (0, k)]) M₀ g = some 1 →
                  (.contrib (copyObjId (2 * (((k * nTr1 + j) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ inn.1) ∧
                (∀ (j gr : Nat),
                  inn.1[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
                  (.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false) ∈ prevRaw ++ pfxRaw ∨
                  ∃ i < j, inn.1[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false)) := by
              intro m
              induction m with
              | zero =>
                intro _
                simp only [List.range_zero, List.foldl_nil]
                exact ⟨(fun _ h => by cases h), rfl, List.nodup_nil, (fun _ h => by cases h),
                  (fun _ hk => by omega), (fun _ _ h => by cases h)⟩
              | succ m ihm =>
                intro hm_le
                have hpos : 0 < nTr1 := by omega
                have htr_val : evalInt (cutThreadEnv cuts L cid t) M₀ tr1 = some (nTr1 : ℤ) := htr1_pos_val hpos
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                obtain ⟨ish, icp, ind, isl, imem, iwt⟩ := ihm (by omega)
                set innM := (List.range m).foldl (init := ([], [])) fun (aA, cA) k₁ =>
                  let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(1, k₁), (0, k)] inner
                  (aA ++ bA, cA ++ bC)
                have hst_m : ∀ c g, (c, g) ∈ straightIss →
                    evalInt (cutThreadEnv cuts L cid t) M₀ g = some 1 →
                    (.contrib (copyObjId (2 * (c * 1024 + t))) 1, (0 : ℤ), false) ∈ (prevRaw ++ pfxRaw) ++ innM.1 :=
                  fun c g h1 h2 => List.mem_append_left _ (List.mem_append_left _ (hstraight c g h1 h2))
                have houter_m : ∀ c g, (c, g) ∈ pfxIss →
                    evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g = some 1 →
                    (.contrib (copyObjId (2 * ((k * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ (prevRaw ++ pfxRaw) ++ innM.1 :=
                  fun c g h1 h2 => List.mem_append_left _ (List.mem_append_right _ (hpfx c g h1 h2))
                have hprev_m : ∀ d, 0 < d → d ≤ m → ∀ c g, (c, g) ∈ innerIss →
                    evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, m - d), (0, k)]) M₀ g = some 1 →
                    (.contrib (copyObjId (2 * (((k * nTr1 + (m - d)) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈
                      (prevRaw ++ pfxRaw) ++ innM.1 :=
                  fun d hdpos hdm c g h1 h2 => List.mem_append_right _ (imem (m - d) (by omega) c g h1 h2)
                obtain ⟨bsh, bcp, bnd, bsl, bwt⟩ :=
                  evalInnerLoopBody_inv cuts L cid M₀ ht hnoTr1 htr_val hst_m houter_m hprev_m
                    hin hinnChk (fun _ _ h => by cases h)
                dsimp only
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro x hx
                  rcases List.mem_append.mp hx with h1 | h2
                  · exact ish x h1
                  · rcases bsh x h2 with ha | ⟨c, _, _, _, rfl⟩ | hc
                    · exact Or.inl ha
                    · exact Or.inr (Or.inl ⟨((k * nTr1 + m) * maxCp + c) * 1024 + t, by omega, rfl⟩)
                    · exact Or.inr (Or.inr hc)
                · rw [expectedCopiesOfRaw_append, icp, bcp]
                · rw [issuedSlotsOfRaw_append, List.nodup_append]
                  refine ⟨ind, bnd, ?_⟩
                  intro sl1 hsl1 sl2 hsl2 heq
                  subst heq
                  obtain ⟨j1, hj1, c1, hc1, _, _, heq1⟩ := isl sl1 hsl1
                  obtain ⟨c2, hc2, _, _, heq2⟩ := bsl sl1 hsl2
                  have hdiv : (((k * nTr1 + j1) * maxCp + c1) * 1024 + t) / 1024 =
                      (((k * nTr1 + m) * maxCp + c2) * 1024 + t) / 1024 := congrArg (· / 1024) (heq1.symm.trans heq2)
                  have h1 : (((k * nTr1 + j1) * maxCp + c1) * 1024 + t) / 1024 = (k * nTr1 + j1) * maxCp + c1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                  have h2 : (((k * nTr1 + m) * maxCp + c2) * 1024 + t) / 1024 = (k * nTr1 + m) * maxCp + c2 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                  have hqm : ((k * nTr1 + j1) * maxCp + c1) / maxCp = ((k * nTr1 + m) * maxCp + c2) / maxCp := by
                    rw [← h1, ← h2, hdiv]
                  have hd1 : ((k * nTr1 + j1) * maxCp + c1) / maxCp = k * nTr1 + j1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc1, Nat.zero_add]
                  have hd2 : ((k * nTr1 + m) * maxCp + c2) / maxCp = k * nTr1 + m := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc2, Nat.zero_add]
                  omega
                · intro sl0 hsl0
                  rw [issuedSlotsOfRaw_append] at hsl0
                  rcases List.mem_append.mp hsl0 with h1 | h2
                  · obtain ⟨j1, hj1, c1, hc1, hcs1, hcn1, rfl⟩ := isl sl0 h1
                    exact ⟨j1, by omega, c1, hc1, hcs1, hcn1, rfl⟩
                  · obtain ⟨c2, hc2, hcs2, hcn2, rfl⟩ := bsl sl0 h2
                    exact ⟨m, by omega, c2, hc2, hcs2, hcn2, rfl⟩
                · intro j hj c g hcg hgk
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · exact List.mem_append_left _ (imem j hlt c g hcg hgk)
                  · exact List.mem_append_right _ (collectInnerLoopCpIssues_eval_mem cuts L cid M₀ hnoTr1 htr_val hin c g hcg hgk)
                · intro j gr hj
                  by_cases hjm : j < innM.1.length
                  · rw [List.getElem?_append_left hjm] at hj
                    rcases iwt j gr hj with hm | ⟨i, hij, hi⟩
                    · exact Or.inl hm
                    · exact Or.inr ⟨i, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
                  · have hge : innM.1.length ≤ j := Nat.le_of_not_lt hjm
                    rw [List.getElem?_append_right hge] at hj
                    rcases bwt (j - innM.1.length) gr hj with hm | ⟨i, hij, hi⟩
                    · rw [List.append_nil] at hm
                      rcases List.mem_append.mp hm with hp | hinn
                      · exact Or.inl hp
                      · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hinn
                        exact Or.inr ⟨i, by omega, by rw [List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt, hi_eq]⟩
                    · refine Or.inr ⟨innM.1.length + i, by omega, ?_⟩
                      rw [List.getElem?_append_right (by omega)]
                      simpa [Nat.add_sub_cancel_left] using hi
            obtain ⟨ish, icp, ind, isl, _, iwt⟩ := hinner_inv nTr1 (Nat.le_refl _)
            set innN := (List.range nTr1).foldl (init := ([], [])) fun (aA, cA) k₁ =>
              let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(1, k₁), (0, k)] inner
              (aA ++ bA, cA ++ bC)
            have hpfx' : ∀ c g', (c, g') ∈ pfxIss →
                evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g' = some 1 →
                (.contrib (copyObjId (2 * ((k * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ innN.1 :=
              fun c g' h1 h2 => List.mem_append_left _ (hpfx c g' h1 h2)
            obtain ⟨rsh, rcp, rnd, rsl, rwt⟩ := ih hrestCol hrestChk hpfx'
            have heval_eq : DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, k)] (.loop 1 lsite1 lplace1 lg1 tr1 th1 inner :: rest) =
                (innN.1 ++ (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, k)] rest).1,
                 innN.2 ++ (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, k)] rest).2) := by
              simp only [DlfSummary.evalItems, hne1, Bool.false_eq_true, ↓reduceIte, htr1_eq_env]; rfl
            rw [heval_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact ish x h1
              · exact rsh x h2
            · rw [expectedCopiesOfRaw_append, icp, rcp]
            · rw [issuedSlotsOfRaw_append, List.nodup_append]
              refine ⟨ind, rnd, ?_⟩
              intro sl1 hsl1 sl2 hsl2 heq
              subst heq
              obtain ⟨j1, _, c1, hc1, hcs1, _, heq1⟩ := isl sl1 hsl1
              obtain ⟨c2, hc2, _, hcn2, hform2⟩ := rsl sl1 hsl2
              have hq2 : ∃ q2, sl1 = (q2 * maxCp + c2) * 1024 + t := by
                rcases hform2 with ⟨h, _⟩ | ⟨tr, _, j, _, h⟩
                · exact ⟨k, h⟩
                · exact ⟨k * ((evalInt (cutThreadEnv cuts L cid t) M₀ tr).getD (0 : ℤ)).toNat + j, h⟩
              obtain ⟨q2, heq2⟩ := hq2
              have hdiv : (((k * nTr1 + j1) * maxCp + c1) * 1024 + t) / 1024 = ((q2 * maxCp + c2) * 1024 + t) / 1024 :=
                congrArg (· / 1024) (heq1.symm.trans heq2)
              have h1 : (((k * nTr1 + j1) * maxCp + c1) * 1024 + t) / 1024 = (k * nTr1 + j1) * maxCp + c1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
              have h2 : ((q2 * maxCp + c2) * 1024 + t) / 1024 = q2 * maxCp + c2 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
              have hmod : ((k * nTr1 + j1) * maxCp + c1) % maxCp = (q2 * maxCp + c2) % maxCp := by
                rw [← h1, ← h2, hdiv]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc1,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc2] at hmod
              subst hmod; exact hcn2 hcs1
            · intro sl0 hsl0
              rw [issuedSlotsOfRaw_append] at hsl0
              rcases List.mem_append.mp hsl0 with h1 | h2
              · obtain ⟨j1, hj1, c1, hc1, hcs1, hcn1, heq1⟩ := isl sl0 h1
                have hmem_iss : ∃ g1, (c1, g1) ∈ innerIss :=
                  (hinSpec.2.2.2 c1 hcs1).resolve_left hcn1
                obtain ⟨g1, hg1⟩ := hmem_iss
                have hmem_tail : (c1, tr1) ∈ innerIss.map (fun (c, _) => (c, tr1)) ++ inn' :=
                  List.mem_append_left _ (List.mem_map.mpr ⟨(c1, g1), hg1, rfl⟩)
                exact ⟨c1, hc1, hsub2 c1 hcs1, hcn1, Or.inr ⟨tr1, hmem_tail, j1, hj1, heq1⟩⟩
              · obtain ⟨c2, hc2, hcs2, hcn2, hform2⟩ := rsl sl0 h2
                refine ⟨c2, hc2, hcs2, fun hm => hcn2 (hsub1 c2 hm), ?_⟩
                rcases hform2 with ⟨heq2, hnot2⟩ | ⟨tr, htrm, j, hj, heq2⟩
                · refine Or.inl ⟨heq2, fun tr hmem => ?_⟩
                  rcases List.mem_append.mp hmem with ha | hb
                  · obtain ⟨⟨c', g'⟩, hmi, he⟩ := List.mem_map.mp ha
                    injection he with hcEq _; subst hcEq
                    exact hcn2 (hinSpec.2.1 c' g' hmi).2.1
                  · exact hnot2 tr hb
                · exact Or.inr ⟨tr, List.mem_append_right _ htrm, j, hj, heq2⟩
            · intro j gr hj
              by_cases hjl : j < innN.1.length
              · rw [List.getElem?_append_left hjl] at hj
                rcases iwt j gr hj with hm | ⟨i, hij, hi⟩
                · exact Or.inl hm
                · exact Or.inr ⟨i, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
              · have hge : innN.1.length ≤ j := Nat.le_of_not_lt hjl
                rw [List.getElem?_append_right hge] at hj
                rcases rwt (j - innN.1.length) gr hj with hm | ⟨i, hij, hi⟩
                · rw [← List.append_assoc] at hm
                  rcases List.mem_append.mp hm with hp | hinn
                  · exact Or.inl hp
                  · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hinn
                    exact Or.inr ⟨i, by omega, by rw [List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt, hi_eq]⟩
                · refine Or.inr ⟨innN.1.length + i, by omega, ?_⟩
                  rw [List.getElem?_append_right (by omega)]
                  simpa [Nat.add_sub_cancel_left] using hi
          · have hne1 : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ lg1 != some 1) = true := by simp [bne, hlg1]
            obtain ⟨rsh, rcp, rnd, rsl, rwt⟩ := ih hrestCol hrestChk hpfx
            simp only [DlfSummary.evalItems, hne1, ↓reduceIte, List.nil_append]
            refine ⟨rsh, rcp, rnd, ?_, rwt⟩
            intro sl0 hsl0
            obtain ⟨c2, hc2, hcs2, hcn2, hform2⟩ := rsl sl0 hsl0
            refine ⟨c2, hc2, hcs2, fun hm => hcn2 (hsub1 c2 hm), ?_⟩
            rcases hform2 with ⟨heq2, hnot2⟩ | ⟨tr, htrm, j, hj, heq2⟩
            · refine Or.inl ⟨heq2, fun tr hmem => ?_⟩
              rcases List.mem_append.mp hmem with ha | hb
              · obtain ⟨⟨c', g'⟩, hmi, he⟩ := List.mem_map.mp ha
                injection he with hcEq _; subst hcEq
                exact hcn2 (hinSpec.2.1 c' g' hmi).2.1
              · exact hnot2 tr hb
            · exact Or.inr ⟨tr, List.mem_append_right _ htrm, j, hj, heq2⟩

/-- Top-level `evalItems` invariant under `checkGroupCpAsyncGo`. -/
private theorem checkGroupCpAsyncGo_raw_inv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    {t maxCp ntid : Nat} (ht : t < 1024) :
    ∀ {seenCps : List Nat} {straightIss : List (Nat × SymTerm)}
      {prevLoops : List (SymTerm × SymTerm × List (Nat × SymTerm))}
      {pfxRaw : List (SyncAct × ℤ × Bool)} {items : List SyncItemSummary},
      checkGroupCpAsyncGo maxCp ntid seenCps straightIss prevLoops items = true →
      (∀ sl ∈ issuedSlotsOfRaw pfxRaw, ∃ k c, c < maxCp ∧ c ∈ seenCps ∧ sl = (k * maxCp + c) * 1024 + t) →
      (∀ c g, (c, g) ∈ straightIss →
        evalInt (cutThreadEnv cuts L cid t) M₀ g = some 1 →
        (.contrib (copyObjId (2 * (c * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw) →
      (∀ lg₁ trips₁ loopIss₁, (lg₁, trips₁, loopIss₁) ∈ prevLoops →
        evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 →
        ∀ k₁ < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₁).getD (0 : ℤ)).toNat,
        ∀ c g, (c, g) ∈ loopIss₁ →
        evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ g = some 1 →
        (.contrib (copyObjId (2 * ((k₁ * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw) →
      let (raw, cps) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] items
      (∀ x ∈ raw,
        x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
        (∃ sl, sl % 1024 = t ∧ x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
        (∃ gr, gr % 1024 = t ∧ x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false))) ∧
      cps = expectedCopiesOfRaw raw ∧
      (issuedSlotsOfRaw raw).Nodup ∧
      (∀ sl ∈ issuedSlotsOfRaw raw, sl ∉ issuedSlotsOfRaw pfxRaw) ∧
      (∀ (j gr : Nat),
        raw[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
        (.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false) ∈ pfxRaw ∨
        ∃ i < j, raw[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false)) := by
  intro seenCps straightIss prevLoops pfxRaw items
  induction items generalizing seenCps straightIss prevLoops pfxRaw with
  | nil =>
    intro _ _ _ _
    simp only [DlfSummary.evalItems]
    exact ⟨(fun _ h => by cases h), rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons item rest ih =>
    intro hchk hpfxSlots hstraight hprevLoops
    cases item with
    | op site place g op num =>
      cases op with
      | barSync id cnt? =>
        cases id with
        | zero =>
          simp only [checkGroupCpAsyncGo, Bool.and_eq_true] at hchk
          obtain ⟨hsh, hcp, hnd, hdisj, hwt⟩ := ih hchk.2 hpfxSlots hstraight hprevLoops
          simp only [DlfSummary.evalItems]
          by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false := by simp [hgd]
            simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact Or.inl rfl; exact hsh x hx
            · simpa [expectedCopiesOfRaw] using hcp
            · simpa [issuedSlotsOfRaw] using hnd
            · simpa [issuedSlotsOfRaw] using hdisj
            · intro j gr hj
              cases j with
              | zero => simp at hj
              | succ j' =>
                rcases hwt j' gr (by simpa using hj) with hm | ⟨i, hij, hi⟩
                · exact Or.inl hm
                · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true := by simp [bne, hgd]
            simp only [hne, ↓reduceIte, List.nil_append]
            exact ⟨hsh, hcp, hnd, hdisj, hwt⟩
        | succ _ => simp [checkGroupCpAsyncGo] at hchk
      | warpCollective _ _ =>
        simp only [checkGroupCpAsyncGo] at hchk
        obtain ⟨hsh, hcp, hnd, hdisj, hwt⟩ := ih hchk hpfxSlots hstraight hprevLoops
        simp only [DlfSummary.evalItems]
        split_ifs <;> exact ⟨hsh, hcp, hnd, hdisj, hwt⟩
      | cpIssue sl gr =>
        simp only [checkGroupCpAsyncGo] at hchk
        split_ifs at hchk with hseq
        have hslEq : sl = gr := (symTermEq_iff _ _).mp hseq
        subst hslEq
        cases hm : matchCpSlotConst maxCp sl with
        | none => rw [hm] at hchk; cases hchk
        | some cpIdx =>
          rw [hm] at hchk
          dsimp only at hchk
          split_ifs at hchk with hnot
          have hcp_not : cpIdx ∉ seenCps := by
            intro hmem
            have h1 : seenCps.contains cpIdx = true := List.contains_iff_mem.mpr hmem
            rw [h1] at hnot; cases hnot
          obtain ⟨hcp_lt, hval⟩ := evalInt_matchCpSlotConst (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
            (t := t) (iters := []) hm
          have hcur_not_pfx : cpIdx * 1024 + t ∉ issuedSlotsOfRaw pfxRaw := by
            intro hmem
            obtain ⟨k, c, hclt, hcs, heq⟩ := hpfxSlots _ hmem
            have hdiv : (cpIdx * 1024 + t) / 1024 = ((k * maxCp + c) * 1024 + t) / 1024 :=
              congrArg (· / 1024) heq
            have h1 : (cpIdx * 1024 + t) / 1024 = cpIdx := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
            have h2 : ((k * maxCp + c) * 1024 + t) / 1024 = k * maxCp + c := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
            have hc_eq : cpIdx = c := by
              have hmod : cpIdx % maxCp = (k * maxCp + c) % maxCp := by
                rw [← h1, ← h2, hdiv]
              rw [Nat.mod_eq_of_lt hcp_lt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hclt] at hmod
              exact hmod
            subst hc_eq; exact hcp_not hcs
          by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false := by simp [hgd]
            let curAct : SyncAct × ℤ × Bool := (.contrib (copyObjId (2 * (cpIdx * 1024 + t))) 1, (0 : ℤ), false)
            have hpfxSlots' : ∀ sl0 ∈ issuedSlotsOfRaw (pfxRaw ++ [curAct]),
                ∃ k c, c < maxCp ∧ c ∈ cpIdx :: seenCps ∧ sl0 = (k * maxCp + c) * 1024 + t := by
              intro sl0 hsl0
              rw [issuedSlotsOfRaw_append] at hsl0
              rcases List.mem_append.mp hsl0 with h1 | h2
              · obtain ⟨k, c, h1, h2, h3⟩ := hpfxSlots sl0 h1
                exact ⟨k, c, h1, List.mem_cons_of_mem _ h2, h3⟩
              · simp only [curAct, issuedSlotsOfRaw, copyObjId_even_inv, List.mem_singleton] at h2
                exact ⟨0, cpIdx, hcp_lt, List.mem_cons_self .., by simpa using h2⟩
            have hstraight' : ∀ c g', (c, g') ∈ (cpIdx, g) :: straightIss →
                evalInt (cutThreadEnv cuts L cid t) M₀ g' = some 1 →
                (.contrib (copyObjId (2 * (c * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ [curAct] := by
              intro c g' hcg hg'
              rcases List.mem_cons.mp hcg with h0 | h0
              · injection h0 with h1 _; subst h1
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              · exact List.mem_append_left _ (hstraight c g' h0 hg')
            have hprevLoops' : ∀ lg₁ trips₁ loopIss₁, (lg₁, trips₁, loopIss₁) ∈ prevLoops →
                evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 →
                ∀ k₁ < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₁).getD (0 : ℤ)).toNat,
                ∀ c g, (c, g) ∈ loopIss₁ →
                evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ g = some 1 →
                (.contrib (copyObjId (2 * ((k₁ * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ [curAct] :=
              fun lg₁ trips₁ loopIss₁ hm hlg₁ k₁ hk₁ c g hcg hgk =>
                List.mem_append_left _ (hprevLoops lg₁ trips₁ loopIss₁ hm hlg₁ k₁ hk₁ c g hcg hgk)
            obtain ⟨hsh, hcp, hnd, hdisj, hwt⟩ := ih hchk hpfxSlots' hstraight' hprevLoops'
            simp only [DlfSummary.evalItems, hne, Bool.false_eq_true, ↓reduceIte, hval,
              List.cons_append, List.nil_append]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr (Or.inl ⟨cpIdx * 1024 + t, by omega, rfl⟩)
              · exact hsh x hx
            · simp only [expectedCopiesOfRaw, copyObjId_even_add_five, hcp]
            · simp only [issuedSlotsOfRaw, copyObjId_even_inv, List.nodup_cons]
              refine ⟨?_, hnd⟩
              intro hmem
              have hnot' := hdisj _ hmem
              rw [issuedSlotsOfRaw_append] at hnot'
              exact hnot' (List.mem_append_right _ (by simp [curAct, issuedSlotsOfRaw, copyObjId_even_inv]))
            · intro sl0 hsl0
              simp only [issuedSlotsOfRaw, copyObjId_even_inv, List.mem_cons] at hsl0
              rcases hsl0 with rfl | hsl0
              · exact hcur_not_pfx
              · intro hp
                exact hdisj sl0 hsl0 (by rw [issuedSlotsOfRaw_append]; exact List.mem_append_left _ hp)
            · intro j gr' hj
              cases j with
              | zero => simp at hj
              | succ j' =>
                rcases hwt j' gr' (by simpa using hj) with hm | ⟨i, hij, hi⟩
                · rcases List.mem_append.mp hm with hm1 | hm2
                  · exact Or.inl hm1
                  · simp only [List.mem_singleton] at hm2
                    refine Or.inr ⟨0, by omega, ?_⟩
                    simp only [List.getElem?_cons_zero, Option.some.injEq]
                    exact hm2.symm
                · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true := by simp [bne, hgd]
            have hpfxSlots' : ∀ sl0 ∈ issuedSlotsOfRaw pfxRaw,
                ∃ k c, c < maxCp ∧ c ∈ cpIdx :: seenCps ∧ sl0 = (k * maxCp + c) * 1024 + t := by
              intro sl0 hsl0
              obtain ⟨k, c, h1, h2, h3⟩ := hpfxSlots sl0 hsl0
              exact ⟨k, c, h1, List.mem_cons_of_mem _ h2, h3⟩
            have hstraight' : ∀ c g', (c, g') ∈ (cpIdx, g) :: straightIss →
                evalInt (cutThreadEnv cuts L cid t) M₀ g' = some 1 →
                (.contrib (copyObjId (2 * (c * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw := by
              intro c g' hcg hg'
              rcases List.mem_cons.mp hcg with h0 | h0
              · injection h0 with _ hgEq
                have hiter : iterListEnv (cutThreadEnv cuts L cid t) [] = cutThreadEnv cuts L cid t := by
                  funext v; cases v <;> rfl
                rw [hiter] at hgd
                rw [hgEq] at hg'
                exact absurd hg' hgd
              · exact hstraight c g' h0 hg'
            obtain ⟨hsh, hcp, hnd, hdisj, hwt⟩ := ih hchk hpfxSlots' hstraight' hprevLoops
            simp only [DlfSummary.evalItems, hne, ↓reduceIte, List.nil_append]
            exact ⟨hsh, hcp, hnd, hdisj, hwt⟩
      | cpWait gr =>
        simp only [checkGroupCpAsyncGo, Bool.and_eq_true] at hchk
        obtain ⟨hwaitOk, hchkRest⟩ := hchk
        obtain ⟨hsh, hcp, hnd, hdisj, hwt⟩ := ih hchkRest hpfxSlots hstraight hprevLoops
        simp only [DlfSummary.evalItems]
        by_cases hgd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g = some 1
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false := by simp [hgd]
          cases hm : matchCpSlotConst maxCp gr with
          | none => rw [hm] at hwaitOk; cases hwaitOk
          | some c =>
            rw [hm] at hwaitOk
            obtain ⟨⟨c', gIss⟩, hmem_s, hcond⟩ := List.any_eq_true.mp hwaitOk
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨hcEq, himp⟩ := hcond
            subst hcEq
            have hv := (evalInt_matchCpSlotConst (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
              (t := t) (iters := []) hm).2
            have hgd_iss := evalInt_guardImplies himp hgd
            have hiter : iterListEnv (cutThreadEnv cuts L cid t) [] = cutThreadEnv cuts L cid t := by
              funext v; cases v <;> rfl
            rw [hiter] at hgd_iss
            have hmem_p := hstraight c' gIss hmem_s hgd_iss
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hv, List.cons_append, List.nil_append]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr (Or.inr ⟨c' * 1024 + t, by omega, rfl⟩)
              · exact hsh x hx
            · simpa [expectedCopiesOfRaw] using hcp
            · simpa [issuedSlotsOfRaw] using hnd
            · simpa [issuedSlotsOfRaw] using hdisj
            · intro j gr' hj
              cases j with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
                  SyncAct.waitParity.injEq] at hj
                have hgrEq : c' * 1024 + t = gr' := by
                  have := hj.1.1; simp only [copyObjId] at this; omega
                subst hgrEq; exact Or.inl hmem_p
              | succ j' =>
                rcases hwt j' gr' (by simpa using hj) with hm' | ⟨i, hij, hi⟩
                · exact Or.inl hm'
                · exact Or.inr ⟨i + 1, by omega, by simpa using hi⟩
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true := by simp [bne, hgd]
          simp only [hne, ↓reduceIte, List.nil_append]
          exact ⟨hsh, hcp, hnd, hdisj, hwt⟩
      | _ => simp [checkGroupCpAsyncGo] at hchk
    | loop d site place lg trips th body =>
      simp only [checkGroupCpAsyncGo] at hchk
      split_ifs at hchk with hnb hd0
      · obtain ⟨hsh, hcp, hnd, hdisj, hwt⟩ := ih hchk hpfxSlots hstraight hprevLoops
        have hfold : ∀ (ks : List Nat),
            ks.foldl (fun (aA, cA) k =>
              let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(d, k)] body
              (aA ++ bA, cA ++ bC)) ([], []) = ([], []) := by
          intro ks
          induction ks with
          | nil => rfl
          | cons k ks' ihk =>
            dsimp only [List.foldl_cons]
            rw [evalItems_of_noBarSync_pt _ _ (DlfSummary.syncItemsFuel body) body _ hnb]
            simpa using ihk
        simp only [DlfSummary.evalItems]
        split_ifs
        · simp only [List.nil_append]; exact ⟨hsh, hcp, hnd, hdisj, hwt⟩
        · simp only [hfold, List.nil_append]; exact ⟨hsh, hcp, hnd, hdisj, hwt⟩
      · have hd0' : d = 0 := by simpa using hd0
        subst hd0'
        cases hcol : collectLoopCpIssues maxCp seenCps body with
        | none => rw [hcol] at hchk; cases hchk
        | some triple =>
          rcases triple with ⟨loopIss, innerCpTrips, seen'⟩
          rw [hcol] at hchk
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨hbodyChk, hrestChk⟩ := hchk
          have hcolSpec := collectLoopCpIssues_spec hcol
          have hsub_seen := hcolSpec.1
          have hunq_inn := hcolSpec.2.2.2.1
          by_cases hlg : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg = some 1
          · have hne_lg : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg != some 1) = false := by simp [hlg]
            set nTrips := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ trips).getD (0 : ℤ)).toNat
            -- Prove fold over `0 .. m-1` maintains the exact loop invariant by induction on `m`
            have hloop_inv : ∀ m : Nat,
                let lp := (List.range m).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                  let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, k)] body
                  (aAcc ++ bA, cAcc ++ bC)
                (∀ x ∈ lp.1,
                  x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
                  (∃ sl, sl % 1024 = t ∧ x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
                  (∃ gr, gr % 1024 = t ∧ x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false))) ∧
                lp.2 = expectedCopiesOfRaw lp.1 ∧
                (issuedSlotsOfRaw lp.1).Nodup ∧
                (∀ sl ∈ issuedSlotsOfRaw lp.1,
                  ∃ k < m, ∃ c < maxCp, c ∈ seen' ∧ c ∉ seenCps ∧
                    ((sl = (k * maxCp + c) * 1024 + t ∧ ∀ tr1, (c, tr1) ∉ innerCpTrips) ∨
                     (∃ tr1, (c, tr1) ∈ innerCpTrips ∧
                       ∃ j < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat,
                         sl = ((k * ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat + j) * maxCp + c) * 1024 + t))) ∧
                (∀ k < m, ∀ c g, (c, g) ∈ loopIss →
                  evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ g = some 1 →
                  (.contrib (copyObjId (2 * ((k * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ lp.1) ∧
                (∀ (j gr : Nat),
                  lp.1[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
                  (.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false) ∈ pfxRaw ∨
                  ∃ i < j, lp.1[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false)) := by
              intro m
              induction m with
              | zero =>
                simp only [List.range_zero, List.foldl_nil]
                exact ⟨(fun _ h => by cases h), rfl, List.nodup_nil, (fun _ h => by cases h),
                  (fun _ hk => by omega), (fun _ _ h => by cases h)⟩
              | succ m ihm =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                obtain ⟨ish, icp, ind, isl, imem, iwt⟩ := ihm
                set lpM := (List.range m).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                  let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, k)] body
                  (aAcc ++ bA, cAcc ++ bC)
                have hst_m : ∀ c g, (c, g) ∈ straightIss →
                    evalInt (cutThreadEnv cuts L cid t) M₀ g = some 1 →
                    (.contrib (copyObjId (2 * (c * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ lpM.1 :=
                  fun c g h1 h2 => List.mem_append_left _ (hstraight c g h1 h2)
                have hprev_m : ∀ d, 0 < d → d ≤ m → ∀ c g, (c, g) ∈ loopIss →
                    evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, m - d)]) M₀ g = some 1 →
                    (.contrib (copyObjId (2 * (((m - d) * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ lpM.1 :=
                  fun d hdpos hdm c g h1 h2 => List.mem_append_right _ (imem (m - d) (by omega) c g h1 h2)
                have hprevLoops_m : ∀ lg₁ trips₁ loopIss₁, (lg₁, trips₁, loopIss₁) ∈ prevLoops →
                    evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 →
                    ∀ k₁ < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₁).getD (0 : ℤ)).toNat,
                    ∀ c g, (c, g) ∈ loopIss₁ →
                    evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ g = some 1 →
                    (.contrib (copyObjId (2 * ((k₁ * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ lpM.1 :=
                  fun lg₁ trips₁ loopIss₁ hm hlg₁ k₁ hk₁ c g hcg hgk =>
                    List.mem_append_left _ (hprevLoops lg₁ trips₁ loopIss₁ hm hlg₁ k₁ hk₁ c g hcg hgk)
                obtain ⟨bsh, bcp, bnd, bsl, bwt⟩ :=
                  evalLoopBody_inv cuts L cid M₀ ht hst_m hprevLoops_m hprev_m hcol hbodyChk (fun _ _ h => by cases h)
                set bPair := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, m)] body
                dsimp only
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro x hx
                  rcases List.mem_append.mp hx with h1 | h2
                  · exact ish x h1
                  · exact bsh x h2
                · rw [expectedCopiesOfRaw_append, icp, bcp]
                · rw [issuedSlotsOfRaw_append, List.nodup_append]
                  refine ⟨ind, bnd, ?_⟩
                  intro sl1 hsl1 sl2 hsl2 heq
                  subst heq
                  obtain ⟨k1, hk1, c1, hc1, _, _, hform1⟩ := isl sl1 hsl1
                  obtain ⟨c2, hc2, _, _, hform2⟩ := bsl sl1 hsl2
                  have hq1 : ∃ q1, sl1 = (q1 * maxCp + c1) * 1024 + t := by
                    rcases hform1 with ⟨h, _⟩ | ⟨tr, _, j, _, h⟩
                    · exact ⟨k1, h⟩
                    · exact ⟨k1 * ((evalInt (cutThreadEnv cuts L cid t) M₀ tr).getD (0 : ℤ)).toNat + j, h⟩
                  have hq2 : ∃ q2, sl1 = (q2 * maxCp + c2) * 1024 + t := by
                    rcases hform2 with ⟨h, _⟩ | ⟨tr, _, j, _, h⟩
                    · exact ⟨m, h⟩
                    · exact ⟨m * ((evalInt (cutThreadEnv cuts L cid t) M₀ tr).getD (0 : ℤ)).toNat + j, h⟩
                  obtain ⟨q1, heq1⟩ := hq1
                  obtain ⟨q2, heq2⟩ := hq2
                  have hdiv : ((q1 * maxCp + c1) * 1024 + t) / 1024 = ((q2 * maxCp + c2) * 1024 + t) / 1024 :=
                    congrArg (· / 1024) (heq1.symm.trans heq2)
                  have h1 : ((q1 * maxCp + c1) * 1024 + t) / 1024 = q1 * maxCp + c1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                  have h2 : ((q2 * maxCp + c2) * 1024 + t) / 1024 = q2 * maxCp + c2 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                  have hmod : (q1 * maxCp + c1) % maxCp = (q2 * maxCp + c2) % maxCp := by
                    rw [← h1, ← h2, hdiv]
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc1,
                      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc2] at hmod
                  subst hmod
                  rcases hform1 with ⟨ha1, hnot1⟩ | ⟨tr1, htr1, j1, hj1, ha1⟩ <;>
                  rcases hform2 with ⟨ha2, hnot2⟩ | ⟨tr2, htr2, j2, hj2, ha2⟩
                  · have hdiv' : ((k1 * maxCp + c1) * 1024 + t) / 1024 = ((m * maxCp + c1) * 1024 + t) / 1024 :=
                      congrArg (· / 1024) (ha1.symm.trans ha2)
                    have ha1' : ((k1 * maxCp + c1) * 1024 + t) / 1024 = k1 * maxCp + c1 := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                    have ha2' : ((m * maxCp + c1) * 1024 + t) / 1024 = m * maxCp + c1 := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                    have hkm : (k1 * maxCp + c1) / maxCp = (m * maxCp + c1) / maxCp := by rw [← ha1', ← ha2', hdiv']
                    have hd1 : (k1 * maxCp + c1) / maxCp = k1 := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc1, Nat.zero_add]
                    have hd2 : (m * maxCp + c1) / maxCp = m := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc1, Nat.zero_add]
                    omega
                  · exact hnot1 tr2 htr2
                  · exact hnot2 tr1 htr1
                  · have htrEq : tr1 = tr2 := hunq_inn c1 tr1 tr2 htr1 htr2
                    subst htrEq
                    set nTr := ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat
                    have hdiv' : (((k1 * nTr + j1) * maxCp + c1) * 1024 + t) / 1024 =
                        (((m * nTr + j2) * maxCp + c1) * 1024 + t) / 1024 := congrArg (· / 1024) (ha1.symm.trans ha2)
                    have ha1' : (((k1 * nTr + j1) * maxCp + c1) * 1024 + t) / 1024 = (k1 * nTr + j1) * maxCp + c1 := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                    have ha2' : (((m * nTr + j2) * maxCp + c1) * 1024 + t) / 1024 = (m * nTr + j2) * maxCp + c1 := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
                    have hqm : ((k1 * nTr + j1) * maxCp + c1) / maxCp = ((m * nTr + j2) * maxCp + c1) / maxCp := by
                      rw [← ha1', ← ha2', hdiv']
                    have hd1 : ((k1 * nTr + j1) * maxCp + c1) / maxCp = k1 * nTr + j1 := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc1, Nat.zero_add]
                    have hd2 : ((m * nTr + j2) * maxCp + c1) / maxCp = m * nTr + j2 := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc1, Nat.zero_add]
                    have hqeq : k1 * nTr + j1 = m * nTr + j2 := by omega
                    have hkd1 : (k1 * nTr + j1) / nTr = k1 := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj1, Nat.zero_add]
                    have hkd2 : (m * nTr + j2) / nTr = m := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj2, Nat.zero_add]
                    have : (k1 * nTr + j1) / nTr = (m * nTr + j2) / nTr := congrArg (· / nTr) hqeq
                    omega
                · intro sl0 hsl0
                  rw [issuedSlotsOfRaw_append] at hsl0
                  rcases List.mem_append.mp hsl0 with h1 | h2
                  · obtain ⟨k1, hk1, c1, hc1, hcs1, hcn1, hform1⟩ := isl sl0 h1
                    exact ⟨k1, by omega, c1, hc1, hcs1, hcn1, hform1⟩
                  · obtain ⟨c2, hc2, hcs2, hcn2, hform2⟩ := bsl sl0 h2
                    exact ⟨m, by omega, c2, hc2, hcs2, hcn2, hform2⟩
                · intro k hk c g hcg hgk
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
                  · exact List.mem_append_left _ (imem k hlt c g hcg hgk)
                  · exact List.mem_append_right _ (collectLoopCpIssues_eval_mem cuts L cid M₀ hcol c g hcg hgk)
                · intro j gr hj
                  by_cases hjm : j < lpM.1.length
                  · rw [List.getElem?_append_left hjm] at hj
                    rcases iwt j gr hj with hm | ⟨i, hij, hi⟩
                    · exact Or.inl hm
                    · exact Or.inr ⟨i, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
                  · have hge : lpM.1.length ≤ j := Nat.le_of_not_lt hjm
                    rw [List.getElem?_append_right hge] at hj
                    rcases bwt (j - lpM.1.length) gr hj with hm | ⟨i, hij, hi⟩
                    · rw [List.append_nil] at hm
                      rcases List.mem_append.mp hm with hp | hlp
                      · exact Or.inl hp
                      · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hlp
                        exact Or.inr ⟨i, by omega, by rw [List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt, hi_eq]⟩
                    · refine Or.inr ⟨lpM.1.length + i, by omega, ?_⟩
                      rw [List.getElem?_append_right (by omega)]
                      simpa [Nat.add_sub_cancel_left] using hi
            obtain ⟨lsh, lcp, lnd, lsl, lmem, lwt⟩ := hloop_inv nTrips
            set lpN := (List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
              let (bA, bC) := DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [(0, k)] body
              (aAcc ++ bA, cAcc ++ bC)
            have hpfxSlots' : ∀ sl0 ∈ issuedSlotsOfRaw (pfxRaw ++ lpN.1),
                ∃ k c, c < maxCp ∧ c ∈ seen' ∧ sl0 = (k * maxCp + c) * 1024 + t := by
              intro sl0 hsl0
              rw [issuedSlotsOfRaw_append] at hsl0
              rcases List.mem_append.mp hsl0 with h1 | h2
              · obtain ⟨k, c, h1, h2, h3⟩ := hpfxSlots sl0 h1
                exact ⟨k, c, h1, hsub_seen c h2, h3⟩
              · obtain ⟨k, _, c, h1, h2, _, hform⟩ := lsl sl0 h2
                rcases hform with ⟨heq, _⟩ | ⟨tr, _, j, _, heq⟩
                · exact ⟨k, c, h1, h2, heq⟩
                · exact ⟨k * ((evalInt (cutThreadEnv cuts L cid t) M₀ tr).getD (0 : ℤ)).toNat + j, c, h1, h2, heq⟩
            have hstraight' : ∀ c g, (c, g) ∈ straightIss →
                evalInt (cutThreadEnv cuts L cid t) M₀ g = some 1 →
                (.contrib (copyObjId (2 * (c * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ lpN.1 :=
              fun c g h1 h2 => List.mem_append_left _ (hstraight c g h1 h2)
            have hprevLoops' : ∀ lg₁ trips₁ loopIss₁, (lg₁, trips₁, loopIss₁) ∈ (lg, trips, loopIss) :: prevLoops →
                evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 →
                ∀ k₁ < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₁).getD (0 : ℤ)).toNat,
                ∀ c g, (c, g) ∈ loopIss₁ →
                evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ g = some 1 →
                (.contrib (copyObjId (2 * ((k₁ * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw ++ lpN.1 := by
              intro lg₁ trips₁ loopIss₁ hm hlg₁ k₁ hk₁ c g hcg hgk
              rcases List.mem_cons.mp hm with heq | hmem
              · injection heq with h1 h23; injection h23 with h2 h3; subst h1; subst h2; subst h3
                have hiter : iterListEnv (cutThreadEnv cuts L cid t) [] = cutThreadEnv cuts L cid t := by
                  funext v; cases v <;> rfl
                have hk₁' : k₁ < nTrips := by simpa [nTrips, hiter] using hk₁
                exact List.mem_append_right _ (lmem k₁ hk₁' c g hcg hgk)
              · exact List.mem_append_left _ (hprevLoops lg₁ trips₁ loopIss₁ hmem hlg₁ k₁ hk₁ c g hcg hgk)
            obtain ⟨rsh, rcp, rnd, rdisj, rwt⟩ := ih hrestChk hpfxSlots' hstraight' hprevLoops'
            have hlp_disj_pfx : ∀ sl0 ∈ issuedSlotsOfRaw lpN.1, sl0 ∉ issuedSlotsOfRaw pfxRaw := by
              intro sl0 hsl0 hp
              obtain ⟨k1, _, c1, hc1, _, hcn1, hform1⟩ := lsl sl0 hsl0
              obtain ⟨k2, c2, hc2, hcs2, heq2⟩ := hpfxSlots sl0 hp
              have hq1 : ∃ q1, sl0 = (q1 * maxCp + c1) * 1024 + t := by
                rcases hform1 with ⟨h, _⟩ | ⟨tr, _, j, _, h⟩
                · exact ⟨k1, h⟩
                · exact ⟨k1 * ((evalInt (cutThreadEnv cuts L cid t) M₀ tr).getD (0 : ℤ)).toNat + j, h⟩
              obtain ⟨q1, heq1⟩ := hq1
              have hdiv : ((q1 * maxCp + c1) * 1024 + t) / 1024 = ((k2 * maxCp + c2) * 1024 + t) / 1024 :=
                congrArg (· / 1024) (heq1.symm.trans heq2)
              have h1 : ((q1 * maxCp + c1) * 1024 + t) / 1024 = q1 * maxCp + c1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
              have h2 : ((k2 * maxCp + c2) * 1024 + t) / 1024 = k2 * maxCp + c2 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 1024), Nat.div_eq_of_lt ht, Nat.zero_add]
              have hmod : (q1 * maxCp + c1) % maxCp = (k2 * maxCp + c2) % maxCp := by
                rw [← h1, ← h2, hdiv]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc1,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc2] at hmod
              subst hmod; exact hcn1 hcs2
            have heval_eq : DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] (.loop 0 site place lg trips th body :: rest) =
                (lpN.1 ++ (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] rest).1,
                 lpN.2 ++ (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] rest).2) := by
              simp only [DlfSummary.evalItems, hne_lg, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [heval_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact lsh x h1
              · exact rsh x h2
            · rw [expectedCopiesOfRaw_append, lcp, rcp]
            · rw [issuedSlotsOfRaw_append, List.nodup_append]
              refine ⟨lnd, rnd, ?_⟩
              intro sl1 hsl1 sl2 hsl2 heq
              subst heq
              exact rdisj sl1 hsl2 (by rw [issuedSlotsOfRaw_append]; exact List.mem_append_right _ hsl1)
            · intro sl0 hsl0
              rw [issuedSlotsOfRaw_append] at hsl0
              rcases List.mem_append.mp hsl0 with h1 | h2
              · exact hlp_disj_pfx sl0 h1
              · intro hp
                exact rdisj sl0 h2 (by rw [issuedSlotsOfRaw_append]; exact List.mem_append_left _ hp)
            · intro j gr hj
              by_cases hjl : j < lpN.1.length
              · rw [List.getElem?_append_left hjl] at hj
                rcases lwt j gr hj with hm | ⟨i, hij, hi⟩
                · exact Or.inl hm
                · exact Or.inr ⟨i, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
              · have hge : lpN.1.length ≤ j := Nat.le_of_not_lt hjl
                rw [List.getElem?_append_right hge] at hj
                rcases rwt (j - lpN.1.length) gr hj with hm | ⟨i, hij, hi⟩
                · rcases List.mem_append.mp hm with hp | hlp
                  · exact Or.inl hp
                  · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hlp
                    exact Or.inr ⟨i, by omega, by rw [List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt, hi_eq]⟩
                · refine Or.inr ⟨lpN.1.length + i, by omega, ?_⟩
                  rw [List.getElem?_append_right (by omega)]
                  simpa [Nat.add_sub_cancel_left] using hi
          · have hne_lg : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg != some 1) = true := by simp [bne, hlg]
            have hpfxSlots' : ∀ sl0 ∈ issuedSlotsOfRaw pfxRaw,
                ∃ k c, c < maxCp ∧ c ∈ seen' ∧ sl0 = (k * maxCp + c) * 1024 + t := by
              intro sl0 hsl0
              obtain ⟨k, c, h1, h2, h3⟩ := hpfxSlots sl0 hsl0
              exact ⟨k, c, h1, hsub_seen c h2, h3⟩
            have hprevLoops' : ∀ lg₁ trips₁ loopIss₁, (lg₁, trips₁, loopIss₁) ∈ (lg, trips, loopIss) :: prevLoops →
                evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 →
                ∀ k₁ < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₁).getD (0 : ℤ)).toNat,
                ∀ c g, (c, g) ∈ loopIss₁ →
                evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ g = some 1 →
                (.contrib (copyObjId (2 * ((k₁ * maxCp + c) * 1024 + t))) 1, (0 : ℤ), false) ∈ pfxRaw := by
              intro lg₁ trips₁ loopIss₁ hm hlg₁ k₁ hk₁ c g hcg hgk
              rcases List.mem_cons.mp hm with heq | hmem
              · injection heq with h1 _; subst h1
                have hiter : iterListEnv (cutThreadEnv cuts L cid t) [] = cutThreadEnv cuts L cid t := by
                  funext v; cases v <;> rfl
                rw [hiter] at hlg; exact absurd hlg₁ hlg
              · exact hprevLoops lg₁ trips₁ loopIss₁ hmem hlg₁ k₁ hk₁ c g hcg hgk
            obtain ⟨rsh, rcp, rnd, rdisj, rwt⟩ := ih hrestChk hpfxSlots' hstraight hprevLoops'
            simp only [DlfSummary.evalItems, hne_lg, ↓reduceIte, List.nil_append]
            exact ⟨rsh, rcp, rnd, rdisj, rwt⟩

/-! ### `numberRawActs` invariant on mixed `bar.sync 0` + `cp.async` raw sequences -/

private structure NumberedBarCpInv (t R : Nat) (acts : List (SyncAct × ℤ)) (cnts : List (Nat × Nat)) : Prop where
  cnts_bar : (cnts.lookup (barObjId 0)).getD 0 = R
  cnts_other : ∀ o, o ≠ barObjId 0 → cnts.lookup o = none
  cnts_bar_some : 0 < R → cnts.lookup (barObjId 0) = some R
  cnts_bar_none : R = 0 → cnts.lookup (barObjId 0) = none
  shape : ∀ x ∈ acts,
    (∃ r : Nat, r < R ∧ (x = (SyncAct.contrib (barObjId 0) 1, (r : ℤ)) ∨ x = (SyncAct.waitRound (barObjId 0), (r : ℤ)))) ∨
    (∃ sl, sl % 1024 = t ∧ x = (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) ∨
    (∃ gr, gr % 1024 = t ∧ x = (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ)))
  bar_pair : ∀ (i : Nat),
    (acts[i]? = some (SyncAct.contrib (barObjId 0) 1, (acts[i]?.map (·.2)).getD (0 : ℤ)) →
      ∃ r : Nat, r < R ∧ i + 1 < acts.length ∧
        acts[i]? = some (SyncAct.contrib (barObjId 0) 1, (r : ℤ)) ∧
        acts[i + 1]? = some (SyncAct.waitRound (barObjId 0), (r : ℤ)) ∧
        ((acts.take i).map (·.1)).count (SyncAct.waitRound (barObjId 0)) = r) ∧
    (acts[i]? = some (SyncAct.waitRound (barObjId 0), (acts[i]?.map (·.2)).getD (0 : ℤ)) →
      0 < i ∧
      ∃ r : Nat, r < R ∧
        acts[i - 1]? = some (SyncAct.contrib (barObjId 0) 1, (r : ℤ)) ∧
        acts[i]? = some (SyncAct.waitRound (barObjId 0), (r : ℤ)))
  bar_once : ∀ r < R, ∃ i, i + 1 < acts.length ∧
    acts[i]? = some (SyncAct.contrib (barObjId 0) 1, (r : ℤ)) ∧
    acts[i + 1]? = some (SyncAct.waitRound (barObjId 0), (r : ℤ))
  bar_mono : ∀ (i j : Nat) (ri rj : ℤ),
    acts[i]? = some (SyncAct.waitRound (barObjId 0), ri) →
    acts[j]? = some (SyncAct.contrib (barObjId 0) 1, rj) →
    ri < rj → i < j
  bar_uniq : ∀ (i j : Nat) (r : ℤ),
    acts[i]? = some (SyncAct.contrib (barObjId 0) 1, r) →
    acts[j]? = some (SyncAct.contrib (barObjId 0) 1, r) →
    i = j
  cp_uniq : ∀ (i j sl : Nat),
    acts[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ)) →
    acts[j]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ)) →
    i = j
  cp_wait_after : ∀ (j gr : Nat),
    acts[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ)) →
    ∃ i < j, acts[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ))
  cp_issued_iff : ∀ sl,
    (∃ (i : Nat), acts[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) ↔
    sl ∈ (acts.filterMap fun x => match x with
      | (.contrib o 1, 0) => if o ≠ barObjId 0 then some ((o - 2) / 10) else none
      | _ => none)

private theorem numberRawActs_foldl_barCp_inv {t : Nat} (ht : t < 1024) :
    ∀ (raw : List (SyncAct × ℤ × Bool)) (acc : List (SyncAct × ℤ)) (cnts : List (Nat × Nat))
      (R₀ : Nat) (seenSl : List Nat),
      NumberedBarCpInv t R₀ acc cnts →
      seenSl.Nodup →
      (∀ sl, sl ∈ seenSl ↔ ∃ (i : Nat), acc[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) →
      (∀ x ∈ raw,
        x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
        (∃ sl, sl % 1024 = t ∧ x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
        (∃ gr, gr % 1024 = t ∧ x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false))) →
      (issuedSlotsOfRaw raw).Nodup →
      (∀ sl ∈ issuedSlotsOfRaw raw, sl ∉ seenSl) →
      (∀ (j gr : Nat),
        raw[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
        gr ∈ seenSl ∨ ∃ i < j, raw[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false)) →
      let res := raw.foldl (init := (acc, cnts)) fun (acc, cnts) (act, fixedNum, isSym) =>
        if !isSym then (acc ++ [(act, fixedNum)], cnts)
        else match act with
          | .contrib o a =>
            let r := (cnts.lookup o).getD 0
            let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
            (acc ++ [(.contrib o a, (r : ℤ)), (.waitRound o, (r : ℤ))], cnts')
          | _ => (acc, cnts)
      NumberedBarCpInv t (R₀ + raw.count (.contrib (barObjId 0) 1, (0 : ℤ), true)) res.1 res.2 ∧
      (∀ sl, (∃ (i : Nat), res.1[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) ↔
        (sl ∈ seenSl ∨ sl ∈ issuedSlotsOfRaw raw)) := by
  intro raw
  induction raw with
  | nil =>
    intro acc cnts R₀ seenSl hinv _ hseen _ _ _ _
    simp only [List.foldl_nil, List.count_nil, Nat.add_zero, issuedSlotsOfRaw, List.not_mem_nil, or_false]
    exact ⟨hinv, fun sl => (hseen sl).symm⟩
  | cons hd tl ih =>
    intro acc cnts R₀ seenSl hinv hndSeen hseen hshape hndRaw hdisj hwt
    have hhd := hshape hd (List.mem_cons_self ..)
    have htl_shape : ∀ x ∈ tl,
        x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
        (∃ sl, sl % 1024 = t ∧ x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
        (∃ gr, gr % 1024 = t ∧ x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false)) :=
      fun x hx => hshape x (List.mem_cons_of_mem _ hx)
    -- Helper: total count of waitRound (barObjId 0) in `acc` is `R₀`
    have hacc_wcnt : (acc.map (·.1)).count (.waitRound (barObjId 0)) = R₀ := by
      -- Prove by counting indices with `waitRound`: bijects with `0 .. R₀ - 1`
      have hcnt_eq : ∀ (xs : List (SyncAct × ℤ)) (m : Nat),
          (∀ (i : Nat), xs[i]? = some (SyncAct.waitRound (barObjId 0), (xs[i]?.map (·.2)).getD (0 : ℤ)) →
            0 < i ∧ ∃ r < m, xs[i - 1]? = some (SyncAct.contrib (barObjId 0) 1, (r : ℤ)) ∧
              xs[i]? = some (SyncAct.waitRound (barObjId 0), (r : ℤ))) →
          (∀ (i : Nat), xs[i]? = some (SyncAct.contrib (barObjId 0) 1, (xs[i]?.map (·.2)).getD (0 : ℤ)) →
            ∃ r < m, i + 1 < xs.length ∧ xs[i]? = some (SyncAct.contrib (barObjId 0) 1, (r : ℤ)) ∧
              xs[i + 1]? = some (SyncAct.waitRound (barObjId 0), (r : ℤ)) ∧
              ((xs.take i).map (·.1)).count (.waitRound (barObjId 0)) = r) →
          (∀ r < m, ∃ i, i + 1 < xs.length ∧
            xs[i]? = some (SyncAct.contrib (barObjId 0) 1, (r : ℤ)) ∧
            xs[i + 1]? = some (SyncAct.waitRound (barObjId 0), (r : ℤ))) →
          (∀ (i j : Nat) (r : ℤ), xs[i]? = some (SyncAct.contrib (barObjId 0) 1, r) →
            xs[j]? = some (SyncAct.contrib (barObjId 0) 1, r) → i = j) →
          (xs.map (·.1)).count (.waitRound (barObjId 0)) = m := by
        intro xs m hwp hcp honce huniq
        have hcard : (xs.map (·.1)).count (.waitRound (barObjId 0)) =
            ((Finset.range xs.length).filter fun i => xs[i]?.map (·.1) = some (SyncAct.waitRound (barObjId 0))).card := by
          clear hwp hcp honce huniq
          induction xs using List.reverseRecOn with
          | nil => simp
          | append_singleton l a ihl =>
            rw [List.map_append, List.map_singleton, List.count_append, List.count_singleton, ihl,
                List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
            have hmem : ∀ i ∈ Finset.range l.length,
                ((l ++ [a])[i]?.map (·.1) = some (SyncAct.waitRound (barObjId 0))) ↔
                (l[i]?.map (·.1) = some (SyncAct.waitRound (barObjId 0))) := by
              intro i hi; rw [List.getElem?_append_left (Finset.mem_range.mp hi)]
            have hfilt_eq : (Finset.range l.length).filter (fun i => (l ++ [a])[i]?.map (·.1) = some (SyncAct.waitRound (barObjId 0))) =
                (Finset.range l.length).filter (fun i => l[i]?.map (·.1) = some (SyncAct.waitRound (barObjId 0))) :=
              Finset.filter_congr hmem
            have hlast : (l ++ [a])[l.length]?.map (·.1) = some a.1 := by simp
            rw [hlast]
            by_cases ha : a.1 = .waitRound (barObjId 0)
            · simp [ha, hfilt_eq, Finset.card_insert_of_notMem, Nat.add_comm]
            · have hbeq : (a.1 == .waitRound (barObjId 0)) = false := beq_false_of_ne ha
              simp [ha, hbeq, hfilt_eq]
        rw [hcard]
        symm
        rw [← Finset.card_range m]
        refine Finset.card_bij (fun r hr => (honce r (Finset.mem_range.mp hr)).choose + 1) ?_ ?_ ?_
        · intro r hr
          have hs := (honce r (Finset.mem_range.mp hr)).choose_spec
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs.1, ?_⟩
          simp [hs.2.2]
        · intro r₁ hr₁ r₂ hr₂ heq
          have hs₁ := (honce r₁ (Finset.mem_range.mp hr₁)).choose_spec
          have hs₂ := (honce r₂ (Finset.mem_range.mp hr₂)).choose_spec
          have hi : (honce r₁ (Finset.mem_range.mp hr₁)).choose = (honce r₂ (Finset.mem_range.mp hr₂)).choose := by omega
          have h1 := hs₁.2.1; rw [hi] at h1; rw [hs₂.2.1] at h1
          injection h1 with h1'; injection h1' with _ hr; omega
        · intro i hi
          obtain ⟨hiLt, hget⟩ := Finset.mem_filter.mp hi
          have hiLt' : i < xs.length := Finset.mem_range.mp hiLt
          have hget' : xs[i]? = some (SyncAct.waitRound (barObjId 0), (xs[i]?.map (·.2)).getD (0 : ℤ)) := by
            rw [List.getElem?_eq_getElem hiLt'] at hget ⊢
            simp only [Option.map_some, Option.some.injEq] at hget
            simp [← hget]
          obtain ⟨hi0, r, hr, hprev, _⟩ := hwp i hget'
          refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
          have hs := (honce r hr).choose_spec
          have hidx := huniq _ (i - 1) (r : ℤ) hs.2.1 hprev
          omega
      exact hcnt_eq acc R₀ (fun i => (hinv.bar_pair i).2) (fun i => (hinv.bar_pair i).1) hinv.bar_once hinv.bar_uniq
    rcases hhd with rfl | ⟨sl, hsl_mod, rfl⟩ | ⟨gr, hgr_mod, rfl⟩
    · -- Case 1: `bar.sync 0` (`isSym = true`)
      simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hinv.cnts_bar,
        List.count_cons_self]
      let acc' := acc ++ [(.contrib (barObjId 0) 1, (R₀ : ℤ)), (.waitRound (barObjId 0), (R₀ : ℤ))]
      let cnts' := (barObjId 0, R₀ + 1) :: cnts.filter (·.1 != barObjId 0)
      have hcnt_other : ∀ o, o ≠ barObjId 0 → cnts'.lookup o = none := by
        intro o ho
        have hbeq : (o == barObjId 0) = false := beq_false_of_ne ho
        simp only [cnts', List.lookup_cons, hbeq]
        have hnone := hinv.cnts_other o ho
        clear hinv hacc_wcnt
        induction cnts with
        | nil => rfl
        | cons p ps ihp =>
          rcases p with ⟨k, v⟩
          by_cases hk : k = barObjId 0
          · subst hk
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            simp only [List.lookup_cons, hbeq] at hnone
            exact ihp hnone
          · have hkb : (k != barObjId 0) = true := bne_iff_ne.mpr hk
            simp only [List.filter_cons, hkb, ↓reduceIte, List.lookup_cons]
            simp only [List.lookup_cons] at hnone
            split at hnone
            · cases hnone
            · rename_i hok; simp [hok, ihp hnone]
      have hinv' : NumberedBarCpInv t (R₀ + 1) acc' cnts' := by
        refine ⟨?_, hcnt_other, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [cnts', List.lookup]
        · intro _; simp [cnts', List.lookup]
        · intro h; omega
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · rcases hinv.shape x h1 with ⟨r, hr, hrx⟩ | h2 | h3
            · exact Or.inl ⟨r, by omega, hrx⟩
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact Or.inl ⟨R₀, by omega, Or.inl rfl⟩
            · exact Or.inl ⟨R₀, by omega, Or.inr rfl⟩
        · intro i
          constructor
          · intro hi
            by_cases hilt : i < acc.length
            · rw [List.getElem?_append_left hilt] at hi
              obtain ⟨r, hr, hlt1, ha1, ha2, hcnt⟩ := (hinv.bar_pair i).1 hi
              refine ⟨r, by omega, by simp [acc']; omega,
                by rw [List.getElem?_append_left hilt]; exact ha1,
                by rw [List.getElem?_append_left hlt1]; exact ha2, ?_⟩
              rw [List.take_append_of_le_length (by omega)]; exact hcnt
            · have hge : acc.length ≤ i := Nat.le_of_not_lt hilt
              rw [List.getElem?_append_right hge] at hi
              rcases Nat.eq_or_lt_of_le hge with rfl | hgt
              · refine ⟨R₀, by omega, by simp [acc'], ?_, ?_, ?_⟩
                · simp [acc']
                · simp [acc']
                · rw [List.take_append_of_le_length (le_refl _), List.take_length]; exact hacc_wcnt
              · have hsub : i - acc.length = 1 ∨ 2 ≤ i - acc.length := by omega
                rcases hsub with h1 | h2
                · rw [h1] at hi; simp at hi
                · have hnone : ([(SyncAct.contrib (barObjId 0) 1, (R₀ : ℤ)), (SyncAct.waitRound (barObjId 0), (R₀ : ℤ))])[i - acc.length]? = none :=
                    List.getElem?_eq_none (by simp; omega)
                  rw [hnone] at hi; simp at hi
          · intro hi
            by_cases hilt : i < acc.length
            · rw [List.getElem?_append_left hilt] at hi
              obtain ⟨hi0, r, hr, ha1, ha2⟩ := (hinv.bar_pair i).2 hi
              exact ⟨hi0, r, by omega,
                by rw [List.getElem?_append_left (by omega)]; exact ha1,
                by rw [List.getElem?_append_left hilt]; exact ha2⟩
            · have hge : acc.length ≤ i := Nat.le_of_not_lt hilt
              rw [List.getElem?_append_right hge] at hi
              rcases Nat.eq_or_lt_of_le hge with rfl | hgt
              · simp at hi
              · have hsub : i - acc.length = 1 ∨ 2 ≤ i - acc.length := by omega
                rcases hsub with h1 | h2
                · have hi_eq : i = acc.length + 1 := by omega
                  subst hi_eq
                  refine ⟨by omega, R₀, by omega, ?_, ?_⟩
                  · simp [acc']
                  · simp [acc']
                · have hnone : ([(SyncAct.contrib (barObjId 0) 1, (R₀ : ℤ)), (SyncAct.waitRound (barObjId 0), (R₀ : ℤ))])[i - acc.length]? = none :=
                    List.getElem?_eq_none (by simp; omega)
                  rw [hnone] at hi; simp at hi
        · intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · obtain ⟨i, hi1, ha1, ha2⟩ := hinv.bar_once r hlt
            exact ⟨i, by simp [acc']; omega,
              by rw [List.getElem?_append_left (by omega)]; exact ha1,
              by rw [List.getElem?_append_left hi1]; exact ha2⟩
          · exact ⟨acc.length, by simp [acc'], by simp [acc'], by simp [acc']⟩
        · intro i j ri rj hi hj hlt
          by_cases hilt : i < acc.length <;> by_cases hjlt : j < acc.length
          · rw [List.getElem?_append_left hilt] at hi
            rw [List.getElem?_append_left hjlt] at hj
            exact hinv.bar_mono i j ri rj hi hj hlt
          · omega
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
            rw [List.getElem?_append_left hjlt] at hj
            have hri : ri = R₀ := by
              cases hsub : i - acc.length with
              | zero => rw [hsub] at hi; simp at hi
              | succ k =>
                cases k with
                | zero => rw [hsub] at hi; simp at hi; exact hi.symm
                | succ k' => rw [hsub] at hi; simp at hi
            have hrj_lt : rj < R₀ := by
              have hmem := List.mem_of_getElem? hj
              rcases hinv.shape _ hmem with ⟨r, hr, h1 | h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
              · injection h1 with _ hr'; omega
              · cases h2
              · injection h2 with h2' _; simp [barObjId, copyObjId] at h2'
              · cases h2
            omega
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
            rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
            have hri : ri = R₀ := by
              cases hsub : i - acc.length with
              | zero => rw [hsub] at hi; simp at hi
              | succ k =>
                cases k with
                | zero => rw [hsub] at hi; simp at hi; exact hi.symm
                | succ k' => rw [hsub] at hi; simp at hi
            have hrj : rj = R₀ := by
              cases hsub : j - acc.length with
              | zero => rw [hsub] at hj; simp at hj; exact hj.symm
              | succ k =>
                cases k with
                | zero => rw [hsub] at hj; simp at hj
                | succ k' => rw [hsub] at hj; simp at hj
            omega
        · intro i j r hi hj
          by_cases hilt : i < acc.length <;> by_cases hjlt : j < acc.length
          · rw [List.getElem?_append_left hilt] at hi
            rw [List.getElem?_append_left hjlt] at hj
            exact hinv.bar_uniq i j r hi hj
          · rw [List.getElem?_append_left hilt] at hi
            rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
            have hrj : r = R₀ := by
              cases hsub : j - acc.length with
              | zero => rw [hsub] at hj; simp at hj; exact hj.symm
              | succ k => cases k <;> (rw [hsub] at hj; simp at hj)
            have hri : r < R₀ := by
              rcases hinv.shape _ (List.mem_of_getElem? hi) with ⟨r', hr', h1 | h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
              · injection h1 with _ h'; omega
              · cases h2
              · injection h2 with h2' _; simp [barObjId, copyObjId] at h2'
              · cases h2
            omega
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
            rw [List.getElem?_append_left hjlt] at hj
            have hri : r = R₀ := by
              cases hsub : i - acc.length with
              | zero => rw [hsub] at hi; simp at hi; exact hi.symm
              | succ k => cases k <;> (rw [hsub] at hi; simp at hi)
            have hrj : r < R₀ := by
              rcases hinv.shape _ (List.mem_of_getElem? hj) with ⟨r', hr', h1 | h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
              · injection h1 with _ h'; omega
              · cases h2
              · injection h2 with h2' _; simp [barObjId, copyObjId] at h2'
              · cases h2
            omega
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
            rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
            have hi0 : i - acc.length = 0 := by
              cases hsub : i - acc.length with
              | zero => rfl
              | succ k => cases k <;> (rw [hsub] at hi; simp at hi)
            have hj0 : j - acc.length = 0 := by
              cases hsub : j - acc.length with
              | zero => rfl
              | succ k => cases k <;> (rw [hsub] at hj; simp at hj)
            omega
        · intro i j sl hi hj
          have hilt : i < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
            cases hsub : i - acc.length with
            | zero => rw [hsub] at hi; simp [barObjId, copyObjId] at hi
            | succ k => cases k <;> (rw [hsub] at hi; simp at hi)
          have hjlt : j < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hj
            cases hsub : j - acc.length with
            | zero => rw [hsub] at hj; simp [barObjId, copyObjId] at hj
            | succ k => cases k <;> (rw [hsub] at hj; simp at hj)
          rw [List.getElem?_append_left hilt] at hi
          rw [List.getElem?_append_left hjlt] at hj
          exact hinv.cp_uniq i j sl hi hj
        · intro j gr hj
          have hjlt : j < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hj
            cases hsub : j - acc.length with
            | zero => rw [hsub] at hj; simp at hj
            | succ k => cases k <;> (rw [hsub] at hj; simp at hj)
          rw [List.getElem?_append_left hjlt] at hj
          obtain ⟨i, hij, hi⟩ := hinv.cp_wait_after j gr hj
          exact ⟨i, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
        · intro sl
          have h1 : (∃ (i : Nat), acc'[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) ↔
              (∃ (i : Nat), acc[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) := by
            constructor
            · rintro ⟨i, hi⟩
              have hilt : i < acc.length := by
                by_contra hge
                rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
                cases hsub : i - acc.length with
                | zero => rw [hsub] at hi; simp [barObjId, copyObjId] at hi
                | succ k => cases k <;> (rw [hsub] at hi; simp at hi)
              rw [List.getElem?_append_left hilt] at hi; exact ⟨i, hi⟩
            · rintro ⟨i, hi⟩
              have hilt : i < acc.length := by
                by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
              exact ⟨i, by rw [List.getElem?_append_left hilt]; exact hi⟩
          rw [h1, hinv.cp_issued_iff]
          simp [acc', List.filterMap_append, barObjId]
          intro h; split at h
          · rename_i o heq
            simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at heq
            simp [heq.1.1] at h
          · cases h
      have hseen' : ∀ sl, sl ∈ seenSl ↔ ∃ (i : Nat), acc'[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ)) := by
        intro sl; rw [hseen sl]
        constructor
        · rintro ⟨i, hi⟩
          have hilt : i < acc.length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          exact ⟨i, by rw [List.getElem?_append_left hilt]; exact hi⟩
        · rintro ⟨i, hi⟩
          have hilt : i < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
            cases hsub : i - acc.length with
            | zero => rw [hsub] at hi; simp [barObjId, copyObjId] at hi
            | succ k => cases k <;> (rw [hsub] at hi; simp at hi)
          rw [List.getElem?_append_left hilt] at hi; exact ⟨i, hi⟩
      have hwt' : ∀ (j gr : Nat),
          tl[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
          gr ∈ seenSl ∨ ∃ i < j, tl[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false) := by
        intro j gr hj
        rcases hwt (j + 1) gr (by simpa using hj) with hm | ⟨i, hij, hi⟩
        · exact Or.inl hm
        · cases i with
          | zero => simp at hi
          | succ i' => exact Or.inr ⟨i', by omega, by simpa using hi⟩
      have hres := ih acc' cnts' (R₀ + 1) seenSl hinv' hndSeen hseen' htl_shape
        (by simpa [issuedSlotsOfRaw] using hndRaw) (by simpa [issuedSlotsOfRaw] using hdisj) hwt'
      have hadd : R₀ + 1 + tl.count (.contrib (barObjId 0) 1, (0 : ℤ), true) =
          R₀ + (tl.count (.contrib (barObjId 0) 1, (0 : ℤ), true) + 1) := by omega
      simpa [acc', cnts', issuedSlotsOfRaw, hadd] using hres
    · -- Case 2: `cpIssue` (`isSym = false`)
      simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]
      have hcnt_hd : ((.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false) :: tl).count (.contrib (barObjId 0) 1, (0 : ℤ), true) =
          tl.count (.contrib (barObjId 0) 1, (0 : ℤ), true) := by
        simp [List.count_cons, barObjId, copyObjId]
      rw [hcnt_hd]
      let acc' := acc ++ [(.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))]
      have hsl_not_seen : sl ∉ seenSl := hdisj sl (by simp [issuedSlotsOfRaw, copyObjId_even_inv])
      have hnd_tl : (issuedSlotsOfRaw tl).Nodup ∧ sl ∉ issuedSlotsOfRaw tl := by
        simp only [issuedSlotsOfRaw, copyObjId_even_inv, List.nodup_cons] at hndRaw
        exact ⟨hndRaw.2, hndRaw.1⟩
      have hinv' : NumberedBarCpInv t R₀ acc' cnts := by
        refine ⟨hinv.cnts_bar, hinv.cnts_other, hinv.cnts_bar_some, hinv.cnts_bar_none, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hinv.shape x h1
          · simp only [List.mem_singleton] at h2; subst h2
            exact Or.inr (Or.inl ⟨sl, hsl_mod, rfl⟩)
        · intro i
          constructor
          · intro hi
            have hilt : i < acc.length := by
              by_contra hge
              rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
              cases hsub : i - acc.length with
              | zero => rw [hsub] at hi; simp [barObjId, copyObjId] at hi
              | succ _ => rw [hsub] at hi; simp at hi
            rw [List.getElem?_append_left hilt] at hi
            obtain ⟨r, hr, hlt1, ha1, ha2, hcnt⟩ := (hinv.bar_pair i).1 hi
            refine ⟨r, hr, by simp [acc']; omega,
              by rw [List.getElem?_append_left hilt]; exact ha1,
              by rw [List.getElem?_append_left hlt1]; exact ha2, ?_⟩
            rw [List.take_append_of_le_length (by omega)]; exact hcnt
          · intro hi
            have hilt : i < acc.length := by
              by_contra hge
              rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
              cases hsub : i - acc.length with
              | zero => rw [hsub] at hi; simp at hi
              | succ _ => rw [hsub] at hi; simp at hi
            rw [List.getElem?_append_left hilt] at hi
            obtain ⟨hi0, r, hr, ha1, ha2⟩ := (hinv.bar_pair i).2 hi
            exact ⟨hi0, r, hr,
              by rw [List.getElem?_append_left (by omega)]; exact ha1,
              by rw [List.getElem?_append_left hilt]; exact ha2⟩
        · intro r hr
          obtain ⟨i, hi1, ha1, ha2⟩ := hinv.bar_once r hr
          exact ⟨i, by simp [acc']; omega,
            by rw [List.getElem?_append_left (by omega)]; exact ha1,
            by rw [List.getElem?_append_left hi1]; exact ha2⟩
        · intro i j ri rj hi hj hlt
          have hilt : i < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
            cases hsub : i - acc.length <;> (rw [hsub] at hi; simp at hi)
          have hjlt : j < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hj
            cases hsub : j - acc.length with
            | zero => rw [hsub] at hj; simp [barObjId, copyObjId] at hj
            | succ _ => rw [hsub] at hj; simp at hj
          rw [List.getElem?_append_left hilt] at hi
          rw [List.getElem?_append_left hjlt] at hj
          exact hinv.bar_mono i j ri rj hi hj hlt
        · intro i j r hi hj
          have hilt : i < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
            cases hsub : i - acc.length with
            | zero => rw [hsub] at hi; simp [barObjId, copyObjId] at hi
            | succ _ => rw [hsub] at hi; simp at hi
          have hjlt : j < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hj
            cases hsub : j - acc.length with
            | zero => rw [hsub] at hj; simp [barObjId, copyObjId] at hj
            | succ _ => rw [hsub] at hj; simp at hj
          rw [List.getElem?_append_left hilt] at hi
          rw [List.getElem?_append_left hjlt] at hj
          exact hinv.bar_uniq i j r hi hj
        · intro i j sl' hi hj
          by_cases hilt : i < acc.length <;> by_cases hjlt : j < acc.length
          · rw [List.getElem?_append_left hilt] at hi
            rw [List.getElem?_append_left hjlt] at hj
            exact hinv.cp_uniq i j sl' hi hj
          · rw [List.getElem?_append_left hilt] at hi
            rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
            have hslEq : sl = sl' := by
              cases hsub : j - acc.length with
              | zero => rw [hsub] at hj; simp [copyObjId] at hj; omega
              | succ _ => rw [hsub] at hj; simp at hj
            subst hslEq
            exact absurd ((hseen sl).mpr ⟨i, hi⟩) hsl_not_seen
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
            rw [List.getElem?_append_left hjlt] at hj
            have hslEq : sl = sl' := by
              cases hsub : i - acc.length with
              | zero => rw [hsub] at hi; simp [copyObjId] at hi; omega
              | succ _ => rw [hsub] at hi; simp at hi
            subst hslEq
            exact absurd ((hseen sl).mpr ⟨j, hj⟩) hsl_not_seen
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
            rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
            have hi0 : i - acc.length = 0 := by
              cases hsub : i - acc.length with | zero => rfl | succ _ => rw [hsub] at hi; simp at hi
            have hj0 : j - acc.length = 0 := by
              cases hsub : j - acc.length with | zero => rfl | succ _ => rw [hsub] at hj; simp at hj
            omega
        · intro j gr hj
          have hjlt : j < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hj
            cases hsub : j - acc.length <;> (rw [hsub] at hj; simp at hj)
          rw [List.getElem?_append_left hjlt] at hj
          obtain ⟨i, hij, hi⟩ := hinv.cp_wait_after j gr hj
          exact ⟨i, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
        · intro sl'
          constructor
          · rintro ⟨i, hi⟩
            by_cases hilt : i < acc.length
            · rw [List.getElem?_append_left hilt] at hi
              have h1 := (hinv.cp_issued_iff sl').mp ⟨i, hi⟩
              simp only [acc', List.filterMap_append, List.mem_append]
              exact Or.inl h1
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
              have hslEq : sl = sl' := by
                cases hsub : i - acc.length with
                | zero => rw [hsub] at hi; simp [copyObjId] at hi; omega
                | succ _ => rw [hsub] at hi; simp at hi
              subst hslEq
              simp [acc', List.filterMap_append, barObjId, copyObjId]
              right; omega
          · intro hmem
            simp only [acc', List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
              List.mem_append] at hmem
            rcases hmem with h1 | h2
            · obtain ⟨i, hi⟩ := (hinv.cp_issued_iff sl').mpr h1
              have hilt : i < acc.length := by
                by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
              exact ⟨i, by rw [List.getElem?_append_left hilt]; exact hi⟩
            · have hne_bar : copyObjId (2 * sl) ≠ barObjId 0 := by simp [barObjId, copyObjId]
              simp only [bne_iff_ne, ne_eq, hne_bar, not_false_eq_true, ↓reduceIte,
                copyObjId_even_inv, List.mem_singleton] at h2
              subst h2
              exact ⟨acc.length, by simp [acc']⟩
      have hseen' : ∀ sl', sl' ∈ sl :: seenSl ↔ ∃ (i : Nat), acc'[i]? = some (SyncAct.contrib (copyObjId (2 * sl')) 1, (0 : ℤ)) := by
        intro sl'
        constructor
        · intro hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨acc.length, by simp [acc']⟩
          · obtain ⟨i, hi⟩ := (hseen sl').mp hm
            have hilt : i < acc.length := by
              by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
            exact ⟨i, by rw [List.getElem?_append_left hilt]; exact hi⟩
        · rintro ⟨i, hi⟩
          by_cases hilt : i < acc.length
          · rw [List.getElem?_append_left hilt] at hi
            exact List.mem_cons_of_mem _ ((hseen sl').mpr ⟨i, hi⟩)
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
            cases hsub : i - acc.length with
            | zero =>
              rw [hsub] at hi; simp [copyObjId] at hi
              have : sl' = sl := by omega
              subst this; exact List.mem_cons_self ..
            | succ _ => rw [hsub] at hi; simp at hi
      have hdisj' : ∀ sl' ∈ issuedSlotsOfRaw tl, sl' ∉ sl :: seenSl := by
        intro sl' hsl' hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hnd_tl.2 hsl'
        · exact hdisj sl' (by simp [issuedSlotsOfRaw, copyObjId_even_inv, hsl']) hmem
      have hwt' : ∀ (j gr : Nat),
          tl[j]? = some (SyncAct.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) →
          gr ∈ sl :: seenSl ∨ ∃ i < j, tl[i]? = some (SyncAct.contrib (copyObjId (2 * gr)) 1, (0 : ℤ), false) := by
        intro j gr hj
        rcases hwt (j + 1) gr (by simpa using hj) with hm | ⟨i, hij, hi⟩
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
              SyncAct.contrib.injEq] at hi
            have : gr = sl := by have := hi.1.1; simp [copyObjId] at this; omega
            subst this; exact Or.inl (List.mem_cons_self ..)
          | succ i' => exact Or.inr ⟨i', by omega, by simpa using hi⟩
      have hres := ih acc' cnts R₀ (sl :: seenSl) hinv' (List.nodup_cons.mpr ⟨hsl_not_seen, hndSeen⟩)
        hseen' htl_shape hnd_tl.1 hdisj' hwt'
      refine ⟨hres.1, fun sl' => ?_⟩
      rw [hres.2 sl']
      simp [issuedSlotsOfRaw, copyObjId_even_inv, List.mem_cons, or_left_comm, or_assoc]
    · -- Case 3: `cpWait` (`isSym = false`)
      simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]
      have hcnt_hd : ((.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false) :: tl).count (.contrib (barObjId 0) 1, (0 : ℤ), true) =
          tl.count (.contrib (barObjId 0) 1, (0 : ℤ), true) := by
        simp [List.count_cons]
      rw [hcnt_hd]
      let acc' := acc ++ [(.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ))]
      have hgr_in_seen : gr ∈ seenSl := by
        rcases hwt 0 gr rfl with hm | ⟨i, hi, _⟩
        · exact hm
        · omega
      have hinv' : NumberedBarCpInv t R₀ acc' cnts := by
        refine ⟨hinv.cnts_bar, hinv.cnts_other, hinv.cnts_bar_some, hinv.cnts_bar_none, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hinv.shape x h1
          · simp only [List.mem_singleton] at h2; subst h2
            exact Or.inr (Or.inr ⟨gr, hgr_mod, rfl⟩)
        · intro i
          constructor
          · intro hi
            have hilt : i < acc.length := by
              by_contra hge
              rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
              cases hsub : i - acc.length <;> (rw [hsub] at hi; simp at hi)
            rw [List.getElem?_append_left hilt] at hi
            obtain ⟨r, hr, hlt1, ha1, ha2, hcnt⟩ := (hinv.bar_pair i).1 hi
            refine ⟨r, hr, by simp [acc']; omega,
              by rw [List.getElem?_append_left hilt]; exact ha1,
              by rw [List.getElem?_append_left hlt1]; exact ha2, ?_⟩
            rw [List.take_append_of_le_length (by omega)]; exact hcnt
          · intro hi
            have hilt : i < acc.length := by
              by_contra hge
              rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
              cases hsub : i - acc.length <;> (rw [hsub] at hi; simp at hi)
            rw [List.getElem?_append_left hilt] at hi
            obtain ⟨hi0, r, hr, ha1, ha2⟩ := (hinv.bar_pair i).2 hi
            exact ⟨hi0, r, hr,
              by rw [List.getElem?_append_left (by omega)]; exact ha1,
              by rw [List.getElem?_append_left hilt]; exact ha2⟩
        · intro r hr
          obtain ⟨i, hi1, ha1, ha2⟩ := hinv.bar_once r hr
          exact ⟨i, by simp [acc']; omega,
            by rw [List.getElem?_append_left (by omega)]; exact ha1,
            by rw [List.getElem?_append_left hi1]; exact ha2⟩
        · intro i j ri rj hi hj hlt
          have hilt : i < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
            cases hsub : i - acc.length <;> (rw [hsub] at hi; simp at hi)
          have hjlt : j < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hj
            cases hsub : j - acc.length <;> (rw [hsub] at hj; simp at hj)
          rw [List.getElem?_append_left hilt] at hi
          rw [List.getElem?_append_left hjlt] at hj
          exact hinv.bar_mono i j ri rj hi hj hlt
        · intro i j r hi hj
          have hilt : i < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
            cases hsub : i - acc.length <;> (rw [hsub] at hi; simp at hi)
          have hjlt : j < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hj
            cases hsub : j - acc.length <;> (rw [hsub] at hj; simp at hj)
          rw [List.getElem?_append_left hilt] at hi
          rw [List.getElem?_append_left hjlt] at hj
          exact hinv.bar_uniq i j r hi hj
        · intro i j sl hi hj
          have hilt : i < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
            cases hsub : i - acc.length <;> (rw [hsub] at hi; simp at hi)
          have hjlt : j < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hj
            cases hsub : j - acc.length <;> (rw [hsub] at hj; simp at hj)
          rw [List.getElem?_append_left hilt] at hi
          rw [List.getElem?_append_left hjlt] at hj
          exact hinv.cp_uniq i j sl hi hj
        · intro j gr' hj
          by_cases hjlt : j < acc.length
          · rw [List.getElem?_append_left hjlt] at hj
            obtain ⟨i, hij, hi⟩ := hinv.cp_wait_after j gr' hj
            exact ⟨i, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
            cases hsub : j - acc.length with
            | zero =>
              rw [hsub] at hj
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
                SyncAct.waitParity.injEq] at hj
              have hgrEq : gr = gr' := by have := hj.1.1; simp [copyObjId] at this; omega
              subst hgrEq
              obtain ⟨i, hi⟩ := (hseen gr).mp hgr_in_seen
              have hilt : i < acc.length := by
                by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
              exact ⟨i, by omega, by rw [List.getElem?_append_left hilt]; exact hi⟩
            | succ _ => rw [hsub] at hj; simp at hj
        · intro sl
          have h1 : (∃ (i : Nat), acc'[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) ↔
              (∃ (i : Nat), acc[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) := by
            constructor
            · rintro ⟨i, hi⟩
              have hilt : i < acc.length := by
                by_contra hge
                rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
                cases hsub : i - acc.length <;> (rw [hsub] at hi; simp at hi)
              rw [List.getElem?_append_left hilt] at hi; exact ⟨i, hi⟩
            · rintro ⟨i, hi⟩
              have hilt : i < acc.length := by
                by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
              exact ⟨i, by rw [List.getElem?_append_left hilt]; exact hi⟩
          rw [h1, hinv.cp_issued_iff]
          simp [acc', List.filterMap_append]
      have hseen' : ∀ sl, sl ∈ seenSl ↔ ∃ (i : Nat), acc'[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ)) := by
        intro sl; rw [hseen sl]
        constructor
        · rintro ⟨i, hi⟩
          have hilt : i < acc.length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          exact ⟨i, by rw [List.getElem?_append_left hilt]; exact hi⟩
        · rintro ⟨i, hi⟩
          have hilt : i < acc.length := by
            by_contra hge
            rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
            cases hsub : i - acc.length <;> (rw [hsub] at hi; simp at hi)
          rw [List.getElem?_append_left hilt] at hi; exact ⟨i, hi⟩
      have hwt' : ∀ (j gr' : Nat),
          tl[j]? = some (SyncAct.waitParity (copyObjId (2 * gr' + 1)) 0, (0 : ℤ), false) →
          gr' ∈ seenSl ∨ ∃ i < j, tl[i]? = some (SyncAct.contrib (copyObjId (2 * gr')) 1, (0 : ℤ), false) := by
        intro j gr' hj
        rcases hwt (j + 1) gr' (by simpa using hj) with hm | ⟨i, hij, hi⟩
        · exact Or.inl hm
        · cases i with
          | zero => simp at hi
          | succ i' => exact Or.inr ⟨i', by omega, by simpa using hi⟩
      have hres := ih acc' cnts R₀ seenSl hinv' hndSeen hseen' htl_shape
        (by simpa [issuedSlotsOfRaw] using hndRaw) (by simpa [issuedSlotsOfRaw] using hdisj) hwt'
      simpa [acc', issuedSlotsOfRaw] using hres

private theorem numberRawActs_barCp_inv {t : Nat} (ht : t < 1024)
    {raw : List (SyncAct × ℤ × Bool)} {copies : List (List (SyncAct × ℤ))}
    (hraw : RawBarCpInv t raw copies) :
    NumberedBarCpInv t (raw.count (.contrib (barObjId 0) 1, (0 : ℤ), true))
      (DlfSummary.numberRawActs raw).1 (DlfSummary.numberRawActs raw).2 ∧
    (∀ sl, (∃ (i : Nat), (DlfSummary.numberRawActs raw).1[i]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) ↔
      sl ∈ issuedSlotsOfRaw raw) := by
  have hempty : NumberedBarCpInv t 0 [] [] :=
    ⟨rfl, (fun _ _ => rfl), (fun h => by omega), (fun _ => rfl), (fun _ h => by cases h),
     (fun _ => ⟨(fun h => by simp at h), (fun h => by simp at h)⟩),
     (fun _ h => by omega), (fun _ _ _ _ h => by simp at h),
     (fun _ _ _ h => by simp at h), (fun _ _ _ h => by simp at h),
     (fun _ _ h => by simp at h), (fun _ => by simp)⟩
  have h := numberRawActs_foldl_barCp_inv ht raw [] [] 0 [] hempty List.nodup_nil
    (fun _ => by simp) hraw.shape hraw.slots_nodup (fun _ _ => by simp)
    (fun j gr hj => Or.inr (hraw.waits_after j gr hj))
  have hfoldEq :
      (raw.foldl (init := (([] : List (SyncAct × ℤ)), ([] : List (Nat × Nat)))) fun (acc, cnts) (act, fixedNum, isSym) =>
        if !isSym then (acc ++ [(act, fixedNum)], cnts)
        else match act with
          | .contrib o a =>
            let r := (cnts.lookup o).getD 0
            let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
            (acc ++ [(.contrib o a, (r : ℤ)), (.waitRound o, (r : ℤ))], cnts')
          | _ => (acc, cnts)) = DlfSummary.numberRawActs raw := rfl
  dsimp only at h
  rw [hfoldEq, Nat.zero_add] at h
  refine ⟨h.1, fun sl => ?_⟩
  simpa only [List.not_mem_nil, false_or] using h.2 sl

private theorem expectedCopiesOfRaw_mem_iff {raw : List (SyncAct × ℤ × Bool)}
    (hshape : ∀ x ∈ raw,
      x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
      (∃ sl, x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
      (∃ gr, x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false)))
    (cp : List (SyncAct × ℤ)) :
    cp ∈ expectedCopiesOfRaw raw ↔
      ∃ sl ∈ issuedSlotsOfRaw raw,
        cp = [(.waitParity (copyObjId (2 * sl)) 0, 0), (.contrib (copyObjId (2 * sl + 1)) 1, 0)] := by
  induction raw with
  | nil => simp [expectedCopiesOfRaw, issuedSlotsOfRaw]
  | cons hd tl ih =>
    have htl := ih (fun x hx => hshape x (List.mem_cons_of_mem _ hx))
    rcases hshape hd (List.mem_cons_self ..) with rfl | ⟨sl, rfl⟩ | ⟨gr, rfl⟩
    · simpa [expectedCopiesOfRaw, issuedSlotsOfRaw] using htl
    · simp only [expectedCopiesOfRaw, issuedSlotsOfRaw, copyObjId_even_add_five, copyObjId_even_inv,
        List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨sl, Or.inl rfl, rfl⟩
        · obtain ⟨sl', hsl', rfl⟩ := htl.mp h
          exact ⟨sl', Or.inr hsl', rfl⟩
      · rintro ⟨sl', rfl | hsl', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (htl.mpr ⟨sl', hsl', rfl⟩)
    · simpa [expectedCopiesOfRaw, issuedSlotsOfRaw] using htl

private theorem expectedCopiesOfRaw_nodup {raw : List (SyncAct × ℤ × Bool)}
    (hshape : ∀ x ∈ raw,
      x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
      (∃ sl, x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
      (∃ gr, x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false)))
    (hnd : (issuedSlotsOfRaw raw).Nodup) :
    (expectedCopiesOfRaw raw).Nodup := by
  induction raw with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    have htl_sh : ∀ x ∈ tl,
        x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
        (∃ sl, x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
        (∃ gr, x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false)) :=
      fun x hx => hshape x (List.mem_cons_of_mem _ hx)
    rcases hshape hd (List.mem_cons_self ..) with rfl | ⟨sl, rfl⟩ | ⟨gr, rfl⟩
    · exact ih htl_sh (by simpa [issuedSlotsOfRaw] using hnd)
    · simp only [issuedSlotsOfRaw, copyObjId_even_inv, List.nodup_cons] at hnd
      simp only [expectedCopiesOfRaw, copyObjId_even_add_five, List.nodup_cons]
      refine ⟨?_, ih htl_sh hnd.2⟩
      intro hmem
      obtain ⟨sl', hsl', heq⟩ := (expectedCopiesOfRaw_mem_iff htl_sh _).mp hmem
      have : sl = sl' := by
        injection heq with h1 _; injection h1 with h1' _; injection h1' with h1'' _
        simp [copyObjId] at h1''; omega
      subst this; exact hnd.1 hsl'
    · exact ih htl_sh (by simpa [issuedSlotsOfRaw] using hnd)

/-- **Master `DlfSummary` → `SyncModel.conditions_of_barSync_cpAsync` Bridge Theorem**:
Any `DlfSummary` passing `checkBarSyncCpAsync` satisfies all six `SyncModel` conditions
(`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`, `WellNumbered`) at every
valid CTA and launch, directly via `SyncModel.conditions_of_barSync_cpAsync` and
`SyncModel.noCircularWait_of_barSync_cpAsync`. -/
theorem DlfSummary.allCtasConditionsHold_of_barSyncCpAsync {S : DlfSummary}
    (hchk : S.checkBarSyncCpAsync = true)
    (ms : MemSpec 𝕜) (params : List Param) (binding : Binding)
    (Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop := fun _ _ _ => True) :
    S.AllCtasConditionsHold ms params binding Safe := by
  intro L M₀ sz s i cuts cid _ _ _ _ _ _ _
  dsimp only
  simp only [DlfSummary.checkBarSyncCpAsync, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdyn_cw, hext_f⟩, hew_f⟩, hntidPos⟩, hntidLe⟩, hobjEmp⟩, hdynT⟩, hcov⟩, hgrps⟩ := hchk
  have hobjNil : S.objects = [] := List.isEmpty_iff.mp hobjEmp
  cases hgs : S.groups with
  | nil =>
    have h0 := List.all_eq_true.mp hcov 0 (List.mem_range.mpr hntidPos)
    rw [hgs] at h0; simp at h0
  | cons g0 rest =>
    rw [hgs] at hgrps
    dsimp only at hgrps
    cases hsk0 : extractBar0Skel S.ntid g0.items with
    | none => rw [hsk0] at hgrps; cases hgrps
    | some skel0 =>
      rw [hsk0] at hgrps
      simp only [Bool.and_eq_true] at hgrps
      obtain ⟨hg0_ok, hrest_ok⟩ := hgrps
      have hg_all : ∀ g ∈ S.groups,
          (∃ sk, extractBar0Skel S.ntid g.items = some sk ∧ bar0SkelEq sk skel0 = true) ∧
          checkGroupCpAsyncGo (inferMaxCpItems g.items) S.ntid [] [] [] g.items = true := by
        intro g hg
        rw [hgs, List.mem_cons] at hg
        have hok : (match extractBar0Skel S.ntid g.items with
              | some skel => bar0SkelEq skel skel0
              | none => false) = true ∧
            checkGroupCpAsyncGo (inferMaxCpItems g.items) S.ntid [] [] [] g.items = true := by
          rcases hg with rfl | hg
          · rw [hsk0]; exact hg0_ok
          · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrest_ok g hg)
        cases hsk : extractBar0Skel S.ntid g.items with
        | none => rw [hsk] at hok; cases hok.1
        | some sk => rw [hsk] at hok; exact ⟨⟨sk, rfl, hok.1⟩, hok.2⟩
      -- Per-CTA-thread invariant for all `t < S.ntid`
      let R : Nat := evalBar0SkelCount cuts L cid M₀ 0 [] skel0
      have hsk0_uni := (extractBar0Skel_count cuts L cid M₀ 0 S.ntid [] hsk0).1
      have hperT : ∀ t < S.ntid,
          let ev := DlfSummary.evalCtaThread S L cid M₀ cuts t
          NumberedBarCpInv t R ev.1.1 ev.1.2 ∧
          ev.2.Nodup ∧
          (∀ cp ∈ ev.2, ∃ sl, sl % 1024 = t ∧
            cp = [(.waitParity (copyObjId (2 * sl)) 0, 0), (.contrib (copyObjId (2 * sl + 1)) 1, 0)] ∧
            ∃ (idx : Nat), ev.1.1[idx]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) ∧
          (∀ sl, (∃ (idx : Nat), ev.1.1[idx]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ))) →
            [(.waitParity (copyObjId (2 * sl)) 0, 0), (.contrib (copyObjId (2 * sl + 1)) 1, 0)] ∈ ev.2) := by
        intro t ht
        have hsome := List.all_eq_true.mp hcov t (List.mem_range.mpr ht)
        obtain ⟨gt, hfind⟩ := Option.isSome_iff_exists.mp hsome
        have hgt_mem : gt ∈ S.groups := List.mem_of_find?_eq_some hfind
        obtain ⟨⟨sk, hsk, hskEq⟩, hcpChk⟩ := hg_all gt hgt_mem
        have ht1024 : t < 1024 := by omega
        obtain ⟨hsh, hcp, hnd, _, hwt⟩ := checkGroupCpAsyncGo_raw_inv cuts L cid M₀ ht1024 (pfxRaw := []) hcpChk
          (fun _ h => by cases h) (fun _ _ h _ => by cases h) (fun _ _ _ h => by cases h)
        have hraw : RawBarCpInv t (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] gt.items).1
            (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] gt.items).2 :=
          ⟨hsh, hcp, hnd, fun j gr hj => (hwt j gr hj).resolve_left (by simp)⟩
        obtain ⟨hnumInv, hslIff⟩ := numberRawActs_barCp_inv ht1024 hraw
        obtain ⟨hsk_uni, hsk_cnt⟩ := extractBar0Skel_count cuts L cid M₀ t S.ntid [] hsk
        have hR_eq : (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] gt.items).1.count
            (.contrib (barObjId 0) 1, (0 : ℤ), true) = R := by
          rw [hsk_cnt]
          exact evalBar0SkelCount_uniform cuts L cid M₀ t 0 [] hskEq hsk_uni
        rw [hR_eq] at hnumInv
        have hsh_s : ∀ x ∈ (DlfSummary.evalItems (cutThreadEnv cuts L cid t) M₀ [] gt.items).1,
            x = (.contrib (barObjId 0) 1, (0 : ℤ), true) ∨
            (∃ sl, x = (.contrib (copyObjId (2 * sl)) 1, (0 : ℤ), false)) ∨
            (∃ gr, x = (.waitParity (copyObjId (2 * gr + 1)) 0, (0 : ℤ), false)) := by
          intro x hx
          rcases hsh x hx with h1 | ⟨sl, _, h2⟩ | ⟨gr, _, h3⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨sl, h2⟩)
          · exact Or.inr (Or.inr ⟨gr, h3⟩)
        dsimp only [DlfSummary.evalCtaThread]
        rw [hdyn_cw, hext_f, hew_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfind]
        refine ⟨hnumInv, hcp ▸ expectedCopiesOfRaw_nodup hsh_s hnd, ?_, ?_⟩
        · intro cp hcp_m
          rw [hcp] at hcp_m
          obtain ⟨sl, hsl_m, rfl⟩ := (expectedCopiesOfRaw_mem_iff hsh_s cp).mp hcp_m
          obtain ⟨idx, hidx⟩ := (hslIff sl).mpr hsl_m
          have hsl_mod : sl % 1024 = t := by
            rcases hnumInv.shape _ (List.mem_of_getElem? hidx) with ⟨_, _, h1 | h2⟩ | ⟨sl', hmod, h2⟩ | ⟨_, _, h2⟩
            · injection h1 with h1' _; simp [barObjId, copyObjId] at h1'
            · cases h2
            · injection h2 with h2' _; simp [copyObjId] at h2'; have : sl = sl' := by omega
              rw [this]; exact hmod
            · cases h2
          exact ⟨sl, hsl_mod, rfl, idx, hidx⟩
        · intro sl hsl_ex
          rw [hcp]
          exact (expectedCopiesOfRaw_mem_iff hsh_s _).mpr ⟨sl, (hslIff sl).mp hsl_ex, rfl⟩
      -- Unpack `M`, `P`, `ths`
      let T := S.numSyncThreads L cid M₀ cuts
      let ths := S.allEvaluatedThreads L cid M₀ cuts
      let M := S.syncModel L cid M₀ cuts
      let P := S.syncPlan L cid M₀ cuts
      change M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧ M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P
      have hths_cta : ∀ (t : Fin T), t.1 < S.ntid →
          ths[t.1]'t.2 = (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1 := by
        intro t ht
        have hlen : ((List.range S.ntid).map (fun u => (DlfSummary.evalCtaThread S L cid M₀ cuts u).1.1)).length = S.ntid := by
          simp
        have hget : ths[t.1]? = some (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1 := by
          simp only [ths, DlfSummary.allEvaluatedThreads, List.getElem?_toArray]
          rw [List.getElem?_append_left (by simp [ht])]
          simp [ht]
        rw [Array.getElem?_eq_getElem t.2] at hget
        exact Option.some.inj hget
      have hN_le : S.ntid ≤ T := by
        show S.ntid ≤ (S.allEvaluatedThreads L cid M₀ cuts).size
        simp [DlfSummary.allEvaluatedThreads]
      have hths_copy : ∀ (c : Fin T), S.ntid ≤ c.1 →
          ∃ (t : Nat) (ht : t < S.ntid) (sl : Nat),
            sl % 1024 = t ∧
            ths[c.1]'c.2 = [(.waitParity (copyObjId (2 * sl)) 0, 0), (.contrib (copyObjId (2 * sl + 1)) 1, 0)] ∧
            ∃ (idx : Nat), (DlfSummary.evalCtaThread S L cid M₀ cuts t).1.1[idx]? = some (SyncAct.contrib (copyObjId (2 * sl)) 1, (0 : ℤ)) := by
        intro c hc
        have hmem_flat : ths[c.1]'c.2 ∈ ((List.range S.ntid).map (DlfSummary.evalCtaThread S L cid M₀ cuts)).flatMap (·.2) := by
          have hget : ths[c.1]? = some (ths[c.1]'c.2) := Array.getElem?_eq_getElem c.2
          simp only [ths, DlfSummary.allEvaluatedThreads, List.getElem?_toArray] at hget
          have hlen1 : (((List.range S.ntid).map (DlfSummary.evalCtaThread S L cid M₀ cuts)).map (·.1.1)).length = S.ntid := by simp
          rw [List.getElem?_append_right (by omega)] at hget
          exact List.mem_of_getElem? hget
        obtain ⟨ev, hev_m, hcp_m⟩ := List.mem_flatMap.mp hmem_flat
        obtain ⟨t, ht_r, rfl⟩ := List.mem_map.mp hev_m
        have ht : t < S.ntid := List.mem_range.mp ht_r
        obtain ⟨sl, hmod, hcp_eq, idx, hidx⟩ := (hperT t ht).2.2.1 _ hcp_m
        exact ⟨t, ht, sl, hmod, hcp_eq, idx, hidx⟩
      -- Helper: copy threads are pairwise distinct in `ths[S.ntid .. T-1]`
      have hcopy_inj : ∀ (c₁ c₂ : Fin T), S.ntid ≤ c₁.1 → S.ntid ≤ c₂.1 →
          ths[c₁.1]'c₁.2 = ths[c₂.1]'c₂.2 → c₁ = c₂ := by
        intro c₁ c₂ hc₁ hc₂ heq
        -- All copy lists across distinct `t < S.ntid` are disjoint (by `sl % 1024 = t`) and each `t`'s list is `Nodup`!
        have hflat_nd : (((List.range S.ntid).map (DlfSummary.evalCtaThread S L cid M₀ cuts)).flatMap (·.2)).Nodup := by
          rw [List.flatMap_map]
          have hgo : ∀ (ts : List Nat), ts.Nodup → (∀ t ∈ ts, t < S.ntid) →
              (ts.flatMap (fun t => (DlfSummary.evalCtaThread S L cid M₀ cuts t).2)).Nodup := by
            intro ts
            induction ts with
            | nil => intro _ _; exact List.nodup_nil
            | cons t ts' iht =>
              intro hnd hlt
              rw [List.nodup_cons] at hnd
              have ht := hlt t (List.mem_cons_self ..)
              rw [List.flatMap_cons, List.nodup_append]
              refine ⟨(hperT t ht).2.1, iht hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)), ?_⟩
              intro cp1 h1 cp2 h2 hcpEq
              subst hcpEq
              obtain ⟨u, hu_m, hcp_u⟩ := List.mem_flatMap.mp h2
              have hu := hlt u (List.mem_cons_of_mem _ hu_m)
              obtain ⟨sl1, hm1, heq1, _⟩ := (hperT t ht).2.2.1 cp1 h1
              obtain ⟨sl2, hm2, heq2, _⟩ := (hperT u hu).2.2.1 cp1 hcp_u
              rw [heq1] at heq2
              injection heq2 with ha _; injection ha with ha' _; injection ha' with ha'' _
              have hsl : sl1 = sl2 := by simp [copyObjId] at ha''; omega
              have htu : t = u := by omega
              subst htu; exact hnd.1 hu_m
          exact hgo (List.range S.ntid) List.nodup_range (fun u hu => List.mem_range.mp hu)
        have hget1 : ths[c₁.1]? = some (ths[c₁.1]'c₁.2) := Array.getElem?_eq_getElem c₁.2
        have hget2 : ths[c₂.1]? = some (ths[c₂.1]'c₂.2) := Array.getElem?_eq_getElem c₂.2
        simp only [ths, DlfSummary.allEvaluatedThreads, List.getElem?_toArray] at hget1 hget2
        have hlen1 : (((List.range S.ntid).map (DlfSummary.evalCtaThread S L cid M₀ cuts)).map (·.1.1)).length = S.ntid := by simp
        rw [List.getElem?_append_right (by omega), hlen1] at hget1 hget2
        let flat := ((List.range S.ntid).map (DlfSummary.evalCtaThread S L cid M₀ cuts)).flatMap (·.2)
        have hi1 : c₁.1 - S.ntid < flat.length := (List.getElem?_eq_some_iff.mp hget1).1
        have hi2 : c₂.1 - S.ntid < flat.length := (List.getElem?_eq_some_iff.mp hget2).1
        have heq_flat : flat[c₁.1 - S.ntid]'hi1 = flat[c₂.1 - S.ntid]'hi2 := by
          have h1 : flat[c₁.1 - S.ntid]? = some (flat[c₁.1 - S.ntid]'hi1) := List.getElem?_eq_getElem hi1
          have h2 : flat[c₂.1 - S.ntid]? = some (flat[c₂.1 - S.ntid]'hi2) := List.getElem?_eq_getElem hi2
          change flat[c₁.1 - S.ntid]? = some (ths[c₁.1]'c₁.2) at hget1
          change flat[c₂.1 - S.ntid]? = some (ths[c₂.1]'c₂.2) at hget2
          rw [hget1] at h1; rw [hget2] at h2
          have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
          rw [← e1, ← e2, heq]
        have hidx_fin : (⟨c₁.1 - S.ntid, hi1⟩ : Fin flat.length) = ⟨c₂.1 - S.ntid, hi2⟩ :=
          (List.nodup_iff_injective_getElem.mp hflat_nd) heq_flat
        have hidx_eq : c₁.1 - S.ntid = c₂.1 - S.ntid := Fin.val_eq_of_eq hidx_fin
        exact Fin.ext (by omega)
      -- Helper: extract `M.act` and `P.num` from `ths`
      have hact_eq : ∀ (t : Fin T) (idx : Nat),
          M.act t idx = ((ths[t.1]'t.2)[idx]?).map (·.1) := by
        intro t idx; simp [M, DlfSummary.syncModel, SyncModel.act, ths]
      have hnum_eq : ∀ (t : Fin T) (idx : Nat),
          P.num (t, idx) = (((ths[t.1]'t.2)[idx]?).map (·.2)).getD 0 := by
        intro t idx; rfl
      -- Establish `NoCircularWait` via `SyncModel.noCircularWait_of_barSync_cpAsync`
      have hOrder : M.NoCircularWait P := by
        refine SyncModel.noCircularWait_of_barSync_cpAsync (barObj := barObjId 0) (N := S.ntid) hN_le ?_ ?_ ?_ ?_ ?_
        · -- hcta_copy
          intro c hc
          obtain ⟨tNat, ht, sl, hmod, hcp_eq, i_iss, hidx⟩ := hths_copy c hc
          let tFin : Fin T := ⟨tNat, lt_of_lt_of_le ht hN_le⟩
          have hinvT := (hperT tNat ht).1
          have hctaT := hths_cta tFin ht
          have hlt_iss : i_iss < (M.prog tFin).length := by
            have h1 : i_iss < (DlfSummary.evalCtaThread S L cid M₀ cuts tNat).1.1.length := by
              by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx; cases hidx
            simpa [M, DlfSummary.syncModel, ths, hctaT] using h1
          refine ⟨tFin, i_iss, copyObjId (2 * sl), copyObjId (2 * sl + 1), ht, hlt_iss, ?_, ?_, ?_, ?_⟩
          · simp [M, DlfSummary.syncModel, ths, hcp_eq]
          · rw [hact_eq, hctaT, hidx]; rfl
          · -- unique contributor of `copyObjId (2 * sl)` is `(tFin, i_iss)`
            intro e he
            rcases e with ⟨te, ie⟩
            unfold SyncModel.contribObj? SyncModel.actAt at he
            rw [hact_eq] at he
            by_cases hte : te.1 < S.ntid
            · rw [hths_cta te hte] at he
              cases hget : (DlfSummary.evalCtaThread S L cid M₀ cuts te.1).1.1[ie]? with
              | none => rw [hget] at he; simp at he
              | some pair =>
                rw [hget] at he
                rcases (hperT te.1 hte).1.shape pair (List.mem_of_getElem? hget) with
                  ⟨_, _, rfl | rfl⟩ | ⟨sl', hmod', rfl⟩ | ⟨_, _, rfl⟩
                · simp [barObjId, copyObjId] at he
                · simp at he
                · simp only [Option.map_some, Option.some.injEq] at he
                  have hslEq : sl' = sl := by simp [copyObjId] at he; omega
                  subst hslEq
                  have hteEq : te = tFin := Fin.ext (by dsimp [tFin]; omega)
                  subst hteEq
                  have hieEq : ie = i_iss := hinvT.cp_uniq ie i_iss sl' hget hidx
                  subst hieEq; rfl
                · simp at he
            · obtain ⟨_, _, sl', _, hcp', _⟩ := hths_copy te (Nat.le_of_not_lt hte)
              rw [hcp'] at he
              cases ie with
              | zero => simp at he
              | succ k =>
                cases k with
                | zero => simp [copyObjId] at he; omega
                | succ _ => simp at he
          · -- any waiter of `copyObjId (2 * sl + 1)` is in `tFin` strictly after `i_iss`
            intro e he
            rcases e with ⟨te, ie⟩
            unfold SyncModel.waitObj? SyncModel.actAt at he
            rw [hact_eq] at he
            by_cases hte : te.1 < S.ntid
            · rw [hths_cta te hte] at he
              cases hget : (DlfSummary.evalCtaThread S L cid M₀ cuts te.1).1.1[ie]? with
              | none => rw [hget] at he; simp at he
              | some pair =>
                rw [hget] at he
                rcases (hperT te.1 hte).1.shape pair (List.mem_of_getElem? hget) with
                  ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ | ⟨gr', hmod', rfl⟩
                · simp at he
                · simp [barObjId, copyObjId] at he
                · simp at he
                · simp only [Option.map_some, Option.some.injEq] at he
                  have hgrEq : gr' = sl := by simp [copyObjId] at he; omega
                  subst hgrEq
                  have hteEq : te = tFin := Fin.ext (by dsimp [tFin]; omega)
                  subst hteEq
                  obtain ⟨i0, hi0lt, hi0⟩ := hinvT.cp_wait_after ie gr' hget
                  have hi0eq : i0 = i_iss := hinvT.cp_uniq i0 i_iss gr' hi0 hidx
                  subst hi0eq
                  exact ⟨rfl, hi0lt⟩
            · obtain ⟨_, _, sl', _, hcp', _⟩ := hths_copy te (Nat.le_of_not_lt hte)
              rw [hcp'] at he
              cases ie with
              | zero => simp [copyObjId] at he; omega
              | succ k => cases k <;> simp at he
        · -- hcta_acts
          intro t idx ht a ha
          rw [hact_eq, hths_cta t ht] at ha
          cases hget : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? with
          | none => rw [hget] at ha; simp at ha
          | some pair =>
            rw [hget] at ha
            injection ha with ha'; subst ha'
            rcases (hperT t.1 ht).1.shape pair (List.mem_of_getElem? hget) with
              ⟨_, _, rfl | rfl⟩ | ⟨sl, _, rfl⟩ | ⟨gr, _, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · right; right; left
              refine ⟨copyObjId (2 * sl), rfl, ?_⟩
              intro w hw
              by_contra hlt
              have hwt : w.1.1 < S.ntid := Nat.lt_of_not_le hlt
              unfold SyncModel.waitObj? SyncModel.actAt at hw
              rw [hact_eq, hths_cta w.1 hwt] at hw
              cases hgw : (DlfSummary.evalCtaThread S L cid M₀ cuts w.1.1).1.1[w.2]? with
              | none => rw [hgw] at hw; simp at hw
              | some pw =>
                rw [hgw] at hw
                rcases (hperT w.1.1 hwt).1.shape pw (List.mem_of_getElem? hgw) with
                  ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ | ⟨gr', _, rfl⟩
                · simp at hw
                · simp [barObjId, copyObjId] at hw
                · simp at hw
                · simp [copyObjId] at hw; omega
            · right; right; right
              refine ⟨copyObjId (2 * gr + 1), rfl, ?_⟩
              intro c hc
              by_contra hlt
              have hct : c.1.1 < S.ntid := Nat.lt_of_not_le hlt
              unfold SyncModel.contribObj? SyncModel.actAt at hc
              rw [hact_eq, hths_cta c.1 hct] at hc
              cases hgc : (DlfSummary.evalCtaThread S L cid M₀ cuts c.1.1).1.1[c.2]? with
              | none => rw [hgc] at hc; simp at hc
              | some pc =>
                rw [hgc] at hc
                rcases (hperT c.1.1 hct).1.shape pc (List.mem_of_getElem? hgc) with
                  ⟨_, _, rfl | rfl⟩ | ⟨sl', _, rfl⟩ | ⟨_, _, rfl⟩
                · simp [barObjId, copyObjId] at hc
                · simp at hc
                · simp [copyObjId] at hc; omega
                · simp at hc
        · -- hbar_pair
          intro t idx ht
          have hctaT := hths_cta t ht
          have hinvT := (hperT t.1 ht).1
          constructor
          · intro hc
            rw [hact_eq, hctaT] at hc
            cases hget : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? with
            | none => rw [hget] at hc; simp at hc
            | some pair =>
              rw [hget] at hc
              injection hc with ha
              have hpair_eq : pair = (.contrib (barObjId 0) 1, pair.2) := Prod.ext ha rfl
              rw [hpair_eq] at hget
              have harg : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? =
                  some (SyncAct.contrib (barObjId 0) 1, ((DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]?.map (·.2)).getD (0 : ℤ)) := by
                simp [hget]
              obtain ⟨r, _, hlt1, ha1, ha2, _⟩ := (hinvT.bar_pair idx).1 harg
              refine ⟨by simp [M, DlfSummary.syncModel, ths, hctaT, hlt1],
                by rw [hact_eq, hctaT, ha2]; rfl,
                by rw [hnum_eq, hnum_eq, hctaT, ha1, ha2]; rfl⟩
          · intro hw
            rw [hact_eq, hctaT] at hw
            cases hget : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? with
            | none => rw [hget] at hw; simp at hw
            | some pair =>
              rw [hget] at hw
              injection hw with ha
              have hpair_eq : pair = (.waitRound (barObjId 0), pair.2) := Prod.ext ha rfl
              rw [hpair_eq] at hget
              have harg : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? =
                  some (SyncAct.waitRound (barObjId 0), ((DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]?.map (·.2)).getD (0 : ℤ)) := by
                simp [hget]
              obtain ⟨hi0, r, _, ha1, ha2⟩ := (hinvT.bar_pair idx).2 harg
              exact ⟨hi0, by rw [hact_eq, hctaT, ha1]; rfl,
                by rw [hnum_eq, hnum_eq, hctaT, ha1, ha2]; rfl⟩
        · -- hbar_round
          intro t idx ht hc
          have hctaT := hths_cta t ht
          have hinvT := (hperT t.1 ht).1
          rw [hact_eq, hctaT] at hc
          cases hget : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? with
          | none => rw [hget] at hc; simp at hc
          | some pair =>
            rw [hget] at hc
            injection hc with ha
            have hpair_eq : pair = (.contrib (barObjId 0) 1, pair.2) := Prod.ext ha rfl
            rw [hpair_eq] at hget
            have harg : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? =
                some (SyncAct.contrib (barObjId 0) 1, ((DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]?.map (·.2)).getD (0 : ℤ)) := by
              simp [hget]
            obtain ⟨r, _, _, ha1, _, hcnt⟩ := (hinvT.bar_pair idx).1 harg
            rw [hnum_eq, hctaT, ha1]
            simp only [Option.map_some, Option.getD_some, M, DlfSummary.syncModel, ths, hctaT, ← List.map_take, hcnt]
        · -- hbar_no_copy
          intro c idx hc
          obtain ⟨_, _, sl, _, hcp_eq, _⟩ := hths_copy c hc
          constructor
          · intro h
            unfold SyncModel.contribObj? SyncModel.actAt at h
            rw [hact_eq, hcp_eq] at h
            cases idx with
            | zero => simp [barObjId, copyObjId] at h
            | succ k => cases k <;> simp [barObjId, copyObjId] at h
          · intro h
            unfold SyncModel.waitObj? SyncModel.actAt at h
            rw [hact_eq, hcp_eq] at h
            cases idx with
            | zero => simp [barObjId, copyObjId] at h
            | succ k => cases k <;> simp [barObjId, copyObjId] at h
      -- Helper: `hasContribTo ths o = true ↔ ∃ e, M.contribObj? e = some o`
      have hhas_iff : ∀ o, DlfSummary.hasContribTo ths o = true ↔ ∃ e, M.contribObj? e = some o := by
        intro o
        unfold DlfSummary.hasContribTo
        rw [← Array.any_toList, List.any_eq_true]
        constructor
        · rintro ⟨row, hrow_m, hli⟩
          obtain ⟨ti, hti, hrow_eq⟩ := List.mem_iff_getElem.mp hrow_m
          have hti' : ti < T := by simpa [T, DlfSummary.numSyncThreads, ths] using hti
          obtain ⟨p, hp_m, hpm⟩ := List.any_eq_true.mp hli
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_m
          refine ⟨(⟨ti, hti'⟩, idx), ?_⟩
          unfold SyncModel.contribObj? SyncModel.actAt
          rw [hact_eq]
          dsimp only
          have hrow_arr : ths[ti]'hti' = row := by
            rw [← Array.getElem_toList (h := hti')]
            exact hrow_eq
          rw [hrow_arr, List.getElem?_eq_getElem hidx_lt, hidx_eq]
          rcases p with ⟨act, n⟩
          cases act <;> simp at hpm ⊢
          exact hpm
        · rintro ⟨⟨⟨ti, hti⟩, idx⟩, hc⟩
          unfold SyncModel.contribObj? SyncModel.actAt at hc
          rw [hact_eq] at hc
          dsimp only at hc
          cases hget : (ths[ti]'hti)[idx]? with
          | none => rw [hget] at hc; simp at hc
          | some p =>
            rw [hget] at hc
            have hmem_row : ths[ti]'hti ∈ ths.toList := Array.getElem_mem_toList hti
            refine ⟨ths[ti]'hti, hmem_row, List.any_eq_true.mpr ⟨p, List.mem_of_getElem? hget, ?_⟩⟩
            rcases p with ⟨act, n⟩
            cases act <;> simp at hc ⊢
            exact hc
      -- Establish all six conditions via `SyncModel.conditions_of_barSync_cpAsync`
      have hinv0 := (hperT 0 hntidPos).1
      refine SyncModel.conditions_of_barSync_cpAsync (barObj := barObjId 0) (N := S.ntid) (R := R)
        hN_le hntidPos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hOrder
      · -- hneedPos
        intro o J
        show 0 < (S.syncModel L cid M₀ cuts).need o J
        unfold DlfSummary.syncModel
        dsimp only
        rw [hdyn_cw]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases (DlfSummary.evalCtaThread S L cid M₀ cuts 0).1.2.lookup o with
        | some c => dsimp only; split_ifs <;> omega
        | none =>
          rw [hobjNil]; dsimp only [List.find?]
          split_ifs <;> omega
      · -- hbar_ph
        show P.phases (barObjId 0) = R
        unfold P DlfSummary.syncPlan; dsimp only
        rw [hdyn_cw]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hR0 : R = 0
        · rw [hinv0.cnts_bar_none hR0, hobjNil]; simp [barObjId, hR0]
        · rw [hinv0.cnts_bar_some (by omega)]
      · -- hbar_need
        intro J hJR
        show M.need (barObjId 0) J = S.ntid
        unfold M DlfSummary.syncModel; dsimp only
        rw [hdyn_cw]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hinv0.cnts_bar_some (by omega)]
        have hpos : R > 0 := by omega
        simp [hpos]; omega
      · -- hbar_pos
        intro t ht r hr
        have hctaT := hths_cta t ht
        obtain ⟨idx, hi1, ha1, ha2⟩ := (hperT t.1 ht).1.bar_once r hr
        exact ⟨idx, by simp [M, DlfSummary.syncModel, ths, hctaT, hi1],
          by rw [hact_eq, hctaT, ha1]; rfl, by rw [hnum_eq, hctaT, ha1]; rfl,
          by rw [hact_eq, hctaT, ha2]; rfl, by rw [hnum_eq, hctaT, ha2]; rfl⟩
      · -- hbar_mono
        intro t i1 i2 hw hc hlt
        have ht : t.1 < S.ntid := by
          by_contra hge
          obtain ⟨_, _, _, _, hcp_eq, _⟩ := hths_copy t (Nat.le_of_not_lt hge)
          rw [hact_eq, hcp_eq] at hw
          cases i1 with
          | zero => simp at hw
          | succ k => cases k <;> simp at hw
        have hctaT := hths_cta t ht
        rw [hact_eq, hctaT] at hw hc
        rw [hnum_eq, hnum_eq, hctaT] at hlt
        cases h1 : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[i1]? with
        | none => rw [h1] at hw; simp at hw
        | some p1 =>
          cases h2 : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[i2]? with
          | none => rw [h2] at hc; simp at hc
          | some p2 =>
            rw [h1] at hw hlt; rw [h2] at hc hlt
            injection hw with hw'; injection hc with hc'
            have hp1 : p1 = (.waitRound (barObjId 0), p1.2) := Prod.ext hw' rfl
            have hp2 : p2 = (.contrib (barObjId 0) 1, p2.2) := Prod.ext hc' rfl
            rw [hp1] at h1; rw [hp2] at h2
            exact (hperT t.1 ht).1.bar_mono i1 i2 p1.2 p2.2 h1 h2 hlt
      · -- hbar_only_cta
        intro t idx hc
        unfold SyncModel.contribObj? SyncModel.actAt at hc
        rw [hact_eq] at hc
        have ht : t.1 < S.ntid := by
          by_contra hge
          obtain ⟨_, _, sl, _, hcp_eq, _⟩ := hths_copy t (Nat.le_of_not_lt hge)
          rw [hcp_eq] at hc
          cases idx with
          | zero => simp at hc
          | succ k => cases k with | zero => simp [barObjId, copyObjId] at hc | succ _ => simp at hc
        have hctaT := hths_cta t ht
        rw [hctaT] at hc
        cases hget : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? with
        | none => rw [hget] at hc; simp at hc
        | some p =>
          rw [hget] at hc
          rcases (hperT t.1 ht).1.shape p (List.mem_of_getElem? hget) with
            ⟨r, hr, rfl | rfl⟩ | ⟨sl, _, rfl⟩ | ⟨_, _, rfl⟩
          · exact ⟨ht, by rw [hact_eq, hctaT, hget]; rfl, by rw [hnum_eq, hctaT, hget]; simp,
              by rw [hnum_eq, hctaT, hget]; simp; omega⟩
          · simp at hc
          · simp [barObjId, copyObjId] at hc
          · simp at hc
      · -- hbar_uniq
        intro t i1 i2 hc1 hc2 hnum
        have ht : t.1 < S.ntid := by
          by_contra hge
          obtain ⟨_, _, _, _, hcp_eq, _⟩ := hths_copy t (Nat.le_of_not_lt hge)
          unfold SyncModel.contribObj? SyncModel.actAt at hc1
          rw [hact_eq, hcp_eq] at hc1
          cases i1 with
          | zero => simp at hc1
          | succ k => cases k with | zero => simp [barObjId, copyObjId] at hc1 | succ _ => simp at hc1
        have hctaT := hths_cta t ht
        unfold SyncModel.contribObj? SyncModel.actAt at hc1 hc2
        rw [hact_eq, hctaT] at hc1 hc2
        rw [hnum_eq, hnum_eq, hctaT] at hnum
        cases h1 : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[i1]? with
        | none => rw [h1] at hc1; simp at hc1
        | some p1 =>
          cases h2 : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[i2]? with
          | none => rw [h2] at hc2; simp at hc2
          | some p2 =>
            rw [h1] at hc1 hnum; rw [h2] at hc2 hnum
            rcases (hperT t.1 ht).1.shape p1 (List.mem_of_getElem? h1) with
              ⟨r1, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              try (simp [barObjId, copyObjId] at hc1; try omega)
            rcases (hperT t.1 ht).1.shape p2 (List.mem_of_getElem? h2) with
              ⟨r2, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              try (simp [barObjId, copyObjId] at hc2; try omega)
            simp only [Option.map_some, Option.getD_some] at hnum
            rw [hnum] at h1
            exact (hperT t.1 ht).1.bar_uniq i1 i2 (r2 : ℤ) h1 h2
      · -- hbar_wait
        intro t idx hw
        unfold SyncModel.waitObj? SyncModel.actAt at hw
        rw [hact_eq] at hw
        have ht : t.1 < S.ntid := by
          by_contra hge
          obtain ⟨_, _, _, _, hcp_eq, _⟩ := hths_copy t (Nat.le_of_not_lt hge)
          rw [hcp_eq] at hw
          cases idx with
          | zero => simp [barObjId, copyObjId] at hw
          | succ k => cases k <;> simp at hw
        have hctaT := hths_cta t ht
        rw [hctaT] at hw
        cases hget : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? with
        | none => rw [hget] at hw; simp at hw
        | some p =>
          rw [hget] at hw
          rcases (hperT t.1 ht).1.shape p (List.mem_of_getElem? hget) with
            ⟨r, hr, rfl | rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · simp at hw
          · have harg : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? =
                some (SyncAct.waitRound (barObjId 0), ((DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]?.map (·.2)).getD (0 : ℤ)) := by
              simpa [hget]
            obtain ⟨hi0, r', hr', ha1, ha2⟩ := ((hperT t.1 ht).1.bar_pair idx).2 harg
            exact ⟨ht, hi0, by rw [hact_eq, hctaT, ha2]; rfl, by rw [hact_eq, hctaT, ha1]; rfl,
              by rw [hnum_eq, hnum_eq, hctaT, ha1, ha2]; rfl,
              by rw [hnum_eq, hctaT, ha2]; simp; omega⟩
          · simp at hw
          · simp [barObjId, copyObjId] at hw
      · -- hsingle: every object `o ≠ barObjId 0` is either unused or single-shot `copyObjId`
        intro o ho
        by_cases hhas : DlfSummary.hasContribTo ths o = true
        · right
          obtain ⟨e0, he0⟩ := (hhas_iff o).mp hhas
          -- Determine `o = copyObjId (2 * sl)` (from CTA) or `copyObjId (2 * sl + 1)` (from copy thread)
          have ho_info : o % 5 = 2 ∧
              (∀ e, M.contribObj? e = some o → e = e0 ∧ M.amount e = 1 ∧ P.num e = 0) ∧
              (∀ t idx, M.waitObj? (t, idx) = some o → M.act t idx = some (SyncAct.waitParity o 0) ∧ P.num (t, idx) = 0) := by
            -- Classify `e0`
            have he0_un : M.contribObj? e0 = some o := he0
            unfold SyncModel.contribObj? SyncModel.actAt at he0_un
            rw [hact_eq] at he0_un
            by_cases he0_cta : e0.1.1 < S.ntid
            · rw [hths_cta e0.1 he0_cta] at he0_un
              cases hget0 : (DlfSummary.evalCtaThread S L cid M₀ cuts e0.1.1).1.1[e0.2]? with
              | none => rw [hget0] at he0_un; simp at he0_un
              | some p0 =>
                rw [hget0] at he0_un
                rcases (hperT e0.1.1 he0_cta).1.shape p0 (List.mem_of_getElem? hget0) with
                  ⟨_, _, rfl | rfl⟩ | ⟨sl, hmod, rfl⟩ | ⟨_, _, rfl⟩
                · simp at he0_un; exact absurd he0_un.symm ho
                · simp at he0_un
                · simp only [Option.map_some, Option.some.injEq] at he0_un
                  subst he0_un
                  refine ⟨by simp [copyObjId], ?_, ?_⟩
                  · intro e he
                    unfold SyncModel.contribObj? SyncModel.actAt at he
                    rw [hact_eq] at he
                    by_cases hte : e.1.1 < S.ntid
                    · rw [hths_cta e.1 hte] at he
                      cases hge : (DlfSummary.evalCtaThread S L cid M₀ cuts e.1.1).1.1[e.2]? with
                      | none => rw [hge] at he; simp at he
                      | some pe =>
                        rw [hge] at he
                        rcases (hperT e.1.1 hte).1.shape pe (List.mem_of_getElem? hge) with
                          ⟨_, _, rfl | rfl⟩ | ⟨sl', hmod', rfl⟩ | ⟨_, _, rfl⟩
                        · simp [barObjId, copyObjId] at he
                        · simp at he
                        · simp only [Option.map_some, Option.some.injEq] at he
                          have hsl' : sl' = sl := by simp [copyObjId] at he; omega
                          subst hsl'
                          have htEq : e.1 = e0.1 := Fin.ext (by omega)
                          have hiEq : e.2 = e0.2 := (hperT e0.1.1 he0_cta).1.cp_uniq e.2 e0.2 sl' (htEq ▸ hge) hget0
                          have heEq : e = e0 := Prod.ext htEq hiEq
                          exact ⟨heEq, by simp [SyncModel.amount, SyncModel.actAt, hact_eq, hths_cta e.1 hte, hge],
                            by rw [hnum_eq, hths_cta e.1 hte, hge]; rfl⟩
                        · simp at he
                    · obtain ⟨_, _, sl', _, hcp', _⟩ := hths_copy e.1 (Nat.le_of_not_lt hte)
                      rw [hcp'] at he
                      cases h2 : e.2 with
                      | zero => rw [h2] at he; simp at he
                      | succ k =>
                        cases k with
                        | zero => rw [h2] at he; simp [copyObjId] at he; omega
                        | succ _ => rw [h2] at he; simp at he
                  · intro t idx hw
                    unfold SyncModel.waitObj? SyncModel.actAt at hw
                    rw [hact_eq] at hw
                    by_cases ht : t.1 < S.ntid
                    · rw [hths_cta t ht] at hw
                      cases hgw : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? with
                      | none => rw [hgw] at hw; simp at hw
                      | some pw =>
                        rw [hgw] at hw
                        rcases (hperT t.1 ht).1.shape pw (List.mem_of_getElem? hgw) with
                          ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ | ⟨gr', _, rfl⟩
                        · simp at hw
                        · simp [barObjId, copyObjId] at hw
                        · simp at hw
                        · simp [copyObjId] at hw; omega
                    · obtain ⟨_, _, sl', _, hcp', _⟩ := hths_copy t (Nat.le_of_not_lt ht)
                      rw [hcp'] at hw
                      cases idx with
                      | zero =>
                        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hw
                        exact ⟨by rw [hact_eq, hcp', ← hw]; rfl, by rw [hnum_eq, hcp']; rfl⟩
                      | succ k => cases k <;> simp at hw
                · simp at he0_un
            · obtain ⟨t0, ht0, sl, hmod, hcp0, _⟩ := hths_copy e0.1 (Nat.le_of_not_lt he0_cta)
              rw [hcp0] at he0_un
              have he0_idx : e0.2 = 1 ∧ o = copyObjId (2 * sl + 1) := by
                cases h2 : e0.2 with
                | zero => rw [h2] at he0_un; simp at he0_un
                | succ k =>
                  cases k with
                  | zero => rw [h2] at he0_un; simp at he0_un; exact ⟨rfl, he0_un.symm⟩
                  | succ _ => rw [h2] at he0_un; simp at he0_un
              rw [he0_idx.2]
              refine ⟨by simp [copyObjId], ?_, ?_⟩
              · intro e he
                unfold SyncModel.contribObj? SyncModel.actAt at he
                rw [hact_eq] at he
                by_cases hte : e.1.1 < S.ntid
                · rw [hths_cta e.1 hte] at he
                  cases hge : (DlfSummary.evalCtaThread S L cid M₀ cuts e.1.1).1.1[e.2]? with
                  | none => rw [hge] at he; simp at he
                  | some pe =>
                    rw [hge] at he
                    rcases (hperT e.1.1 hte).1.shape pe (List.mem_of_getElem? hge) with
                      ⟨_, _, rfl | rfl⟩ | ⟨sl', _, rfl⟩ | ⟨_, _, rfl⟩
                    · simp [barObjId, copyObjId] at he
                    · simp at he
                    · simp [copyObjId] at he; omega
                    · simp at he
                · obtain ⟨_, _, sl', _, hcp', _⟩ := hths_copy e.1 (Nat.le_of_not_lt hte)
                  rw [hcp'] at he
                  cases h2 : e.2 with
                  | zero => rw [h2] at he; simp at he
                  | succ k =>
                    cases k with
                    | zero =>
                      rw [h2] at he
                      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he
                      have hsl' : sl' = sl := by simp [copyObjId] at he; omega
                      subst hsl'
                      have htEq : e.1 = e0.1 := hcopy_inj e.1 e0.1 (Nat.le_of_not_lt hte) (Nat.le_of_not_lt he0_cta) (by rw [hcp', hcp0])
                      have heEq : e = e0 := Prod.ext htEq (by rw [h2, he0_idx.1])
                      exact ⟨heEq, by simp [SyncModel.amount, SyncModel.actAt, hact_eq, hcp', h2],
                        by rw [hnum_eq, hcp', h2]; rfl⟩
                    | succ _ => rw [h2] at he; simp at he
              · intro t idx hw
                unfold SyncModel.waitObj? SyncModel.actAt at hw
                rw [hact_eq] at hw
                by_cases ht : t.1 < S.ntid
                · rw [hths_cta t ht] at hw
                  cases hgw : (DlfSummary.evalCtaThread S L cid M₀ cuts t.1).1.1[idx]? with
                  | none => rw [hgw] at hw; simp at hw
                  | some pw =>
                    rw [hgw] at hw
                    rcases (hperT t.1 ht).1.shape pw (List.mem_of_getElem? hgw) with
                      ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ | ⟨gr', _, rfl⟩
                    · simp at hw
                    · simp [barObjId, copyObjId] at hw
                    · simp at hw
                    · simp only [Option.map_some, Option.some.injEq] at hw
                      exact ⟨by rw [hact_eq, hths_cta t ht, hgw, ← hw]; rfl, by rw [hnum_eq, hths_cta t ht, hgw]; rfl⟩
                · obtain ⟨_, _, sl', _, hcp', _⟩ := hths_copy t (Nat.le_of_not_lt ht)
                  rw [hcp'] at hw
                  cases idx with
                  | zero => simp [copyObjId] at hw; omega
                  | succ k => cases k <;> simp at hw
          refine ⟨?_, ⟨e0, he0, fun e he => (ho_info.2.1 e he).1⟩, ?_, ho_info.2.2⟩
          · show P.phases o = 1
            unfold P DlfSummary.syncPlan; dsimp only
            rw [hdyn_cw]; simp only [Bool.false_eq_true, ↓reduceIte]
            change DlfSummary.hasContribTo (S.allEvaluatedThreads L cid M₀ cuts) o = true at hhas
            rw [hinv0.cnts_other o ho, hobjNil]; simp [hdynT, hhas, ho_info.1]
          · intro e he
            refine ⟨(ho_info.2.1 e he).2.1, ?_, (ho_info.2.1 e he).2.2⟩
            show M.need o 0 = 1
            unfold M DlfSummary.syncModel; dsimp only
            rw [hdyn_cw]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hinv0.cnts_other o ho, hobjNil]; simp [hdynT, ho_info.1]
        · -- Unused object: `hasContribTo ths o = false` -> no contrib AND no wait!
          left
          have hhasF : DlfSummary.hasContribTo ths o = false := Bool.eq_false_iff.mpr hhas
          have hnoC : ∀ e, M.contribObj? e ≠ some o := fun e he => hhas ((hhas_iff o).mpr ⟨e, he⟩)
          refine ⟨?_, hnoC, ?_⟩
          · show P.phases o = 0
            unfold P DlfSummary.syncPlan; dsimp only
            rw [hdyn_cw]; simp only [Bool.false_eq_true, ↓reduceIte]
            change DlfSummary.hasContribTo (S.allEvaluatedThreads L cid M₀ cuts) o = false at hhasF
            rw [hinv0.cnts_other o ho, hobjNil]; simp [hhasF]
          · intro e he
            rcases e with ⟨te, ie⟩
            unfold SyncModel.waitObj? SyncModel.actAt at he
            rw [hact_eq] at he
            by_cases hte : te.1 < S.ntid
            · rw [hths_cta te hte] at he
              cases hgw : (DlfSummary.evalCtaThread S L cid M₀ cuts te.1).1.1[ie]? with
              | none => rw [hgw] at he; simp at he
              | some pw =>
                rw [hgw] at he
                rcases (hperT te.1 hte).1.shape pw (List.mem_of_getElem? hgw) with
                  ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ | ⟨gr', _, rfl⟩
                · simp at he
                · simp at he; exact ho he.symm
                · simp at he
                · simp only [Option.map_some, Option.some.injEq] at he
                  subst he
                  -- Wait on `copyObjId (2 * gr' + 1)` implies earlier `cpIssue` -> spawned copy thread contributes!
                  obtain ⟨i_iss, _, h_iss⟩ := (hperT te.1 hte).1.cp_wait_after ie gr' hgw
                  have hcp_mem := (hperT te.1 hte).2.2.2 gr' ⟨i_iss, h_iss⟩
                  have hflat_mem : [(.waitParity (copyObjId (2 * gr')) 0, 0), (.contrib (copyObjId (2 * gr' + 1)) 1, 0)] ∈
                      ((List.range S.ntid).map (DlfSummary.evalCtaThread S L cid M₀ cuts)).flatMap (·.2) :=
                    List.mem_flatMap.mpr ⟨DlfSummary.evalCtaThread S L cid M₀ cuts te.1,
                      List.mem_map.mpr ⟨te.1, List.mem_range.mpr hte, rfl⟩, hcp_mem⟩
                  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hflat_mem
                  have htid_lt : S.ntid + k < T := by
                    show S.ntid + k < (S.allEvaluatedThreads L cid M₀ cuts).size
                    simp only [DlfSummary.allEvaluatedThreads, List.size_toArray, List.length_append,
                      List.length_map, List.length_range]
                    omega
                  have hget_cp : ths[S.ntid + k]'htid_lt =
                      [(.waitParity (copyObjId (2 * gr')) 0, 0), (.contrib (copyObjId (2 * gr' + 1)) 1, 0)] := by
                    have h1 : ths[S.ntid + k]? = some (ths[S.ntid + k]'htid_lt) := Array.getElem?_eq_getElem htid_lt
                    simp only [ths, DlfSummary.allEvaluatedThreads, List.getElem?_toArray] at h1
                    have hlen1 : (((List.range S.ntid).map (DlfSummary.evalCtaThread S L cid M₀ cuts)).map (·.1.1)).length = S.ntid := by simp
                    rw [List.getElem?_append_right (by omega), hlen1, show S.ntid + k - S.ntid = k by omega,
                        List.getElem?_eq_getElem hk_lt, hk_eq] at h1
                    exact (Option.some.inj h1).symm
                  exact hnoC (⟨S.ntid + k, htid_lt⟩, 1) (by
                    unfold SyncModel.contribObj? SyncModel.actAt; rw [hact_eq, hget_cp]; rfl)
            · -- Copy thread waits on `copyObjId (2 * sl)` -> issuer CTA thread contributes!
              obtain ⟨t0, ht0, sl, _, hcp', i_iss, h_iss⟩ := hths_copy te (Nat.le_of_not_lt hte)
              rw [hcp'] at he
              cases ie with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he
                subst he
                exact hnoC (⟨t0, lt_of_lt_of_le ht0 hN_le⟩, i_iss) (by
                  unfold SyncModel.contribObj? SyncModel.actAt
                  rw [hact_eq, hths_cta ⟨t0, lt_of_lt_of_le ht0 hN_le⟩ ht0, h_iss]; rfl)
              | succ k => cases k <;> simp at he

theorem DlfSummary.allCtasDeadlockFree_of_barSyncCpAsync {S : DlfSummary}
    (hchk : S.checkBarSyncCpAsync = true)
    (ms : MemSpec 𝕜) (params : List Param) (binding : Binding)
    (Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop := fun _ _ _ => True) :
    S.AllCtasDeadlockFree ms params binding Safe :=
  DlfSummary.allCtasDeadlockFree_of_conditions
    (DlfSummary.allCtasConditionsHold_of_barSyncCpAsync hchk ms params binding Safe)

end BarSyncCpAsyncProof

/-- Host-built TMA descriptor byte-size contract matching `MemSpec.TensorMapsLaid`:
each `(paramOffset, boxBytes)` entry specifies that `L.tmaps paramOffset` holds a `TensorMap`
whose box volume times element width equals `boxBytes`. -/
def DlfSummary.TmaBytesFit {𝕜 : Type} (tmapSpecs : List (Nat × Nat)) (L : Launch 𝕜) : Prop :=
  ∀ p ∈ tmapSpecs, ∃ m, L.tmaps p.1 = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = p.2

end PtxSem.Symbolic.Reconstruct.DlfDrf
