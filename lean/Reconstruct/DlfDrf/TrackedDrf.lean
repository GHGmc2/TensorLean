import Reconstruct.DlfDrf.ProofTrack

/-!
# General Proof-Tracked DRF Replay Kernel (`Reconstruct.DlfDrf.TrackedDrf`)

Release-clean (`ProofCore`-only) general replay kernel for `DrfSummary.TrackedSharedDRF`
and `DrfSummary.TrackedDRFUnder`.

Zero per-kernel pair checkers, zero non-semantic shortcuts: every pair `(i, j)` of shared
accesses is discharged by one of the genuine mathematical / synchronization mechanisms tracked
directly from TensorLean's happens-before and race-freedom analysis:

1. **Read-only** (`!a₁.write && !a₂.write`).
2. **Interval disjointness (`DRF.Pairs.spanRange`)** via sound interval abstract interpretation
   (`evalIntervalGo`) seeded from `cutFacts`, `a.guard`, and `a.iters`, concluding via
   `disjointMod_of_spanRange`.
3. **Pure-`tid` & modular pure-`tid` disjointness (`DRF.Pairs.spanLowRange`)** via
   `evalPureTidGo` / `evalPureTidModGo` + `pureTidAllowed` + `disjointMod_of_spanLowRange`.
4. **Guard contradiction** (`guardsContradictSameTid`): complementary atoms `p` and `pnot p`
   in `a₁.guard` / `a₂.guard`.
5. **Same-thread program order** (`DrfSummary.syncBefore_of_progOrder`).
6. **1-hop `bar.sync 0` `SyncModel.Before`** (`syncBefore_of_bar0_one_hop`, calling
   `DrfSummary.syncBefore_of_tagged_one_hop`).
7. **1-hop `cp.async` (`cpIssue → cpWait`) `SyncModel.Before`** (top→top, top→loop, loop→loop,
   calling `DrfSummary.syncBefore_of_tagged_one_hop`).
8. **2-hop `cp.async → cpWait → bar.sync 0` `SyncModel.Before`** (calling
   `DrfSummary.syncBefore_of_tagged_two_hops`).

All boolean checkers use pure structural / fuel-bounded recursion so they reduce cleanly
inside Lean 4's kernel (`by decide`).
-/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

section TrackedDrfCore
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Pure-`tid`, Modular Pure-`tid`, and Guard-Contradiction Helpers -/

/-- Whether `Fn1` evaluates purely on integers via `Fn1.eval` without reading `M₀`. -/
def isPureIntFn1 : Fn1 → Bool
  | .assumed _ | .initCell _ | .e2m1Value => false
  | f => !f.isData

/-- Whether `Fn2` evaluates purely on integers via `Fn2.eval` without reading `env`/`M₀`. -/
def isPureIntFn2 : Fn2 → Bool
  | .initElem .. | .carried .. | .cutValue .. | .readOf .. => false
  | .zbin .. | .zcmp _ => true
  | f => !f.isData

/-- Whether `Fn3` evaluates purely on integers via `Fn3.eval` (excluding `selp` and env binders). -/
def isPureIntFn3 : Fn3 → Bool
  | .selp | .wgElemOf .. | .familyReadOf .. | .reduce .. | .substHoles .. => false
  | f => !f.isData

/-- Pure `tid`-only integer evaluation (fuel-bounded structural recursion, reducible in `decide`). -/
def evalPureTidGo : Nat → Nat → SymTerm → Option ℤ
  | 0, _, _ => none
  | _, _, .const z => some z
  | _, t, .var .tid => some (t : ℤ)
  | _, _, .var _ => none
  | _, _, .unknown => none
  | fuel + 1, t, .app1 f a =>
    if isPureIntFn1 f then (evalPureTidGo fuel t a).bind (SymDag.fastFn1EvalIn (fun _ => none) f)
    else none
  | fuel + 1, t, .app2 f a b =>
    if isPureIntFn2 f then
      match evalPureTidGo fuel t a, evalPureTidGo fuel t b with
      | some x, some y => SymDag.fastFn2Eval f x y
      | _, _ => none
    else none
  | fuel + 1, t, .app3 .selp c a b =>
    match evalPureTidGo fuel t c with
    | some 1 => evalPureTidGo fuel t a
    | some _ => evalPureTidGo fuel t b
    | none => none
  | fuel + 1, t, .app3 f a b c =>
    if isPureIntFn3 f then
      match evalPureTidGo fuel t a, evalPureTidGo fuel t b, evalPureTidGo fuel t c with
      | some x, some y, some z => SymDag.fastFn3Eval f x y z
      | _, _, _ => none
    else none

private theorem fn1_evalVal_pureInt (M₀ : Mem 𝕜) {f : Fn1} (hf : isPureIntFn1 f = true) (x : ℤ) :
    f.evalVal M₀ (.int x) = (f.eval x).map .int := by
  cases f <;> simp [isPureIntFn1, Fn1.evalVal, Fn1.isData] at hf ⊢

private theorem fn2_evalVal_pureInt (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {f : Fn2} (hf : isPureIntFn2 f = true) (x y : ℤ) :
    f.evalVal env M₀ (.int x) (.int y) = (f.eval x y).map .int := by
  cases f <;> simp [isPureIntFn2, Fn2.evalVal, Fn2.eval, Fn2.isData] at hf ⊢

private theorem fn3_evalVal_pureInt {f : Fn3} (hf : isPureIntFn3 f = true) (x y z : ℤ) :
    f.evalVal (𝕜 := 𝕜) (.int x) (.int y) (.int z) = (f.eval x y z).map .int := by
  cases f <;> simp [isPureIntFn3, Fn3.evalVal, Fn3.isData] at hf ⊢

private theorem evalInt_pbin_and_td {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (h : evalInt env M₀ (.app2 (.pbin .and) a b) = some 1) :
    evalInt env M₀ a = some 1 ∧ evalInt env M₀ b = some 1 := by
  unfold evalInt at h ⊢
  cases ha : a.evalVal env M₀ with
  | none => simp [SymTerm.evalVal, ha] at h
  | some va =>
    cases hb : b.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, ha, hb] at h
    | some vb =>
      simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some] at h
      cases va with
      | int xa =>
        cases vb with
        | int xb =>
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some] at h
          split_ifs at h with hc
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rw [hc.1, hc.2]; exact ⟨rfl, rfl⟩
          · simp at h
        | num _ _ | pair _ _ =>
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
            Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
      | num _ _ | pair _ _ =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.set, Thread.next, Thread.eval,
          Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h

theorem evalPureTidGo_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) :
    ∀ {fuel : Nat} {e : SymTerm} {z : ℤ},
      evalPureTidGo fuel t e = some z →
      evalInt env M₀ e = some z := by
  intro fuel
  induction fuel with
  | zero => intro e z h; cases h
  | succ fuel ih =>
    intro e z h
    cases e with
    | const c =>
      simp only [evalPureTidGo, Option.some.injEq] at h; subst h
      rfl
    | var v =>
      cases v with
      | tid =>
        simp only [evalPureTidGo, Option.some.injEq] at h; subst h
        simp [evalInt, SymTerm.evalVal, htid]
      | _ => cases h
    | unknown => cases h
    | app1 f a =>
      simp only [evalPureTidGo] at h
      split_ifs at h with hf
      cases ha : evalPureTidGo fuel t a with
      | none => rw [ha] at h; cases h
      | some x =>
        rw [ha] at h
        have hax := ih ha
        unfold evalInt at hax ⊢
        cases hva : a.evalVal env M₀ with
        | none => rw [hva] at hax; cases hax
        | some va =>
          rw [hva] at hax
          cases va with
          | int vx =>
            simp only [Option.some.injEq] at hax; subst hax
            simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
              fn1_evalVal_pureInt M₀ hf vx]
            simp only [Option.bind_some, SymDag.fastFn1EvalIn_eq] at h
            have hni : ∀ w, f ≠ .initCell w := by intro w rfl; cases hf
            rw [Fn1.evalIn_of_ne _ hni] at h
            rw [h]; rfl
          | num _ _ | pair _ _ => cases hax
    | app2 f a b =>
      simp only [evalPureTidGo] at h
      split_ifs at h with hf
      cases ha : evalPureTidGo fuel t a with
      | none => rw [ha] at h; cases h
      | some x =>
        cases hb : evalPureTidGo fuel t b with
        | none => rw [ha, hb] at h; cases h
        | some y =>
          rw [ha, hb] at h
          have hax := ih ha
          have hby := ih hb
          unfold evalInt at hax hby ⊢
          cases hva : a.evalVal env M₀ with
          | none => rw [hva] at hax; cases hax
          | some va =>
            rw [hva] at hax
            cases va with
            | int vx =>
              simp only [Option.some.injEq] at hax; subst hax
              cases hvb : b.evalVal env M₀ with
              | none => rw [hvb] at hby; cases hby
              | some vb =>
                rw [hvb] at hby
                cases vb with
                | int vy =>
                  simp only [Option.some.injEq] at hby; subst hby
                  simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                    fn2_evalVal_pureInt env M₀ hf vx vy]
                  dsimp only at h
                  rw [SymDag.fastFn2Eval_eq] at h
                  rw [h]; rfl
                | num _ _ | pair _ _ => cases hby
            | num _ _ | pair _ _ => cases hax
    | app3 f a b c =>
      cases f with
      | selp =>
        simp only [evalPureTidGo] at h
        cases hc : evalPureTidGo fuel t a with
        | none => rw [hc] at h; cases h
        | some cv =>
          rw [hc] at h
          have hca := ih hc
          unfold evalInt at hca ⊢
          cases hva : a.evalVal env M₀ with
          | none => rw [hva] at hca; cases hca
          | some va =>
            rw [hva] at hca
            cases va with
            | int vcv =>
              simp only [Option.some.injEq] at hca; subst hca
              by_cases h1 : vcv = 1
              · subst h1
                have hres := ih h
                unfold evalInt at hres
                simpa [SymTerm.evalVal, hva] using hres
              · have hbody : evalPureTidGo fuel t c = some z := by
                  cases vcv with
                  | ofNat n =>
                    cases n with
                    | zero => exact h
                    | succ m =>
                      cases m with
                      | zero => exact absurd rfl h1
                      | succ _ => exact h
                  | negSucc _ => exact h
                have hres := ih hbody
                unfold evalInt at hres
                simp [SymTerm.evalVal, hva, h1, hres]
            | num _ _ | pair _ _ => cases hca
      | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ =>
        simp [evalPureTidGo, isPureIntFn3] at h
      | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
        simp only [evalPureTidGo] at h
        split_ifs at h with hf
        cases ha : evalPureTidGo fuel t a with
        | none => rw [ha] at h; cases h
        | some x =>
          cases hb : evalPureTidGo fuel t b with
          | none => rw [ha, hb] at h; cases h
          | some y =>
            cases hc : evalPureTidGo fuel t c with
            | none => rw [ha, hb, hc] at h; cases h
            | some w =>
              rw [ha, hb, hc] at h
              dsimp only at h
              have hax := ih ha; have hby := ih hb; have hcw := ih hc
              unfold evalInt at hax hby hcw ⊢
              cases hva : a.evalVal env M₀ with
              | none => rw [hva] at hax; cases hax
              | some va =>
                rw [hva] at hax
                cases va with
                | int vx =>
                  simp only [Option.some.injEq] at hax; subst hax
                  cases hvb : b.evalVal env M₀ with
                  | none => rw [hvb] at hby; cases hby
                  | some vb =>
                    rw [hvb] at hby
                    cases vb with
                    | int vy =>
                      simp only [Option.some.injEq] at hby; subst hby
                      cases hvc : c.evalVal env M₀ with
                      | none => rw [hvc] at hcw; cases hcw
                      | some vc =>
                        rw [hvc] at hcw
                        cases vc with
                        | int vw =>
                          simp only [Option.some.injEq] at hcw; subst hcw
                          simp only [SymTerm.evalVal, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some,
                            fn3_evalVal_pureInt hf vx vy vw]
                          rw [SymDag.fastFn3Eval_eq] at h
                          rw [h]; rfl
                        | num _ _ | pair _ _ => cases hcw
                    | num _ _ | pair _ _ => cases hby
                | num _ _ | pair _ _ => cases hax

/-- Pure `(tid, accessPart)` integer evaluator extending `evalPureTidGo` for multi-part shared
accesses (`parts > 1`, e.g., `stmatrix`). Fuel-bounded for `decide`. -/
def evalPureTidPartGo : Nat → Nat → Nat → SymTerm → Option ℤ
  | 0, _, _, _ => none
  | _, _, _, .const z => some z
  | _, t, _, .var .tid => some (t : ℤ)
  | _, _, p, .var .accessPart => some (p : ℤ)
  | _, _, _, .var _ => none
  | _, _, _, .unknown => none
  | fuel + 1, t, p, .app1 f a =>
    if isPureIntFn1 f then (evalPureTidPartGo fuel t p a).bind (SymDag.fastFn1EvalIn (fun _ => none) f)
    else none
  | fuel + 1, t, p, .app2 f a b =>
    if isPureIntFn2 f then
      match evalPureTidPartGo fuel t p a, evalPureTidPartGo fuel t p b with
      | some x, some y => SymDag.fastFn2Eval f x y
      | _, _ => none
    else none
  | fuel + 1, t, p, .app3 .selp c a b =>
    match evalPureTidPartGo fuel t p c with
    | some 1 => evalPureTidPartGo fuel t p a
    | some _ => evalPureTidPartGo fuel t p b
    | none => none
  | fuel + 1, t, p, .app3 f a b c =>
    if isPureIntFn3 f then
      match evalPureTidPartGo fuel t p a, evalPureTidPartGo fuel t p b, evalPureTidPartGo fuel t p c with
      | some x, some y, some z => SymDag.fastFn3Eval f x y z
      | _, _, _ => none
    else none

theorem evalPureTidPartGo_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t p : Nat}
    (htid : env .tid = some (.int t)) (hpart : env .accessPart = some (.int p)) :
    ∀ {fuel : Nat} {e : SymTerm} {z : ℤ},
      evalPureTidPartGo fuel t p e = some z → evalInt env M₀ e = some z := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ fuel ih =>
    intro e z h
    cases e with
    | const c =>
      simp only [evalPureTidPartGo, Option.some.injEq] at h; subst h; rfl
    | var v =>
      cases v with
      | tid =>
        simp only [evalPureTidPartGo, Option.some.injEq] at h; subst h
        simp [evalInt, SymTerm.evalVal, htid]
      | accessPart =>
        simp only [evalPureTidPartGo, Option.some.injEq] at h; subst h
        simp [evalInt, SymTerm.evalVal, hpart]
      | _ => cases h
    | unknown => cases h
    | app1 f a =>
      simp only [evalPureTidPartGo] at h
      split_ifs at h with hf
      cases ha : evalPureTidPartGo fuel t p a with
      | none => rw [ha] at h; cases h
      | some x =>
        rw [ha] at h
        have hax := ih ha
        unfold evalInt at hax ⊢
        cases hva : a.evalVal env M₀ with
        | none => rw [hva] at hax; cases hax
        | some va =>
          rw [hva] at hax
          cases va with
          | int vx =>
            simp only [Option.some.injEq] at hax; subst hax
            simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
              fn1_evalVal_pureInt M₀ hf vx]
            simp only [Option.bind_some, SymDag.fastFn1EvalIn_eq] at h
            have hni : ∀ w, f ≠ .initCell w := by intro w rfl; cases hf
            rw [Fn1.evalIn_of_ne _ hni] at h
            rw [h]; rfl
          | num _ _ | pair _ _ => cases hax
    | app2 f a b =>
      simp only [evalPureTidPartGo] at h
      split_ifs at h with hf
      cases ha : evalPureTidPartGo fuel t p a with
      | none => rw [ha] at h; cases h
      | some x =>
        cases hb : evalPureTidPartGo fuel t p b with
        | none => rw [ha, hb] at h; cases h
        | some y =>
          rw [ha, hb] at h
          have hax := ih ha; have hby := ih hb
          unfold evalInt at hax hby ⊢
          cases hva : a.evalVal env M₀ with
          | none => rw [hva] at hax; cases hax
          | some va =>
            rw [hva] at hax
            cases va with
            | int vx =>
              simp only [Option.some.injEq] at hax; subst hax
              cases hvb : b.evalVal env M₀ with
              | none => rw [hvb] at hby; cases hby
              | some vb =>
                rw [hvb] at hby
                cases vb with
                | int vy =>
                  simp only [Option.some.injEq] at hby; subst hby
                  simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                    fn2_evalVal_pureInt env M₀ hf vx vy]
                  dsimp only at h
                  rw [SymDag.fastFn2Eval_eq] at h
                  rw [h]; rfl
                | num _ _ | pair _ _ => cases hby
            | num _ _ | pair _ _ => cases hax
    | app3 f a b c =>
      cases f with
      | selp =>
        simp only [evalPureTidPartGo] at h
        cases hc : evalPureTidPartGo fuel t p a with
        | none => rw [hc] at h; cases h
        | some cv =>
          rw [hc] at h
          have hca := ih hc
          unfold evalInt at hca ⊢
          cases hva : a.evalVal env M₀ with
          | none => rw [hva] at hca; cases hca
          | some va =>
            rw [hva] at hca
            cases va with
            | int vcv =>
              simp only [Option.some.injEq] at hca; subst hca
              by_cases h1 : vcv = 1
              · subst h1
                have hres := ih h
                unfold evalInt at hres
                simpa [SymTerm.evalVal, hva] using hres
              · have hbody : evalPureTidPartGo fuel t p c = some z := by
                  cases vcv with
                  | ofNat n =>
                    cases n with
                    | zero => exact h
                    | succ m =>
                      cases m with
                      | zero => exact absurd rfl h1
                      | succ _ => exact h
                  | negSucc _ => exact h
                have hres := ih hbody
                unfold evalInt at hres
                simp [SymTerm.evalVal, hva, h1, hres]
            | num _ _ | pair _ _ => cases hca
      | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ =>
        simp [evalPureTidPartGo, isPureIntFn3] at h
      | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
        simp only [evalPureTidPartGo] at h
        split_ifs at h with hf
        cases ha : evalPureTidPartGo fuel t p a with
        | none => rw [ha] at h; cases h
        | some x =>
          cases hb : evalPureTidPartGo fuel t p b with
          | none => rw [ha, hb] at h; cases h
          | some y =>
            cases hc : evalPureTidPartGo fuel t p c with
            | none => rw [ha, hb, hc] at h; cases h
            | some w =>
              rw [ha, hb, hc] at h; dsimp only at h
              have hax := ih ha; have hby := ih hb; have hcw := ih hc
              unfold evalInt at hax hby hcw ⊢
              cases hva : a.evalVal env M₀ with
              | none => rw [hva] at hax; cases hax
              | some va =>
                rw [hva] at hax
                cases va with
                | int vx =>
                  simp only [Option.some.injEq] at hax; subst hax
                  cases hvb : b.evalVal env M₀ with
                  | none => rw [hvb] at hby; cases hby
                  | some vb =>
                    rw [hvb] at hby
                    cases vb with
                    | int vy =>
                      simp only [Option.some.injEq] at hby; subst hby
                      cases hvc : c.evalVal env M₀ with
                      | none => rw [hvc] at hcw; cases hcw
                      | some vc =>
                        rw [hvc] at hcw
                        cases vc with
                        | int vw =>
                          simp only [Option.some.injEq] at hcw; subst hcw
                          simp only [SymTerm.evalVal, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some,
                            fn3_evalVal_pureInt hf vx vy vw]
                          rw [SymDag.fastFn3Eval_eq] at h
                          rw [h]; rfl
                        | num _ _ | pair _ _ => cases hcw
                    | num _ _ | pair _ _ => cases hby
                | num _ _ | pair _ _ => cases hax

/-- Evaluate a `(tid, part)` address function across `t ∈ tids` and `p ∈ [0, parts)` tagging each
entry with injective flat owner `t * parts + p`. -/
def evalPartRange (f : Nat → Nat → Option ℤ) (t parts : Nat) : List Nat → Option (List (Nat × ℤ))
  | [] => some []
  | p :: ps =>
    match f t p, evalPartRange f t parts ps with
    | some z, some rest => some ((t * parts + p, z) :: rest)
    | _, _ => none

private theorem evalPartRange_mem {f : Nat → Nat → Option ℤ} {t parts : Nat} :
    ∀ {ps : List Nat} {vs : List (Nat × ℤ)},
      evalPartRange f t parts ps = some vs →
      ∀ p ∈ ps, ∃ z, f t p = some z ∧ (t * parts + p, z) ∈ vs
  | [], _, _, _, hp => by cases hp
  | p₀ :: ps, vs, h, p, hp => by
    unfold evalPartRange at h
    cases hf : f t p₀ with
    | none => rw [hf] at h; cases h
    | some z₀ =>
      cases hr : evalPartRange f t parts ps with
      | none => rw [hf, hr] at h; cases h
      | some rest =>
        rw [hf, hr] at h; injection h with hvs; subst hvs
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨z₀, hf, List.mem_cons_self ..⟩
        · obtain ⟨z, hfz, hm⟩ := evalPartRange_mem hr p hmem
          exact ⟨z, hfz, List.mem_cons_of_mem _ hm⟩

def evalTidPartList (f : Nat → Nat → Option ℤ) (parts : Nat) : List Nat → Option (List (Nat × ℤ))
  | [] => some []
  | t :: ts =>
    match evalPartRange f t parts (List.range parts), evalTidPartList f parts ts with
    | some cur, some rest => some (cur ++ rest)
    | _, _ => none

theorem evalTidPartList_mem {f : Nat → Nat → Option ℤ} {parts : Nat} :
    ∀ {ts : List Nat} {vs : List (Nat × ℤ)},
      evalTidPartList f parts ts = some vs →
      ∀ t ∈ ts, ∀ p < parts, ∃ z, f t p = some z ∧ (t * parts + p, z) ∈ vs
  | [], _, _, _, ht, _, _ => by cases ht
  | t₀ :: ts, vs, h, t, ht, p, hp => by
    unfold evalTidPartList at h
    cases hc : evalPartRange f t₀ parts (List.range parts) with
    | none => rw [hc] at h; cases h
    | some cur =>
      cases hr : evalTidPartList f parts ts with
      | none => rw [hc, hr] at h; cases h
      | some rest =>
        rw [hc, hr] at h; injection h with hvs; subst hvs
        rcases List.mem_cons.mp ht with rfl | hmem
        · obtain ⟨z, hfz, hm⟩ := evalPartRange_mem hc p (List.mem_range.mpr hp)
          exact ⟨z, hfz, List.mem_append_left _ hm⟩
        · obtain ⟨z, hfz, hm⟩ := evalTidPartList_mem hr t hmem p hp
          exact ⟨z, hfz, List.mem_append_right _ hm⟩

/-- Pure structural predicate guaranteeing `e.evalVal` can only return `Val.int` (never `.num` or `.pair`). -/
def isIntExpr : SymTerm → Bool
  | .const _ => true
  | .var .tid | .var (.iter _) | .var .accessPart => true
  | .app1 f a => isPureIntFn1 f && isIntExpr a
  | .app2 f a b => isPureIntFn2 f && isIntExpr a && isIntExpr b
  | .app3 .selp c a b => isIntExpr a && isIntExpr b
  | _ => false

theorem evalVal_isIntExpr {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (htid : ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart → ∀ u, env v = some u → ∃ z, u = .int z) :
    ∀ {e : SymTerm} {v : Val 𝕜}, isIntExpr e = true → e.evalVal env M₀ = some v → ∃ z, v = .int z := by
  intro e
  induction e with
  | const c => intro v _ h; simp [SymTerm.evalVal] at h; exact ⟨c, h.symm⟩
  | var u =>
    intro v hi h
    cases u with
    | tid => exact htid .tid (Or.inl rfl) v h
    | iter d => exact htid (.iter d) (Or.inr (Or.inl ⟨d, rfl⟩)) v h
    | accessPart => exact htid .accessPart (Or.inr (Or.inr rfl)) v h
    | _ => cases hi
  | unknown => intro _ hi; cases hi
  | app1 f a iha =>
    intro v hi h
    simp only [isIntExpr, Bool.and_eq_true] at hi
    cases hva : a.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, hva] at h
    | some va =>
      obtain ⟨x, rfl⟩ := iha hi.2 hva
      simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
        fn1_evalVal_pureInt M₀ hi.1 x] at h
      cases hf : f.eval x with
      | none => rw [hf] at h; cases h
      | some y => rw [hf] at h; injection h with hv; exact ⟨y, hv.symm⟩
  | app2 f a b iha ihb =>
    intro v hi h
    simp only [isIntExpr, Bool.and_eq_true] at hi
    cases hva : a.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, hva] at h
    | some va =>
      cases hvb : b.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, hva, hvb] at h
      | some vb =>
        obtain ⟨x, rfl⟩ := iha hi.1.2 hva
        obtain ⟨y, rfl⟩ := ihb hi.2 hvb
        simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
          fn2_evalVal_pureInt env M₀ hi.1.1 x y] at h
        cases hf : f.eval x y with
        | none => rw [hf] at h; cases h
        | some r => rw [hf] at h; injection h with hv; exact ⟨r, hv.symm⟩
  | app3 f cond a b _ iha ihb =>
    intro v hi h
    cases f with
    | selp =>
      simp only [isIntExpr, Bool.and_eq_true] at hi
      cases hvc : cond.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, hvc] at h
      | some vc =>
        simp only [SymTerm.evalVal, hvc, Option.bind_eq_bind, Option.bind_some] at h
        split_ifs at h
        · exact iha hi.1 h
        · exact ihb hi.2 h
    | _ => cases hi

/-- Pure-`tid` evaluation modulo `m` (`0 < m`, `m ∣ 2^32`), dropping additive/shifted terms that are
multiples of `m` (e.g. `stage * 4096` modulo `4096`). -/
def evalPureTidModGo : Nat → Nat → Nat → SymTerm → Option ℤ
  | 0, _, _, _ => none
  | fuel + 1, m, t, e =>
    if m == 0 then none
    else match evalPureTidGo (fuel + 1) t e with
    | some z => some (z % (m : ℤ))
    | none =>
      match e with
      | .app2 (.ibin .add ty) a b =>
        if (2 ^ ty.width.bits) % m == 0 then
          match evalPureTidModGo fuel m t a, evalPureTidModGo fuel m t b with
          | some x, some y => some ((x + y) % (m : ℤ))
          | _, _ => none
        else none
      | .app2 (.ibin .sub ty) a b =>
        if (2 ^ ty.width.bits) % m == 0 then
          match evalPureTidModGo fuel m t a, evalPureTidModGo fuel m t b with
          | some x, some y => some ((x - y) % (m : ℤ))
          | _, _ => none
        else none
      | .app2 (.zbin .add .int) a b =>
        match evalPureTidModGo fuel m t a, evalPureTidModGo fuel m t b with
        | some x, some y => some ((x + y) % (m : ℤ))
        | _, _ => none
      | .app2 (.zbin .sub .int) a b =>
        match evalPureTidModGo fuel m t a, evalPureTidModGo fuel m t b with
        | some x, some y => some ((x - y) % (m : ℤ))
        | _, _ => none
      | .app2 (.shl ty) a (.const s) =>
        if isIntExpr a && 0 ≤ s && s.toNat ≤ ty.width.bits && (2 ^ ty.width.bits) % m == 0 then
          let p := 2 ^ s.toNat
          if p % m == 0 then some 0
          else if m % p == 0 then
            (evalPureTidModGo fuel (m / p) t a).map fun r => (r * (p : ℤ)) % (m : ℤ)
          else none
        else none
      | .app3 .selp _ a b =>
        match evalPureTidModGo fuel m t a, evalPureTidModGo fuel m t b with
        | some x, some y => if x == y then some x else none
        | _, _ => none
      | _ => none

private theorem itype_read_mod_eq (ty : ITy) (m : Nat) (x : ℤ)
    (hdvd : (2 ^ ty.width.bits : Nat) % m = 0) :
    ty.read x % (m : ℤ) = x % (m : ℤ) := by
  have hm_dvd : (m : ℤ) ∣ (2 : ℤ) ^ ty.width.bits := by
    have : m ∣ 2 ^ ty.width.bits := Nat.dvd_of_mod_eq_zero hdvd
    exact_mod_cast this
  unfold ITy.read
  cases ty.basic with
  | s =>
    simp only [toSigned, ↓reduceIte]
    split_ifs
    · rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hm_dvd, sub_zero, Int.emod_emod]
    · rfl
  | u | b | f => simp

theorem evalPureTidModGo_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t))
    (hintEnv : ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart → ∀ u, env v = some u → ∃ z, u = .int z) :
    ∀ {fuel m : Nat} {e : SymTerm} {r : ℤ} {v : Val 𝕜},
      evalPureTidModGo fuel m t e = some r →
      e.evalVal env M₀ = some v →
      ∃ z : ℤ, v = .int z ∧ z % (m : ℤ) = r := by
  intro fuel
  induction fuel with
  | zero => intro m e r v h _; cases h
  | succ fuel ih =>
    intro m e r v h hev
    simp only [evalPureTidModGo] at h
    split_ifs at h with hm0
    cases hp : evalPureTidGo (fuel + 1) t e with
    | some z0 =>
      rw [hp] at h
      have hv := evalPureTidGo_sound (M₀ := M₀) htid hp
      unfold evalInt at hv
      rw [hev] at hv
      cases v with
      | int z =>
        simp only [Option.some.injEq] at hv; subst hv
        injection h with hr; exact ⟨z, rfl, hr⟩
      | num _ _ | pair _ _ => cases hv
    | none =>
      rw [hp] at h
      cases e with
      | app2 f a b =>
        cases f with
        | ibin op ty =>
          cases op with
          | add =>
            dsimp only at h; split_ifs at h with hdvd
            cases ha : evalPureTidModGo fuel m t a with
            | none => rw [ha] at h; cases h
            | some rx =>
              cases hb : evalPureTidModGo fuel m t b with
              | none => rw [ha, hb] at h; cases h
              | some ry =>
                rw [ha, hb] at h; injection h with hr; subst hr
                cases hva : a.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva] at hev
                | some va =>
                  cases hvb : b.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva, hvb] at hev
                  | some vb =>
                    obtain ⟨vx, rfl, hrx⟩ := ih ha hva
                    obtain ⟨vy, rfl, hry⟩ := ih hb hvb
                    simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                      IBin.eval, Option.map_some, Option.some.injEq] at hev
                    subst hev
                    refine ⟨_, rfl, ?_⟩
                    have hm_dvd : (m : ℤ) ∣ (2 : ℤ) ^ ty.width.bits := by
                      exact_mod_cast Nat.dvd_of_mod_eq_zero (by simpa using hdvd)
                    rw [Int.emod_emod_of_dvd _ hm_dvd, Int.add_emod,
                      itype_read_mod_eq ty m vx (by simpa using hdvd),
                      itype_read_mod_eq ty m vy (by simpa using hdvd), hrx, hry]
          | sub =>
            dsimp only at h; split_ifs at h with hdvd
            cases ha : evalPureTidModGo fuel m t a with
            | none => rw [ha] at h; cases h
            | some rx =>
              cases hb : evalPureTidModGo fuel m t b with
              | none => rw [ha, hb] at h; cases h
              | some ry =>
                rw [ha, hb] at h; injection h with hr; subst hr
                cases hva : a.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva] at hev
                | some va =>
                  cases hvb : b.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva, hvb] at hev
                  | some vb =>
                    obtain ⟨vx, rfl, hrx⟩ := ih ha hva
                    obtain ⟨vy, rfl, hry⟩ := ih hb hvb
                    simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                      IBin.eval, Option.map_some, Option.some.injEq] at hev
                    subst hev
                    refine ⟨_, rfl, ?_⟩
                    have hm_dvd : (m : ℤ) ∣ (2 : ℤ) ^ ty.width.bits := by
                      exact_mod_cast Nat.dvd_of_mod_eq_zero (by simpa using hdvd)
                    rw [Int.emod_emod_of_dvd _ hm_dvd, Int.sub_emod,
                      itype_read_mod_eq ty m vx (by simpa using hdvd),
                      itype_read_mod_eq ty m vy (by simpa using hdvd), hrx, hry]
          | _ => dsimp only at h; cases h
        | zbin op zt =>
          cases zt with
          | nat => cases op <;> simp at h
          | int =>
            cases op with
            | add =>
              dsimp only at h
              cases ha : evalPureTidModGo fuel m t a with
              | none => rw [ha] at h; cases h
              | some rx =>
                cases hb : evalPureTidModGo fuel m t b with
                | none => rw [ha, hb] at h; cases h
                | some ry =>
                  rw [ha, hb] at h; injection h with hr; subst hr
                  cases hva : a.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva] at hev
                  | some va =>
                    cases hvb : b.evalVal env M₀ with
                    | none => simp [SymTerm.evalVal, hva, hvb] at hev
                    | some vb =>
                      obtain ⟨vx, rfl, hrx⟩ := ih ha hva
                      obtain ⟨vy, rfl, hry⟩ := ih hb hvb
                      simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                        Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hev
                      subst hev
                      exact ⟨_, rfl, by rw [Int.add_emod, hrx, hry]⟩
            | sub =>
              dsimp only at h
              cases ha : evalPureTidModGo fuel m t a with
              | none => rw [ha] at h; cases h
              | some rx =>
                cases hb : evalPureTidModGo fuel m t b with
                | none => rw [ha, hb] at h; cases h
                | some ry =>
                  rw [ha, hb] at h; injection h with hr; subst hr
                  cases hva : a.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva] at hev
                  | some va =>
                    cases hvb : b.evalVal env M₀ with
                    | none => simp [SymTerm.evalVal, hva, hvb] at hev
                    | some vb =>
                      obtain ⟨vx, rfl, hrx⟩ := ih ha hva
                      obtain ⟨vy, rfl, hry⟩ := ih hb hvb
                      simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                        Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hev
                      subst hev
                      exact ⟨_, rfl, by rw [Int.sub_emod, hrx, hry]⟩
            | _ => dsimp only at h; cases h
        | shl ty =>
          cases b with
          | const s =>
            dsimp only at h
            split_ifs at h with hcond hpm hmp
            · injection h with hr; subst hr
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hpm
              cases hva : a.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva] at hev
              | some va =>
                obtain ⟨vx, rfl⟩ := evalVal_isIntExpr hintEnv hcond.1.1.1 hva
                simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
                  Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                  Option.map_some, Option.some.injEq] at hev
                subst hev
                refine ⟨_, rfl, ?_⟩
                have hm_dvd : (m : ℤ) ∣ (2 : ℤ) ^ ty.width.bits := by
                  exact_mod_cast Nat.dvd_of_mod_eq_zero hcond.2
                rw [Int.emod_emod_of_dvd _ hm_dvd, Nat.min_eq_left hcond.1.2]
                have hp_dvd : (m : ℤ) ∣ (2 : ℤ) ^ s.toNat := by
                  exact_mod_cast Nat.dvd_of_mod_eq_zero hpm
                exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hp_dvd vx)
            · simp only [Option.map_eq_some_iff] at h
              obtain ⟨rx, ha, rfl⟩ := h
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hmp
              cases hva : a.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva] at hev
              | some va =>
                obtain ⟨vx, rfl, hrx⟩ := ih ha hva
                simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
                  Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                  Option.map_some, Option.some.injEq] at hev
                subst hev
                refine ⟨_, rfl, ?_⟩
                have hm_dvd : (m : ℤ) ∣ (2 : ℤ) ^ ty.width.bits := by
                  exact_mod_cast Nat.dvd_of_mod_eq_zero hcond.2
                rw [Int.emod_emod_of_dvd _ hm_dvd, Nat.min_eq_left hcond.1.2]
                have hm_eq : (m : ℤ) = ((m / 2 ^ s.toNat : Nat) : ℤ) * ((2 ^ s.toNat : Nat) : ℤ) := by
                  have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmp)
                  exact_mod_cast this.symm
                have hmul_mod : (vx * ((2 ^ s.toNat : Nat) : ℤ)) % (m : ℤ) =
                    ((vx % ((m / 2 ^ s.toNat : Nat) : ℤ)) * ((2 ^ s.toNat : Nat) : ℤ)) % (m : ℤ) := by
                  have hq := Int.mul_ediv_add_emod vx ((m / 2 ^ s.toNat : Nat) : ℤ)
                  have h1 : vx * ((2 ^ s.toNat : Nat) : ℤ) =
                      (vx / ((m / 2 ^ s.toNat : Nat) : ℤ)) * (m : ℤ) +
                      (vx % ((m / 2 ^ s.toNat : Nat) : ℤ)) * ((2 ^ s.toNat : Nat) : ℤ) := by
                    calc vx * ((2 ^ s.toNat : Nat) : ℤ)
                        = (((m / 2 ^ s.toNat : Nat) : ℤ) * (vx / ((m / 2 ^ s.toNat : Nat) : ℤ)) +
                            vx % ((m / 2 ^ s.toNat : Nat) : ℤ)) * ((2 ^ s.toNat : Nat) : ℤ) := by rw [hq]
                      _ = (vx / ((m / 2 ^ s.toNat : Nat) : ℤ)) * (((m / 2 ^ s.toNat : Nat) : ℤ) * ((2 ^ s.toNat : Nat) : ℤ)) +
                            (vx % ((m / 2 ^ s.toNat : Nat) : ℤ)) * ((2 ^ s.toNat : Nat) : ℤ) := by ring
                      _ = _ := by rw [← hm_eq]
                  rw [h1, Int.mul_add_emod_self_right]
                rw [hrx] at hmul_mod
                exact hmul_mod
          | _ => dsimp only at h; cases h
        | _ => dsimp only at h; cases h
      | app3 f c a b =>
        cases f with
        | selp =>
          dsimp only at h
          cases ha : evalPureTidModGo fuel m t a with
          | none => rw [ha] at h; cases h
          | some rx =>
            cases hb : evalPureTidModGo fuel m t b with
            | none => rw [ha, hb] at h; cases h
            | some ry =>
              rw [ha, hb] at h; dsimp only at h
              split_ifs at h with hxy
              injection h with hr; subst hr
              have hxy' : rx = ry := beq_iff_eq.mp hxy; subst hxy'
              simp only [SymTerm.evalVal] at hev
              cases hcv : c.evalVal env M₀ with
              | none => rw [hcv] at hev; cases hev
              | some vc =>
                rw [hcv] at hev; simp only [Option.bind_eq_bind, Option.bind_some] at hev
                split_ifs at hev
                · exact ih ha hev
                · exact ih hb hev
        | _ => dsimp only at h; cases h
      | _ => dsimp only at h; cases h

/-- Syntactically 0/1-valued predicate terms (`setp`, `zcmp`, `pbin`, or `pnot` thereof). -/
def isBool01Term : SymTerm → Bool
  | .const 0 | .const 1 => true
  | .app2 (.setp _ _) _ _ | .app2 (.zcmp _) _ _ | .app2 (.pbin _) _ _ => true
  | .app1 .pnot x => isBool01Term x
  | _ => false

private theorem scratch_run_pred_01 (i : Instr) (d : Nat) (vs : List (Val 𝕜)) {v : Val 𝕜}
    (h : Scratch.run i .pred d vs = some v) : v = .int 0 ∨ v = .int 1 := by
  unfold Scratch.run at h
  cases hx : exec Scratch.launch 0 i (Scratch.thread vs) Scratch.shared with
  | next th _ =>
    rw [hx] at h; injection h with hv; subst hv
    by_cases hp : th.regs.pred d <;> simp [hp]
  | _ => rw [hx] at h; cases h

private theorem evalVal_isBool01Term {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {x : SymTerm} {v : Val 𝕜}, isBool01Term x = true → x.evalVal env M₀ = some v → v = .int 0 ∨ v = .int 1 := by
  intro x
  induction x with
  | const c =>
    intro v hx h
    simp only [SymTerm.evalVal, Option.some.injEq] at h; subst h
    cases c with
    | ofNat n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ n' =>
        cases n' with
        | zero => exact Or.inr rfl
        | succ _ => cases hx
    | negSucc _ => cases hx
  | var _ | unknown | app3 _ _ _ _ => intro _ hx; cases hx
  | app1 f a iha =>
    intro v hx h
    cases f with
    | pnot =>
      cases hav : a.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, hav] at h
      | some va =>
        have hva01 := iha hx hav
        rcases hva01 with rfl | rfl <;>
          (simp only [SymTerm.evalVal, hav, Option.bind_eq_bind, Option.bind_some,
            Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Option.map_some, Option.some.injEq] at h; subst h; simp)
    | _ => cases hx
  | app2 f a b _ _ =>
    intro v hx h
    cases f with
    | setp c ty =>
      cases hav : a.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, hav] at h
      | some va =>
        cases hbv : b.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, hav, hbv] at h
        | some vb =>
          simp only [SymTerm.evalVal, hav, hbv, Option.bind_eq_bind, Option.bind_some] at h
          cases va with
          | int za =>
            cases vb with
            | int zb =>
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_some, Option.some.injEq] at h
              subst h; split_ifs <;> simp
            | num _ _ | pair _ _ =>
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.instr] at h
              exact scratch_run_pred_01 _ _ _ h
          | num _ _ | pair _ _ =>
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.instr] at h
            exact scratch_run_pred_01 _ _ _ h
    | zcmp c =>
      cases hav : a.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, hav] at h
      | some va =>
        cases hbv : b.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, hav, hbv] at h
        | some vb =>
          simp only [SymTerm.evalVal, hav, hbv, Option.bind_eq_bind, Option.bind_some] at h
          cases va with
          | int za =>
            cases vb with
            | int zb =>
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_some, Option.some.injEq] at h
              subst h; split_ifs <;> simp
            | num _ _ | pair _ _ =>
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte] at h
              cases h
          | num _ _ | pair _ _ =>
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte] at h
            cases h
    | pbin c =>
      cases hav : a.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, hav] at h
      | some va =>
        cases hbv : b.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, hav, hbv] at h
        | some vb =>
          simp only [SymTerm.evalVal, hav, hbv, Option.bind_eq_bind, Option.bind_some] at h
          cases va with
          | int za =>
            cases vb with
            | int zb =>
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_some, Option.some.injEq] at h
              subst h; split_ifs <;> simp
            | num _ _ | pair _ _ =>
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.instr] at h
              exact scratch_run_pred_01 _ _ _ h
          | num _ _ | pair _ _ =>
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.instr] at h
            exact scratch_run_pred_01 _ _ _ h
    | _ => cases hx

private theorem evalInt_pnot_pbin_or_td {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (ha01 : isBool01Term a = true) (hb01 : isBool01Term b = true)
    (h : evalInt env M₀ (.app1 .pnot (.app2 (.pbin .or) a b)) = some 1) :
    evalInt env M₀ (.app1 .pnot a) = some 1 ∧ evalInt env M₀ (.app1 .pnot b) = some 1 := by
  unfold evalInt at h ⊢
  cases ha : a.evalVal env M₀ with
  | none => simp [SymTerm.evalVal, ha] at h
  | some va =>
    cases hb : b.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, ha, hb] at h
    | some vb =>
      rcases evalVal_isBool01Term ha01 ha with rfl | rfl <;>
        rcases evalVal_isBool01Term hb01 hb with rfl | rfl <;>
        simp [SymTerm.evalVal, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval, Fn1.evalVal, Fn1.isData, Fn1.eval] at h ⊢

/-- Helper for `pureTidAllowed` under a leading `pnot` (De Morgan on `pbin .or` of 0/1 predicates). -/
def pureTidAllowedNeg (x : SymTerm) (t : Nat) : Bool :=
  match x with
  | .app2 (.pbin .or) a b =>
    if isBool01Term a && isBool01Term b then
      pureTidAllowedNeg a t && pureTidAllowedNeg b t
    else
      match evalPureTidGo 64 t (.app1 .pnot x) with
      | some z => z == 1
      | none => true
  | _ =>
    match evalPureTidGo 64 t (.app1 .pnot x) with
    | some z => z == 1
    | none => true

/-- Whether thread `t` satisfies every pure-`tid` conjunct of guard `g` (returns `true` on any
non-pure-`tid` conjunct; structural in `g`, reducible in `decide`). -/
def pureTidAllowed (g : SymTerm) (t : Nat) : Bool :=
  match g with
  | .app2 (.pbin .and) a b => pureTidAllowed a t && pureTidAllowed b t
  | .app1 .pnot x => pureTidAllowedNeg x t
  | c =>
    match evalPureTidGo 64 t c with
    | some z => z == 1
    | none => true

private theorem pureTidAllowed_leaf_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) {c : SymTerm} (hc : evalInt env M₀ c = some 1) :
    (match evalPureTidGo 64 t c with | some z => z == 1 | none => true) = true := by
  cases hp : evalPureTidGo 64 t c with
  | none => rfl
  | some z =>
    have hv := evalPureTidGo_sound (M₀ := M₀) htid hp
    rw [hv] at hc
    have hz : z = 1 := Option.some.inj hc
    simp [hz]

private theorem pureTidAllowedNeg_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) :
    ∀ {x : SymTerm}, evalInt env M₀ (.app1 .pnot x) = some 1 → pureTidAllowedNeg x t = true := by
  intro x hx
  induction x with
  | app2 f a b iha ihb =>
    cases f with
    | pbin op =>
      cases op with
      | or =>
        simp only [pureTidAllowedNeg]
        split_ifs with h01
        · obtain ⟨ha01, hb01⟩ := Bool.and_eq_true_iff.mp h01
          obtain ⟨ha, hb⟩ := evalInt_pnot_pbin_or_td ha01 hb01 hx
          simp only [Bool.and_eq_true]
          exact ⟨iha ha, ihb hb⟩
        · exact pureTidAllowed_leaf_sound htid hx
      | and | xor => exact pureTidAllowed_leaf_sound htid hx
    | _ => exact pureTidAllowed_leaf_sound htid hx
  | _ => exact pureTidAllowed_leaf_sound htid hx

theorem pureTidAllowed_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) :
    ∀ {g : SymTerm}, evalInt env M₀ g = some 1 → pureTidAllowed g t = true := by
  intro g hg
  induction g with
  | app1 f x _ =>
    cases f with
    | pnot => exact pureTidAllowedNeg_sound htid hg
    | _ => exact pureTidAllowed_leaf_sound htid hg
  | app2 f a b iha ihb =>
    cases f with
    | pbin op =>
      cases op with
      | and =>
        obtain ⟨ha, hb⟩ := evalInt_pbin_and_td hg
        simp only [pureTidAllowed, Bool.and_eq_true]
        exact ⟨iha ha, ihb hb⟩
      | or | xor => exact pureTidAllowed_leaf_sound htid hg
    | _ => exact pureTidAllowed_leaf_sound htid hg
  | _ => exact pureTidAllowed_leaf_sound htid hg

/-- Whether `SymTerm` contains neither `Var.iter _` nor `Var.accessPart` (invariant under
`(p, iters)` changes within the same CTA thread `t`). -/
def noIterOrPartVar : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.iter _) | .var .accessPart => false
  | .var _ => true
  | .app1 _ a => noIterOrPartVar a
  | .app2 _ a b => noIterOrPartVar a && noIterOrPartVar b
  | .app3 f a b c => isNoEnvFn3 f && noIterOrPartVar a && noIterOrPartVar b && noIterOrPartVar c

theorem evalVal_noIterOrPartVar {env₁ env₂ : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (henv : ∀ v, (∀ d, v ≠ .iter d) → v ≠ .accessPart → env₁ v = env₂ v) :
    ∀ {x : SymTerm}, noIterOrPartVar x = true → x.evalVal env₁ M₀ = x.evalVal env₂ M₀ := by
  intro x
  induction x with
  | const _ | unknown => intro _; rfl
  | var v =>
    intro h
    cases v with
    | iter _ | accessPart => cases h
    | _ => exact henv _ (fun _ hc => by cases hc) (fun hc => by cases hc)
  | app1 f a iha =>
    intro h
    simp only [noIterOrPartVar] at h
    simp only [SymTerm.evalVal, iha h]
  | app2 f a b iha ihb =>
    intro h
    simp only [noIterOrPartVar, Bool.and_eq_true] at h
    have heqa := iha h.1
    have heqb := ihb h.2
    simp only [SymTerm.evalVal, heqa, heqb]
    cases a.evalVal env₂ M₀ with
    | none => rfl
    | some u =>
      cases b.evalVal env₂ M₀ with
      | none => rfl
      | some v =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases f with
        | initElem tr w =>
          cases u <;> cases v <;> try rfl
          simp only [Fn2.evalVal, TensorRef.cell]
          have h1 : ∀ (v : Var), (∀ d, v ≠ .iter d) → v ≠ .accessPart → env₁ v = env₂ v := henv
          cases tr with
          | tmap idx =>
            simp only [h1 (.tmapBase idx) (fun _ h => by cases h) (fun h => by cases h),
              h1 (.tmapStride idx 1) (fun _ h => by cases h) (fun h => by cases h)]
          | ptr p ss =>
            cases ss with
            | nil => simp only [h1 (.param p .w64) (fun _ h => by cases h) (fun h => by cases h)]
            | cons s1 tl =>
              cases tl with
              | nil => rfl
              | cons s2 tl2 =>
                cases tl2 with
                | nil =>
                  simp only [h1 (.param p .w64) (fun _ h => by cases h) (fun h => by cases h),
                    h1 (.param s1 .w32) (fun _ h => by cases h) (fun h => by cases h),
                    h1 (.param s2 .w32) (fun _ h => by cases h) (fun h => by cases h)]
                | cons _ _ => rfl
        | carried s c i =>
          cases u <;> cases v <;> try rfl
          exact henv _ (fun _ h => by cases h) (fun h => by cases h)
        | cutValue s w =>
          cases u <;> cases v <;> try rfl
          exact henv _ (fun _ h => by cases h) (fun h => by cases h)
        | readOf g s j =>
          cases u <;> cases v <;> try rfl
          exact henv _ (fun _ h => by cases h) (fun h => by cases h)
        | _ => cases u <;> cases v <;> rfl
  | app3 f a b c iha ihb ihc =>
    intro h
    simp only [noIterOrPartVar, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    have heqa := iha ha; have heqb := ihb hb; have heqc := ihc hc
    cases f with
    | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ => simp [isNoEnvFn3] at hf
    | selp => simp only [SymTerm.evalVal, heqa, heqb, heqc]
    | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [SymTerm.evalVal, heqa, heqb, heqc]

/-- Collect negated conjuncts under a leading `pnot` via De Morgan (`!(a || b) ↦ !a ∧ !b` for 0/1 predicates). -/
def guardConjunctsNeg : SymTerm → List SymTerm
  | .app2 (.pbin .or) a b =>
    if isBool01Term a && isBool01Term b then guardConjunctsNeg a ++ guardConjunctsNeg b
    else [.app1 .pnot (.app2 (.pbin .or) a b)]
  | x => [.app1 .pnot x]

/-- Collect all leaf conjuncts of a `pbin .and` / De Morgan `pnot (pbin .or)` tree (structural). -/
def guardConjuncts : SymTerm → List SymTerm
  | .app2 (.pbin .and) a b => guardConjuncts a ++ guardConjuncts b
  | .app1 .pnot x => guardConjunctsNeg x
  | g => [g]

private theorem evalInt_guardConjunctsNeg {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {x : SymTerm}, evalInt env M₀ (.app1 .pnot x) = some 1 →
      ∀ c ∈ guardConjunctsNeg x, evalInt env M₀ c = some 1 := by
  intro x hx
  induction x with
  | app2 f a b iha ihb =>
    cases f with
    | pbin op =>
      cases op with
      | or =>
        intro c hc
        simp only [guardConjunctsNeg] at hc
        split_ifs at hc with h01
        · obtain ⟨ha01, hb01⟩ := Bool.and_eq_true_iff.mp h01
          obtain ⟨ha, hb⟩ := evalInt_pnot_pbin_or_td ha01 hb01 hx
          rcases List.mem_append.mp hc with h1 | h2
          · exact iha ha c h1
          · exact ihb hb c h2
        · simp only [List.mem_singleton] at hc; subst hc; exact hx
      | and | xor =>
        intro c hc; simp only [guardConjunctsNeg, List.mem_singleton] at hc; subst hc; exact hx
    | _ =>
      intro c hc; simp only [guardConjunctsNeg, List.mem_singleton] at hc; subst hc; exact hx
  | _ =>
    intro c hc; simp only [guardConjunctsNeg, List.mem_singleton] at hc; subst hc; exact hx

theorem evalInt_guardConjuncts {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {g : SymTerm}, evalInt env M₀ g = some 1 →
      ∀ c ∈ guardConjuncts g, evalInt env M₀ c = some 1 := by
  intro g hg
  induction g with
  | app1 f x _ =>
    cases f with
    | pnot => exact evalInt_guardConjunctsNeg hg
    | _ => intro c hc; simp only [guardConjuncts, List.mem_singleton] at hc; subst hc; exact hg
  | app2 f a b iha ihb =>
    cases f with
    | pbin op =>
      cases op with
      | and =>
        obtain ⟨ha, hb⟩ := evalInt_pbin_and_td hg
        intro c hc
        simp only [guardConjuncts, List.mem_append] at hc
        rcases hc with h1 | h2
        · exact iha ha c h1
        · exact ihb hb c h2
      | or | xor =>
        intro c hc; simp only [guardConjuncts, List.mem_singleton] at hc; subst hc; exact hg
    | _ =>
      intro c hc; simp only [guardConjuncts, List.mem_singleton] at hc; subst hc; exact hg
  | _ =>
    intro c hc; simp only [guardConjuncts, List.mem_singleton] at hc; subst hc; exact hg

/-- Whether `g₁` and `g₂` contain complementary `noIterOrPartVar` atoms `p` and `pnot p`
(contradictory whenever evaluated in the same CTA thread `t₁ = t₂`). -/
def guardsContradictSameTid (g₁ g₂ : SymTerm) : Bool :=
  let cs₁ := guardConjuncts g₁
  let cs₂ := guardConjuncts g₂
  cs₁.any (fun p => noIterOrPartVar p && cs₂.any (fun q => symTermEq q (.app1 .pnot p))) ||
  cs₂.any (fun p => noIterOrPartVar p && cs₁.any (fun q => symTermEq q (.app1 .pnot p)))

private theorem evalInt_pnot_contradict {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {p : SymTerm}
    (h1 : evalInt env M₀ p = some 1) (h2 : evalInt env M₀ (.app1 .pnot p) = some 1) : False := by
  unfold evalInt at h1 h2
  cases hv : p.evalVal env M₀ with
  | none => rw [hv] at h1; cases h1
  | some v =>
    rw [hv] at h1
    cases v with
    | int z =>
      simp only [Option.some.injEq] at h1; subst h1
      simp [SymTerm.evalVal, hv, Fn1.evalVal, Fn1.isData, Fn1.eval] at h2
    | num _ _ | pair _ _ => cases h1

theorem guardsContradictSameTid_sound {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p₁ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)} {g₁ g₂ : SymTerm}
    (hcon : guardsContradictSameTid g₁ g₂ = true)
    (h1 : HoldsIn (accessValEnv cuts L cid t p₁ it₁) M₀ g₁)
    (h2 : HoldsIn (accessValEnv cuts L cid t p₂ it₂) M₀ g₂) : False := by
  have henv : ∀ v, (∀ d, v ≠ .iter d) → v ≠ .accessPart →
      accessValEnv cuts L cid t p₁ it₁ v = accessValEnv cuts L cid t p₂ it₂ v := by
    intro v hni hnp
    cases v with
    | iter d => exact absurd rfl (hni d)
    | accessPart => exact absurd rfl hnp
    | _ => rfl
  have hev1 : evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ g₁ = some 1 := by
    unfold evalInt; rw [h1]
  have hev2 : evalInt (accessValEnv cuts L cid t p₂ it₂) M₀ g₂ = some 1 := by
    unfold evalInt; rw [h2]
  simp only [guardsContradictSameTid, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hcon
  rcases hcon with ⟨p, hp1, hnp, q, hq2, hqeq⟩ | ⟨p, hp2, hnp, q, hq1, hqeq⟩
  · have hq : q = .app1 .pnot p := (symTermEq_iff _ _).mp hqeq
    subst hq
    have hp_val1 := evalInt_guardConjuncts hev1 p hp1
    have hnot_val2 := evalInt_guardConjuncts hev2 (.app1 .pnot p) hq2
    have hpeq : evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ p =
        evalInt (accessValEnv cuts L cid t p₂ it₂) M₀ p := by
      unfold evalInt; rw [evalVal_noIterOrPartVar henv hnp]
    rw [hpeq] at hp_val1
    exact evalInt_pnot_contradict hp_val1 hnot_val2
  · have hq : q = .app1 .pnot p := (symTermEq_iff _ _).mp hqeq
    subst hq
    have hp_val2 := evalInt_guardConjuncts hev2 p hp2
    have hnot_val1 := evalInt_guardConjuncts hev1 (.app1 .pnot p) hq1
    have hpeq : evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ p =
        evalInt (accessValEnv cuts L cid t p₂ it₂) M₀ p := by
      unfold evalInt; rw [evalVal_noIterOrPartVar henv hnp]
    rw [← hpeq] at hp_val2
    exact evalInt_pnot_contradict hp_val2 hnot_val1

/-! ## 2. General Interval Abstract Interpretation (`evalIntervalGo`) -/

/-- Exact min/max image of a pure integer function `f` over `[lo, lo + n]`. -/
def rangeImageGo (f : ℤ → Option ℤ) (lo : ℤ) : Nat → Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | 0, acc => acc
  | n + 1, acc =>
    match f (lo + (n : ℤ)) with
    | none => none
    | some y =>
      let acc' := match acc with
        | none => some (y, y)
        | some (mn, mx) => some (min mn y, max mx y)
      rangeImageGo f lo n acc'

private theorem rangeImageGo_sound {f : ℤ → Option ℤ} {lo : ℤ} :
    ∀ {n : Nat} {acc res : ℤ × ℤ},
      rangeImageGo f lo n (some acc) = some res →
      (res.1 ≤ acc.1 ∧ acc.2 ≤ res.2) ∧
      (∀ k < n, ∀ y, f (lo + (k : ℤ)) = some y → res.1 ≤ y ∧ y ≤ res.2) := by
  intro n
  induction n with
  | zero =>
    intro acc res h
    simp only [rangeImageGo, Option.some.injEq] at h; subst h
    exact ⟨⟨le_refl _, le_refl _⟩, fun k hk => by omega⟩
  | succ n ih =>
    intro acc res h
    simp only [rangeImageGo] at h
    cases hf : f (lo + (n : ℤ)) with
    | none => rw [hf] at h; cases h
    | some yn =>
      rw [hf] at h
      obtain ⟨⟨hlo, hhi⟩, hlt⟩ := ih h
      refine ⟨⟨le_trans hlo (min_le_left _ _), le_trans (le_max_left _ _) hhi⟩, ?_⟩
      intro k hk y hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
      · exact hlt k hkn y hy
      · rw [hf] at hy; injection hy with hyeq; subst hyeq
        exact ⟨le_trans hlo (min_le_right _ _), le_trans (le_max_right _ _) hhi⟩

theorem rangeImage_sound {f : ℤ → Option ℤ} {lo hi : ℤ} {res : ℤ × ℤ}
    (hle : lo ≤ hi)
    (himg : rangeImageGo f lo ((hi - lo).toNat + 1) none = some res) :
    ∀ {x y : ℤ}, lo ≤ x → x ≤ hi → f x = some y → res.1 ≤ y ∧ y ≤ res.2 := by
  intro x y hx1 hx2 hfx
  simp only [rangeImageGo] at himg
  cases hfTop : f (lo + ((hi - lo).toNat : ℤ)) with
  | none => rw [hfTop] at himg; cases himg
  | some yTop =>
    rw [hfTop] at himg
    obtain ⟨⟨hlo, hhi⟩, hlt⟩ := rangeImageGo_sound himg
    have hdiff : ((hi - lo).toNat : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
    by_cases htop : x = hi
    · rw [htop] at hfx
      have heq : lo + ((hi - lo).toNat : ℤ) = hi := by omega
      rw [heq] at hfTop; rw [hfTop] at hfx; injection hfx with hy; subst hy
      exact ⟨hlo, hhi⟩
    · have hklt : (x - lo).toNat < (hi - lo).toNat := by omega
      have hkx : lo + ((x - lo).toNat : ℤ) = x := by
        have : ((x - lo).toNat : ℤ) = x - lo := Int.toNat_of_nonneg (by omega)
        omega
      rw [← hkx] at hfx
      exact hlt (x - lo).toNat hklt y hfx

/-- Lookup a term's known `[lo, hi]` interval in a bound list (structural). -/
def lookupBound (e : SymTerm) : List (SymTerm × ℤ × ℤ) → Option (ℤ × ℤ)
  | [] => none
  | (k, lo, hi) :: rest =>
    if symTermEq e k then some (lo, hi) else lookupBound e rest

/-- Small-range exact image helper: runs `rangeImageGo` if `0 ≤ hi - lo ≤ 512`. -/
def smallImage (f : ℤ → Option ℤ) (lo hi : ℤ) : Option (ℤ × ℤ) :=
  if lo ≤ hi && hi - lo ≤ 512 then
    rangeImageGo f lo ((hi - lo).toNat + 1) none
  else none

/-- Power-of-two cap table `2^k` (`k ∈ 4..16`). -/
def pow2CapList : List (Nat × ℤ) :=
  [(4, 16), (5, 32), (6, 64), (7, 128), (8, 256), (9, 512), (10, 1024),
   (11, 2048), (12, 4096), (13, 8192), (14, 16384), (15, 32768), (16, 65536)]

/-- Smallest power-of-two cap `2^k` (`k ∈ 4..16`) strictly above `max hi₁ hi₂`. -/
def pow2Cap (hi₁ hi₂ : ℤ) : Option ℤ :=
  let m := max hi₁ hi₂
  (pow2CapList.find? (fun p => decide (m < p.2))).map (·.2)

private theorem pow2Cap_sound {hi₁ hi₂ cap : ℤ} (h : pow2Cap hi₁ hi₂ = some cap) :
    ∃ k : Nat, cap = (2 : ℤ) ^ k ∧ hi₁ < cap ∧ hi₂ < cap := by
  unfold pow2Cap at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨p, hf, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hlt : max hi₁ hi₂ < p.2 := decide_eq_true_eq.mp (by simpa using List.find?_some hf)
  have hpow : p.2 = (2 : ℤ) ^ p.1 := by
    simp only [pow2CapList, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨p.1, hpow, lt_of_le_of_lt (le_max_left _ _) hlt, lt_of_le_of_lt (le_max_right _ _) hlt⟩

/-- O(1) exact interval transfer for monotonic/affine binary integer ops with constant RHS `c`. -/
def evalIntervalBinConstFast (f : Fn2) (lo hi c : ℤ) : Option (ℤ × ℤ) :=
  match f with
  | .zbin .add .int => some (lo + c, hi + c)
  | .zbin .sub .int => some (lo - c, hi - c)
  | .zbin .mul .int =>
    if 0 ≤ c then some (lo * c, hi * c) else some (hi * c, lo * c)
  | .zbin .emod .int =>
    if 0 < c && 0 ≤ lo && hi < c then some (lo, hi) else none
  | .ibin .add ty =>
    let w : ℤ := 2 ^ ty.width.bits
    if 0 ≤ lo && 0 ≤ c && hi + c < w then some (lo + c, hi + c)
    else if 0 ≤ lo && 0 ≤ c && hi < w && c < w && w ≤ lo + c && hi + c < 2 * w then
      some (lo + c - w, hi + c - w)
    else none
  | .shl ty =>
    let w : ℤ := 2 ^ ty.width.bits
    if 0 ≤ lo && 0 ≤ c && c.toNat ≤ ty.width.bits then
      let p : ℤ := 2 ^ c.toNat
      if hi * p < w then some (lo * p, hi * p) else none
    else none
  | .shr ty =>
    let w : ℤ := 2 ^ ty.width.bits
    let half : ℤ := 2 ^ (ty.width.bits - 1)
    if 0 ≤ lo && 0 ≤ c && c.toNat ≤ ty.width.bits &&
       (if ty.basic == .s then hi < half else hi < w) then
      let p : ℤ := 2 ^ c.toNat
      some (lo / p, hi / p)
    else none
  | _ => none

/-- Fast interval transfer for a pure binary integer op with constant RHS `c`: tries O(1) exact
rules first, then small-range exact image (`smallImage`), then coarse large-range bounds. -/
def evalIntervalBinConst (f : Fn2) (lo hi c : ℤ) : Option (ℤ × ℤ) :=
  match evalIntervalBinConstFast f lo hi c with
  | some res => some res
  | none =>
    match smallImage (fun x => f.eval x c) lo hi with
    | some res => some res
    | none =>
      match f with
      | .zbin .emod .int => if 0 < c then some (0, c - 1) else none
      | .ibin .and ty =>
        let w : ℤ := 2 ^ ty.width.bits
        if 0 ≤ lo && hi < w && 0 ≤ c && c < w then some (0, min hi c) else none
      | .ibin .rem ty =>
        if 0 ≤ lo && ty.basic == .u && 0 < c && c < 2 ^ ty.width.bits then some (0, c - 1) else none
      | _ => none

/-- Fast interval transfer for a pure binary integer op with two interval operands. -/
def evalIntervalBinPair (f : Fn2) (lo₁ hi₁ lo₂ hi₂ : ℤ) : Option (ℤ × ℤ) :=
  match f with
  | .zbin .add .int => some (lo₁ + lo₂, hi₁ + hi₂)
  | .zbin .sub .int => some (lo₁ - hi₂, hi₁ - lo₂)
  | .zbin .mul .int =>
    if 0 ≤ lo₁ && 0 ≤ lo₂ then some (lo₁ * lo₂, hi₁ * hi₂) else none
  | .ibin .add ty =>
    let w : ℤ := 2 ^ ty.width.bits
    if 0 ≤ lo₁ && 0 ≤ lo₂ && hi₁ + hi₂ < w then some (lo₁ + lo₂, hi₁ + hi₂) else none
  | .ibin .sub ty =>
    let w : ℤ := 2 ^ ty.width.bits
    if 0 ≤ lo₁ && 0 ≤ lo₂ && hi₁ < w && hi₂ < w && lo₁ ≥ hi₂ then
      some (lo₁ - hi₂, hi₁ - lo₂)
    else none
  | .ibin .xor ty =>
    let w : ℤ := 2 ^ ty.width.bits
    if 0 ≤ lo₁ && 0 ≤ lo₂ && hi₁ < w && hi₂ < w then
      match pow2Cap hi₁ hi₂ with
      | some cap => if cap ≤ w then some (0, cap - 1) else none
      | none => none
    else none
  | .ibin .or ty =>
    let w : ℤ := 2 ^ ty.width.bits
    if 0 ≤ lo₁ && 0 ≤ lo₂ && hi₁ + hi₂ < w then
      some (max lo₁ lo₂, hi₁ + hi₂)
    else none
  | _ => none

/-- Quick syntactic filter: whether `e` is a pure-`tid` integer expression (so `evalPureTidGo` can
compute its exact image over `0..ntid-1`). -/
def isPureTidExpr : SymTerm → Bool
  | .const _ => true
  | .var .tid => true
  | .var _ | .unknown => false
  | .app1 f a => isPureIntFn1 f && isPureTidExpr a
  | .app2 f a b => isPureIntFn2 f && isPureTidExpr a && isPureTidExpr b
  | .app3 .selp c a b => isPureTidExpr c && isPureTidExpr a && isPureTidExpr b
  | .app3 f a b c => isPureIntFn3 f && isPureTidExpr a && isPureTidExpr b && isPureTidExpr c

/-- Exact `[min, max]` interval over all `t ∈ 0..ntid-1` for any pure-`tid` expression `e`. -/
def evalPureTidInterval (ntid : Nat) (e : SymTerm) : Option (ℤ × ℤ) :=
  if ntid == 0 || !isPureTidExpr e then none
  else
    let rec go : List Nat → Option (ℤ × ℤ) → Option (ℤ × ℤ)
      | [], acc => acc
      | t :: ts, acc =>
        match evalPureTidGo 64 t e with
        | none => none
        | some z =>
          let acc' := match acc with
            | none => some (z, z)
            | some (lo, hi) => some (min lo z, max hi z)
          go ts acc'
    go (List.range ntid) none

private theorem evalPureTidInterval_go_sound {e : SymTerm} :
    ∀ (ts : List Nat) (acc : Option (ℤ × ℤ)) (lo hi : ℤ),
      evalPureTidInterval.go e ts acc = some (lo, hi) →
      (∀ t ∈ ts, ∃ z, evalPureTidGo 64 t e = some z ∧ lo ≤ z ∧ z ≤ hi) ∧
      (∀ lo₀ hi₀, acc = some (lo₀, hi₀) → lo ≤ lo₀ ∧ hi₀ ≤ hi)
  | [], acc, lo, hi, h => by
    simp only [evalPureTidInterval.go] at h
    exact ⟨(fun _ hm => by cases hm), (fun lo₀ hi₀ ha => by rw [ha] at h; injection h with heq; injection heq with h1 h2; subst h1; subst h2; exact ⟨le_refl _, le_refl _⟩)⟩
  | t :: ts, acc, lo, hi, h => by
    simp only [evalPureTidInterval.go] at h
    cases hp : evalPureTidGo 64 t e with
    | none => rw [hp] at h; cases h
    | some z =>
      rw [hp] at h
      cases acc with
      | none =>
        have ⟨hrest, hacc⟩ := evalPureTidInterval_go_sound ts (some (z, z)) lo hi h
        have ⟨hz1, hz2⟩ := hacc z z rfl
        refine ⟨fun t' ht' => ?_, fun _ _ ha => by cases ha⟩
        rcases List.mem_cons.mp ht' with rfl | hmem
        · exact ⟨z, hp, hz1, hz2⟩
        · exact hrest t' hmem
      | some p =>
        rcases p with ⟨lo₀, hi₀⟩
        have ⟨hrest, hacc⟩ := evalPureTidInterval_go_sound ts (some (min lo₀ z, max hi₀ z)) lo hi h
        have ⟨hm1, hm2⟩ := hacc (min lo₀ z) (max hi₀ z) rfl
        refine ⟨fun t' ht' => ?_, fun lo' hi' ha => ?_⟩
        · rcases List.mem_cons.mp ht' with rfl | hmem
          · exact ⟨z, hp, le_trans hm1 (min_le_right _ _), le_trans (le_max_right _ _) hm2⟩
          · exact hrest t' hmem
        · injection ha with hp'; injection hp' with h1 h2; subst h1; subst h2
          exact ⟨le_trans hm1 (min_le_left _ _), le_trans (le_max_left _ _) hm2⟩

private theorem evalPureTidInterval_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {ntid : Nat}
    (htid : ∃ t < ntid, env .tid = some (.int t))
    {e : SymTerm} {lo hi : ℤ} {v : Val 𝕜}
    (h : evalPureTidInterval ntid e = some (lo, hi))
    (hev : e.evalVal env M₀ = some v) :
    ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  unfold evalPureTidInterval at h
  split_ifs at h with hc
  obtain ⟨t, ht, hteq⟩ := htid
  have ⟨hmem, _⟩ := evalPureTidInterval_go_sound (List.range ntid) none lo hi h
  obtain ⟨z, hp, hlo, hhi⟩ := hmem t (List.mem_range.mpr ht)
  have hv := evalPureTidGo_sound (M₀ := M₀) hteq hp
  unfold evalInt at hv; rw [hev] at hv
  cases v with
  | int z' => simp only [Option.some.injEq] at hv; subst hv; exact ⟨z', rfl, hlo, hhi⟩
  | num _ _ | pair _ _ => cases hv

/-- Quick syntactic filter: whether every non-`x` leaf of `e` is a constant and all ops are pure int. -/
def isPureSubstExpr (x : SymTerm) : SymTerm → Bool
  | .const _ => true
  | e@(.var _) => symTermEq e x
  | .unknown => false
  | e@(.app1 f a) => symTermEq e x || (isPureIntFn1 f && isPureSubstExpr x a)
  | e@(.app2 f a b) => symTermEq e x || (isPureIntFn2 f && isPureSubstExpr x a && isPureSubstExpr x b)
  | e@(.app3 .selp c a b) => symTermEq e x || (isPureSubstExpr x c && isPureSubstExpr x a && isPureSubstExpr x b)
  | e@(.app3 f a b c) => symTermEq e x || (isPureIntFn3 f && isPureSubstExpr x a && isPureSubstExpr x b && isPureSubstExpr x c)

/-- Fuel-bounded pure integer evaluator substituting a single subterm `x ↦ v`. -/
def evalWithSubstGo : Nat → SymTerm → ℤ → SymTerm → Option ℤ
  | 0, _, _, _ => none
  | fuel + 1, x, v, e =>
    if symTermEq e x then some v
    else match e with
    | .const c => some c
    | .var _ | .unknown => none
    | .app1 f a =>
      if isPureIntFn1 f then (evalWithSubstGo fuel x v a).bind f.eval else none
    | .app2 f a b =>
      if isPureIntFn2 f then
        match evalWithSubstGo fuel x v a, evalWithSubstGo fuel x v b with
        | some za, some zb => f.eval za zb
        | _, _ => none
      else none
    | .app3 .selp c a b =>
      match evalWithSubstGo fuel x v c with
      | some 1 => evalWithSubstGo fuel x v a
      | some _ => evalWithSubstGo fuel x v b
      | none => none
    | .app3 f a b c =>
      if isPureIntFn3 f then
        match evalWithSubstGo fuel x v a, evalWithSubstGo fuel x v b, evalWithSubstGo fuel x v c with
        | some za, some zb, some zc => f.eval za zb zc
        | _, _, _ => none
      else none

private theorem evalWithSubstGo_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm} {vx : ℤ}
    (hx : x.evalVal env M₀ = some (.int vx)) :
    ∀ {fuel : Nat} {e : SymTerm} {z : ℤ} {u : Val 𝕜},
      evalWithSubstGo fuel x vx e = some z →
      e.evalVal env M₀ = some u →
      u = .int z := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h _; cases h
  | succ fuel ih =>
    intro e z u h hev
    simp only [evalWithSubstGo] at h
    split_ifs at h with hxeq
    · have h1 := (symTermEq_iff e x).mp hxeq; subst h1
      injection h with hz; subst hz
      rw [hx] at hev; injection hev with hu; exact hu.symm
    · cases e with
      | const c =>
        injection h with hz; subst hz; simp [SymTerm.evalVal] at hev; exact hev.symm
      | var _ | unknown => cases h
      | app1 f a =>
        dsimp only at h; split_ifs at h with hf
        cases ha : evalWithSubstGo fuel x vx a with
        | none => rw [ha] at h; cases h
        | some za =>
          rw [ha] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
          cases hva : a.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, hva] at hev
          | some va =>
            have hv := ih ha hva; subst hv
            simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
              fn1_evalVal_pureInt M₀ hf za, h, Option.map_some, Option.some.injEq] at hev
            exact hev.symm
      | app2 f a b =>
        dsimp only at h; split_ifs at h with hf
        cases ha : evalWithSubstGo fuel x vx a with
        | none => rw [ha] at h; cases h
        | some za =>
          cases hb : evalWithSubstGo fuel x vx b with
          | none => rw [ha, hb] at h; cases h
          | some zb =>
            rw [ha, hb] at h
            cases hva : a.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva] at hev
            | some va =>
              cases hvb : b.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva, hvb] at hev
              | some vb =>
                have h1 := ih ha hva; subst h1
                have h2 := ih hb hvb; subst h2
                simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                  fn2_evalVal_pureInt env M₀ hf za zb, h, Option.map_some, Option.some.injEq] at hev
                exact hev.symm
      | app3 f a b c =>
        cases f with
        | selp =>
          dsimp only at h
          cases hc : evalWithSubstGo fuel x vx a with
          | none => rw [hc] at h; cases h
          | some zc =>
            rw [hc] at h
            cases hva : a.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva] at hev
            | some va =>
              have h1 := ih hc hva; subst h1
              simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some] at hev
              by_cases hzc : zc = 1
              · subst hzc; simp only [↓reduceIte] at hev; exact ih h hev
              · simp only [Val.int.injEq, hzc, ↓reduceIte] at hev
                cases zc with
                | ofNat n =>
                  cases n with
                  | zero => exact ih h hev
                  | succ n' =>
                    cases n' with
                    | zero => exact absurd rfl hzc
                    | succ _ => exact ih h hev
                | negSucc _ => exact ih h hev
        | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ =>
          simp [isPureIntFn3] at h
        | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
          dsimp only at h; split_ifs at h with hf
          cases ha : evalWithSubstGo fuel x vx a with
          | none => rw [ha] at h; cases h
          | some za =>
            cases hb : evalWithSubstGo fuel x vx b with
            | none => rw [ha, hb] at h; cases h
            | some zb =>
              cases hc : evalWithSubstGo fuel x vx c with
              | none => rw [ha, hb, hc] at h; cases h
              | some zc =>
                rw [ha, hb, hc] at h
                cases hva : a.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva] at hev
                | some va =>
                  cases hvb : b.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva, hvb] at hev
                  | some vb =>
                    cases hvc : c.evalVal env M₀ with
                    | none => simp [SymTerm.evalVal, hva, hvb, hvc] at hev
                    | some vc =>
                      have h1 := ih ha hva; subst h1
                      have h2 := ih hb hvb; subst h2
                      have h3 := ih hc hvc; subst h3
                      simp only [SymTerm.evalVal, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some,
                        fn3_evalVal_pureInt hf za zb zc, h, Option.map_some, Option.some.injEq] at hev
                      exact hev.symm

private theorem evalWithSubstGo_sound_none {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm} {vx : ℤ}
    (hx : x.evalVal env M₀ = none) :
    ∀ {fuel : Nat} {e : SymTerm} {z : ℤ} {u : Val 𝕜},
      evalWithSubstGo fuel x vx e = some z →
      e.evalVal env M₀ = some u →
      u = .int z := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h _; cases h
  | succ fuel ih =>
    intro e z u h hev
    simp only [evalWithSubstGo] at h
    split_ifs at h with hxeq
    · have h1 := (symTermEq_iff e x).mp hxeq; subst h1
      rw [hx] at hev; cases hev
    · cases e with
      | const c =>
        injection h with hz; subst hz; simp [SymTerm.evalVal] at hev; exact hev.symm
      | var _ | unknown => cases h
      | app1 f a =>
        dsimp only at h; split_ifs at h with hf
        cases ha : evalWithSubstGo fuel x vx a with
        | none => rw [ha] at h; cases h
        | some za =>
          rw [ha] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
          cases hva : a.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, hva] at hev
          | some va =>
            have hv := ih ha hva; subst hv
            simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
              fn1_evalVal_pureInt M₀ hf za, h, Option.map_some, Option.some.injEq] at hev
            exact hev.symm
      | app2 f a b =>
        dsimp only at h; split_ifs at h with hf
        cases ha : evalWithSubstGo fuel x vx a with
        | none => rw [ha] at h; cases h
        | some za =>
          cases hb : evalWithSubstGo fuel x vx b with
          | none => rw [ha, hb] at h; cases h
          | some zb =>
            rw [ha, hb] at h
            cases hva : a.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva] at hev
            | some va =>
              cases hvb : b.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva, hvb] at hev
              | some vb =>
                have h1 := ih ha hva; subst h1
                have h2 := ih hb hvb; subst h2
                simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                  fn2_evalVal_pureInt env M₀ hf za zb, h, Option.map_some, Option.some.injEq] at hev
                exact hev.symm
      | app3 f a b c =>
        cases f with
        | selp =>
          dsimp only at h
          cases hc : evalWithSubstGo fuel x vx a with
          | none => rw [hc] at h; cases h
          | some zc =>
            rw [hc] at h
            cases hva : a.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva] at hev
            | some va =>
              have h1 := ih hc hva; subst h1
              simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some] at hev
              by_cases hzc : zc = 1
              · subst hzc; simp only [↓reduceIte] at hev; exact ih h hev
              · simp only [Val.int.injEq, hzc, ↓reduceIte] at hev
                cases zc with
                | ofNat n =>
                  cases n with
                  | zero => exact ih h hev
                  | succ n' =>
                    cases n' with
                    | zero => exact absurd rfl hzc
                    | succ _ => exact ih h hev
                | negSucc _ => exact ih h hev
        | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ =>
          simp [isPureIntFn3] at h
        | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
          dsimp only at h; split_ifs at h with hf
          cases ha : evalWithSubstGo fuel x vx a with
          | none => rw [ha] at h; cases h
          | some za =>
            cases hb : evalWithSubstGo fuel x vx b with
            | none => rw [ha, hb] at h; cases h
            | some zb =>
              cases hc : evalWithSubstGo fuel x vx c with
              | none => rw [ha, hb, hc] at h; cases h
              | some zc =>
                rw [ha, hb, hc] at h
                cases hva : a.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva] at hev
                | some va =>
                  cases hvb : b.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva, hvb] at hev
                  | some vb =>
                    cases hvc : c.evalVal env M₀ with
                    | none => simp [SymTerm.evalVal, hva, hvb, hvc] at hev
                    | some vc =>
                      have h1 := ih ha hva; subst h1
                      have h2 := ih hb hvb; subst h2
                      have h3 := ih hc hvc; subst h3
                      simp only [SymTerm.evalVal, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some,
                        fn3_evalVal_pureInt hf za zb zc, h, Option.map_some, Option.some.injEq] at hev
                      exact hev.symm

/-- Exact `[min, max]` interval over all guard-consistent `v ∈ [lo, hi]` for a single bounded subterm `x`. -/
def evalBoundedSubGo (activeG : List SymTerm) (x : SymTerm) (lo : ℤ) (e : SymTerm) :
    List Nat → Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | [], acc => acc
  | k :: ks, acc =>
    let v : ℤ := lo + (k : ℤ)
    if activeG.any (fun c => evalWithSubstGo 64 x v c == some 0) then evalBoundedSubGo activeG x lo e ks acc
    else match evalWithSubstGo 64 x v e with
      | none => none
      | some z =>
        let acc' := match acc with
          | none => some (z, z)
          | some (rlo, rhi) => some (min rlo z, max rhi z)
        evalBoundedSubGo activeG x lo e ks acc'

def evalBoundedSub (gConjs : List SymTerm) (x : SymTerm) (lo hi : ℤ) (e : SymTerm) : Option (ℤ × ℤ) :=
  if 0 ≤ hi - lo && hi - lo ≤ 512 && isPureSubstExpr x e then
    evalBoundedSubGo (gConjs.filter (isPureSubstExpr x)) x lo e (List.range ((hi - lo).toNat + 1)) none
  else none

private theorem evalBoundedSub_go_sound {gConjs : List SymTerm} {x : SymTerm} {lo : ℤ} {e : SymTerm} :
    ∀ (ks : List Nat) (acc : Option (ℤ × ℤ)) (rlo rhi : ℤ),
      evalBoundedSubGo gConjs x lo e ks acc = some (rlo, rhi) →
      (∀ k ∈ ks, gConjs.any (fun c => evalWithSubstGo 64 x (lo + (k : ℤ)) c == some 0) = false →
        ∃ z, evalWithSubstGo 64 x (lo + (k : ℤ)) e = some z ∧ rlo ≤ z ∧ z ≤ rhi) ∧
      (∀ a b, acc = some (a, b) → rlo ≤ a ∧ b ≤ rhi) ∧
      (acc = none → ∃ k ∈ ks, ∃ z, evalWithSubstGo 64 x (lo + (k : ℤ)) e = some z ∧ rlo ≤ z ∧ z ≤ rhi)
  | [], acc, rlo, rhi, h => by
    simp only [evalBoundedSubGo] at h
    exact ⟨(fun _ hm => by cases hm),
      (fun a b ha => by rw [ha] at h; injection h with heq; injection heq with h1 h2; subst h1; subst h2; exact ⟨le_refl _, le_refl _⟩),
      (fun ha => by rw [ha] at h; cases h)⟩
  | k :: ks, acc, rlo, rhi, h => by
    simp only [evalBoundedSubGo] at h
    split_ifs at h with hskip
    · obtain ⟨h1, h2, h3⟩ := evalBoundedSub_go_sound ks acc rlo rhi h
      refine ⟨fun k' hk' hns => ?_, h2, fun ha => ?_⟩
      · rcases List.mem_cons.mp hk' with rfl | hmem
        · rw [hskip] at hns; cases hns
        · exact h1 k' hmem hns
      · obtain ⟨k', hk', z, hz, hz1, hz2⟩ := h3 ha
        exact ⟨k', List.mem_cons_of_mem _ hk', z, hz, hz1, hz2⟩
    · cases hev : evalWithSubstGo 64 x (lo + (k : ℤ)) e with
      | none => rw [hev] at h; cases h
      | some z =>
        rw [hev] at h
        cases acc with
        | none =>
          obtain ⟨h1, h2, _⟩ := evalBoundedSub_go_sound ks (some (z, z)) rlo rhi h
          obtain ⟨hz1, hz2⟩ := h2 z z rfl
          refine ⟨fun k' hk' hns => ?_, (fun _ _ ha => by cases ha), (fun _ => ⟨k, List.mem_cons_self .., z, hev, hz1, hz2⟩)⟩
          rcases List.mem_cons.mp hk' with rfl | hmem
          · exact ⟨z, hev, hz1, hz2⟩
          · exact h1 k' hmem hns
        | some p =>
          rcases p with ⟨a0, b0⟩
          obtain ⟨h1, h2, _⟩ := evalBoundedSub_go_sound ks (some (min a0 z, max b0 z)) rlo rhi h
          obtain ⟨hm1, hm2⟩ := h2 (min a0 z) (max b0 z) rfl
          refine ⟨fun k' hk' hns => ?_, fun a' b' ha => ?_, fun ha => by cases ha⟩
          · rcases List.mem_cons.mp hk' with rfl | hmem
            · exact ⟨z, hev, le_trans hm1 (min_le_right _ _), le_trans (le_max_right _ _) hm2⟩
            · exact h1 k' hmem hns
          · injection ha with hp; injection hp with h1' h2'; subst h1'; subst h2'
            exact ⟨le_trans hm1 (min_le_left _ _), le_trans (le_max_left _ _) hm2⟩

/-- Semantic validity of an interval bound table `bnds` in `(env, M₀)` (directly on `evalVal`). -/
def BoundsValid (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (bnds : List (SymTerm × ℤ × ℤ)) : Prop :=
  ∀ k lo hi, (k, lo, hi) ∈ bnds → ∀ v, k.evalVal env M₀ = some v → ∃ z, v = .int z ∧ lo ≤ z ∧ z ≤ hi

def evalFromSmallBounds (gConjs : List SymTerm) : List (SymTerm × ℤ × ℤ) → SymTerm → Option (ℤ × ℤ)
  | [], _ => none
  | (x, lo, hi) :: rest, e =>
    match evalBoundedSub gConjs x lo hi e with
    | some r => some r
    | none => evalFromSmallBounds gConjs rest e

private theorem evalFromSmallBounds_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {gConjs : List SymTerm} (hg : ∀ c ∈ gConjs, evalInt env M₀ c = some 1) :
    ∀ {bnds : List (SymTerm × ℤ × ℤ)} {e : SymTerm} {rlo rhi : ℤ} {u : Val 𝕜},
      BoundsValid env M₀ bnds →
      evalFromSmallBounds gConjs bnds e = some (rlo, rhi) →
      e.evalVal env M₀ = some u →
      ∃ z : ℤ, u = .int z ∧ rlo ≤ z ∧ z ≤ rhi
  | [], _, _, _, _, _, h, _ => by cases h
  | (x, lo, hi) :: rest, e, rlo, rhi, u, hbv, h, hev => by
    simp only [evalFromSmallBounds] at h
    cases hbs : evalBoundedSub gConjs x lo hi e with
    | none =>
      rw [hbs] at h
      exact evalFromSmallBounds_sound hg (fun k l r hm => hbv k l r (List.mem_cons_of_mem _ hm)) h hev
    | some r =>
      rw [hbs] at h; injection h with hr; subst hr
      unfold evalBoundedSub at hbs
      split_ifs at hbs with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨h1, _, h3⟩ := evalBoundedSub_go_sound (List.range ((hi - lo).toNat + 1)) none rlo rhi hbs
      cases hvx : x.evalVal env M₀ with
      | none =>
        obtain ⟨k, _, z, hz, hz1, hz2⟩ := h3 rfl
        have hu := evalWithSubstGo_sound_none hvx hz hev
        exact ⟨z, hu, hz1, hz2⟩
      | some ux =>
        obtain ⟨vx, rfl, hv1, hv2⟩ := hbv x lo hi (List.mem_cons_self ..) ux hvx
        have hkMem : (vx - lo).toNat ∈ List.range ((hi - lo).toNat + 1) := List.mem_range.mpr (by omega)
        have hvEq : lo + ((vx - lo).toNat : ℤ) = vx := by omega
        have hns : (gConjs.filter (isPureSubstExpr x)).any (fun c => evalWithSubstGo 64 x (lo + ((vx - lo).toNat : ℤ)) c == some 0) = false := by
          apply Bool.eq_false_iff.mpr
          intro htrue
          obtain ⟨c, hcMem, hc0⟩ := List.any_eq_true.mp htrue
          have hc0' : evalWithSubstGo 64 x vx c = some 0 := by rw [← hvEq]; exact beq_iff_eq.mp hc0
          have hc1 := hg c (List.mem_filter.mp hcMem).1
          unfold evalInt at hc1
          cases hvc : c.evalVal env M₀ with
          | none => rw [hvc] at hc1; cases hc1
          | some uc =>
            rw [hvc] at hc1
            have hu0 := evalWithSubstGo_sound hvx hc0' hvc
            subst hu0; simp at hc1
        obtain ⟨z, hz, hz1, hz2⟩ := h1 (vx - lo).toNat hkMem hns
        rw [hvEq] at hz
        have hu := evalWithSubstGo_sound hvx hz hev
        exact ⟨z, hu, hz1, hz2⟩

/-- General disjoint-bitmask partition bound for `((x & m₁) + y) + (x & m₂)` when `m₁ & m₂ = 0`.
Avoids double-counting `x` since `(x & m₁) + (x & m₂) = x & (m₁ | m₂) ≤ min hi_x (m₁ + m₂)`. -/
def evalDisjointMaskSum (evalRec : SymTerm → Option (ℤ × ℤ)) (e : SymTerm) : Option (ℤ × ℤ) :=
  match e with
  | .app2 (.ibin .add ty₁) (.app2 (.ibin .add ty₂) (.app2 (.ibin .and ty₃) x (.const m₁)) y)
      (.app2 (.ibin .and ty₄) x' (.const m₂)) =>
    if ty₁.width == .w32 && ty₂.width == .w32 && ty₃.width == .w32 && ty₄.width == .w32 &&
       symTermEq x x' && 0 ≤ m₁ && m₁ < 4294967296 && 0 ≤ m₂ && m₂ < 4294967296 &&
       (m₁.toNat &&& m₂.toNat == 0) then
      match evalRec x, evalRec y with
      | some (loX, hiX), some (loY, hiY) =>
        let hiM := min hiX (m₁ + m₂)
        if 0 ≤ loX && hiX < 4294967296 && 0 ≤ loY && hiM + hiY < 4294967296 then
          some (loY, hiM + hiY)
        else none
      | _, _ => none
    else none
  | _ => none

/-- Sound, fuel-bounded interval abstract evaluator for `SymTerm` (reducible in `decide`).
Combines exact pure-`tid` range image (`evalPureTidInterval`), single-bounded-variable exact range
image (`evalFromSmallBounds`, guard-filtered), disjoint-bitmask sum partition (`evalDisjointMaskSum`),
exact small-range image (`smallImage`), linear non-overflowing / single-wraparound bounds, unsigned
`rem`, bitwise caps, and `selp` pruning. -/
def evalIntervalGo : Nat → Nat → List (SymTerm × ℤ × ℤ) → List SymTerm → SymTerm → Option (ℤ × ℤ)
  | 0, _, _, _, _ => none
  | fuel + 1, ntid, bnds, gConjs, e =>
    match lookupBound e bnds with
    | some b => some b
    | none =>
      match evalPureTidInterval ntid e with
      | some b => some b
      | none =>
        match evalFromSmallBounds gConjs bnds e with
        | some b => some b
        | none =>
          match evalDisjointMaskSum (evalIntervalGo fuel ntid bnds gConjs) e with
          | some b => some b
          | none =>
          match e with
          | .const c => some (c, c)
          | .var .tid => if 0 < ntid then some (0, (ntid : ℤ) - 1) else none
          | .var _ | .unknown => none
          | .app1 f a =>
            if isPureIntFn1 f then
              match evalIntervalGo fuel ntid bnds gConjs a with
              | some (lo, hi) => smallImage f.eval lo hi
              | none => none
            else none
          | .app2 (.ibin .rem ty) (.var (.iter _)) (.const c) =>
            if ty.basic == .u && 0 < c && c < 2 ^ ty.width.bits then some (0, c - 1) else none
          | .app2 f a b =>
            match b with
            | .const c =>
              if isPureIntFn2 f then
                match evalIntervalGo fuel ntid bnds gConjs a with
                | some (lo, hi) => evalIntervalBinConst f lo hi c
                | none => none
              else none
            | _ =>
              if isPureIntFn2 f then
                match evalIntervalGo fuel ntid bnds gConjs a, evalIntervalGo fuel ntid bnds gConjs b with
                | some (lo₁, hi₁), some (lo₂, hi₂) => evalIntervalBinPair f lo₁ hi₁ lo₂ hi₂
                | _, _ => none
              else none
          | .app3 .selp cond a b =>
            match cond with
            | .app2 (.zcmp .le) (.const thresh) x =>
              match evalIntervalGo fuel ntid bnds gConjs x with
              | some (_, hix) =>
                if hix < thresh then evalIntervalGo fuel ntid bnds gConjs b
                else
                  match evalIntervalGo fuel ntid bnds gConjs a, evalIntervalGo fuel ntid bnds gConjs b with
                  | some (lo₁, hi₁), some (lo₂, hi₂) => some (min lo₁ lo₂, max hi₁ hi₂)
                  | _, _ => none
              | none =>
                match evalIntervalGo fuel ntid bnds gConjs a, evalIntervalGo fuel ntid bnds gConjs b with
                | some (lo₁, hi₁), some (lo₂, hi₂) => some (min lo₁ lo₂, max hi₁ hi₂)
                | _, _ => none
            | _ =>
              match evalIntervalGo fuel ntid bnds gConjs a, evalIntervalGo fuel ntid bnds gConjs b with
              | some (lo₁, hi₁), some (lo₂, hi₂) => some (min lo₁ lo₂, max hi₁ hi₂)
              | _, _ => none
          | .app3 .. => none

private theorem lookupBound_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bnds : List (SymTerm × ℤ × ℤ)} (hvalid : BoundsValid env M₀ bnds)
    {e : SymTerm} {lo hi : ℤ} {v : Val 𝕜}
    (hl : lookupBound e bnds = some (lo, hi)) (hev : e.evalVal env M₀ = some v) :
    ∃ z, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  induction bnds with
  | nil => cases hl
  | cons hd tl ih =>
    rcases hd with ⟨k, kl, kh⟩
    simp only [lookupBound] at hl
    split_ifs at hl with heq
    · injection hl with h1; injection h1 with hl' hh'; subst hl'; subst hh'
      have hek : e = k := (symTermEq_iff _ _).mp heq
      subst hek
      exact hvalid e kl kh (List.mem_cons_self ..) v hev
    · exact ih (fun k' l' h' hm => hvalid k' l' h' (List.mem_cons_of_mem _ hm)) hl

private theorem itype_read_nonneg_lt (ty : ITy) {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ ty.width.bits) :
    (ty.read x) % ((2 : ℤ) ^ ty.width.bits) = x := by
  have h1 : x % ((2 : ℤ) ^ ty.width.bits) = x := Int.emod_eq_of_lt h0 hlt
  have hmod := itype_read_mod_eq ty (2 ^ ty.width.bits) x (Nat.mod_self _)
  push_cast at hmod
  rw [h1] at hmod
  exact hmod

private theorem bitsOf_nonneg_lt (w : Width) {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ w.bits) :
    (bitsOf w x : ℤ) = x := by
  unfold bitsOf
  rw [Int.emod_eq_of_lt h0 hlt]
  exact Int.toNat_of_nonneg h0

private theorem nat_xor_lt_pow2 {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a ^^^ b) < 2 ^ k :=
  Nat.xor_lt_two_pow ha hb

private theorem nat_or_bounds : ∀ (n a b : Nat), a < 2 ^ n → b < 2 ^ n →
    a ≤ (a ||| b) ∧ b ≤ (a ||| b) ∧ (a ||| b) ≤ a + b := by
  intro n
  induction n with
  | zero => intro a b ha hb; simp at ha hb; subst ha; subst hb; simp
  | succ n ih =>
    intro a b ha hb
    have hdiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [Nat.testBit_or, Nat.testBit_div_two]
    have hmod : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
      have ht := Nat.testBit_or a b 0
      simp only [Nat.testBit_zero] at ht
      have h0 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
      have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases h1 with ha0 | ha1 <;> rcases h2 with hb0 | hb1 <;> rcases h0 with hc0 | hc1 <;> simp_all
    obtain ⟨h1, h2, h3⟩ := ih (a / 2) (b / 2) (by omega) (by omega)
    have hmod_le : a % 2 ≤ (a % 2 ||| b % 2) ∧ b % 2 ≤ (a % 2 ||| b % 2) ∧ (a % 2 ||| b % 2) ≤ a % 2 + b % 2 := by
      have ha' : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb' : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha' with h | h <;> rcases hb' with h' | h' <;> simp [h, h']
    omega

private theorem nat_or_le_add (a b : Nat) : (a ||| b) ≤ a + b :=
  (nat_or_bounds (max a b) a b (Nat.lt_of_le_of_lt (le_max_left a b) Nat.lt_two_pow_self)
    (Nat.lt_of_le_of_lt (le_max_right a b) Nat.lt_two_pow_self)).2.2

private theorem nat_le_or_left (a b : Nat) : a ≤ (a ||| b) :=
  (nat_or_bounds (max a b) a b (Nat.lt_of_le_of_lt (le_max_left a b) Nat.lt_two_pow_self)
    (Nat.lt_of_le_of_lt (le_max_right a b) Nat.lt_two_pow_self)).1

private theorem nat_le_or_right (a b : Nat) : b ≤ (a ||| b) :=
  (nat_or_bounds (max a b) a b (Nat.lt_of_le_of_lt (le_max_left a b) Nat.lt_two_pow_self)
    (Nat.lt_of_le_of_lt (le_max_right a b) Nat.lt_two_pow_self)).2.1

private theorem smallImage_sound {f : ℤ → Option ℤ} {lo hi x y : ℤ} {res : ℤ × ℤ}
    (himg : smallImage f lo hi = some res) (hx1 : lo ≤ x) (hx2 : x ≤ hi) (hfx : f x = some y) :
    res.1 ≤ y ∧ y ≤ res.2 := by
  unfold smallImage at himg
  split_ifs at himg with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact rangeImage_sound hc.1 himg hx1 hx2 hfx

private theorem evalIntervalBinConstFast_sound {f : Fn2} {lo₁ hi₁ c lo hi x z : ℤ}
    (h : evalIntervalBinConstFast f lo₁ hi₁ c = some (lo, hi))
    (hx1 : lo₁ ≤ x) (hx2 : x ≤ hi₁) (hfx : f.eval x c = some z) :
    lo ≤ z ∧ z ≤ hi := by
  unfold evalIntervalBinConstFast at h
  cases f with
  | zbin op zt =>
    cases zt with
    | nat => cases op <;> simp at h
    | int =>
      cases op with
      | add =>
        dsimp only at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp [Fn2.eval, ZBin.evalInt, ZTy.holds] at hfx; subst hfx; omega
      | sub =>
        dsimp only at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp [Fn2.eval, ZBin.evalInt, ZTy.holds] at hfx; subst hfx; omega
      | mul =>
        dsimp only at h; simp [Fn2.eval, ZBin.evalInt, ZTy.holds] at hfx; subst hfx
        split_ifs at h with hc0 <;> (injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi)
        · exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      | emod =>
        dsimp only at h; split_ifs at h with hc
        injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp [Fn2.eval, ZBin.evalInt, ZTy.holds] at hfx; subst hfx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      | _ => dsimp only at h; cases h
  | ibin op ty =>
    cases op with
    | add =>
      dsimp only at h; split_ifs at h with hc hwrap
      · injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq] at hfx; subst hfx
        have hx_eq := itype_read_nonneg_lt ty (x := x) (by omega) (by omega)
        have hc_eq := itype_read_nonneg_lt ty (x := c) (by omega) (by omega)
        have hsum : (ty.read x + ty.read c) % ((2 : ℤ) ^ ty.width.bits) = x + c := by
          rw [Int.add_emod, hx_eq, hc_eq, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hsum]; omega
      · injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwrap
        simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq] at hfx; subst hfx
        have hx_eq := itype_read_nonneg_lt ty (x := x) (by omega) (by omega)
        have hc_eq := itype_read_nonneg_lt ty (x := c) (by omega) (by omega)
        have hsum : (ty.read x + ty.read c) % ((2 : ℤ) ^ ty.width.bits) = x + c - (2 : ℤ) ^ ty.width.bits := by
          rw [Int.add_emod, hx_eq, hc_eq]
          have h1 : (x + c) % ((2 : ℤ) ^ ty.width.bits) = (x + c - (2 : ℤ) ^ ty.width.bits) % ((2 : ℤ) ^ ty.width.bits) := by
            conv_lhs => rw [show x + c = (x + c - (2 : ℤ) ^ ty.width.bits) + (2 : ℤ) ^ ty.width.bits by ring]
            rw [Int.add_emod_right]
          rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hsum]; omega
    | _ => dsimp only at h; cases h
  | shl ty =>
    dsimp only at h; split_ifs at h with hc hltw
    injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Fn2.eval, Option.some.injEq] at hfx; subst hfx
    rw [Nat.min_eq_left hc.2]
    have hp0 : (0 : ℤ) < (2 : ℤ) ^ c.toNat := by positivity
    have hprod_lo : lo₁ * (2 : ℤ) ^ c.toNat ≤ x * (2 : ℤ) ^ c.toNat := by nlinarith
    have hprod_hi : x * (2 : ℤ) ^ c.toNat ≤ hi₁ * (2 : ℤ) ^ c.toNat := by nlinarith
    rw [Int.emod_eq_of_lt (by nlinarith) (by omega)]
    exact ⟨hprod_lo, hprod_hi⟩
  | shr ty =>
    dsimp only at h
    by_cases hc : (decide (0 ≤ lo₁) && decide (0 ≤ c) && decide (c.toNat ≤ ty.width.bits) &&
        (if ty.basic == .s then decide (hi₁ < (2 : ℤ) ^ (ty.width.bits - 1)) else decide (hi₁ < (2 : ℤ) ^ ty.width.bits))) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hlo0, hc0⟩, hcle⟩, hhiBound⟩ := hc
      simp only [Fn2.eval, Option.some.injEq] at hfx; subst hfx
      rw [Nat.min_eq_left hcle]
      have hread : ty.read x = x := by
        unfold ITy.read
        cases hbas : ty.basic with
        | s =>
          simp only [hbas, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hhiBound
          unfold toSigned
          have hlt : ¬((2 : ℤ) ^ (ty.width.bits - 1) ≤ x) := by omega
          simp [hlt]
        | u | b | f => rfl
      have hhiw : hi₁ < (2 : ℤ) ^ ty.width.bits := by
        cases hbas : ty.basic with
        | s =>
          simp only [hbas, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hhiBound
          have hpow : (2 : ℤ) ^ (ty.width.bits - 1) ≤ (2 : ℤ) ^ ty.width.bits :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
          omega
        | u | b | f =>
          simp [hbas] at hhiBound
          exact hhiBound
      rw [hread]
      have hp0 : (0 : ℤ) < (2 : ℤ) ^ c.toNat := by positivity
      have hp1 : (1 : ℤ) ≤ (2 : ℤ) ^ c.toNat := by omega
      have hdiv0 : 0 ≤ x / (2 : ℤ) ^ c.toNat := Int.ediv_nonneg (by omega) (by omega)
      have hdivle : x / (2 : ℤ) ^ c.toNat ≤ x := Int.ediv_le_self ((2 : ℤ) ^ c.toNat) (by omega)
      have h1 : lo₁ / (2 : ℤ) ^ c.toNat ≤ x / (2 : ℤ) ^ c.toNat := Int.ediv_le_ediv hp0 hx1
      have h2 : x / (2 : ℤ) ^ c.toNat ≤ hi₁ / (2 : ℤ) ^ c.toNat := Int.ediv_le_ediv hp0 hx2
      rw [Int.emod_eq_of_lt hdiv0 (by omega)]
      exact ⟨h1, h2⟩
    · simp only [hc, ↓reduceIte] at h; cases h
  | _ => dsimp only at h; cases h

private theorem evalIntervalBinConst_sound {f : Fn2} {lo₁ hi₁ c lo hi x z : ℤ}
    (h : evalIntervalBinConst f lo₁ hi₁ c = some (lo, hi))
    (hx1 : lo₁ ≤ x) (hx2 : x ≤ hi₁) (hfx : f.eval x c = some z) :
    lo ≤ z ∧ z ≤ hi := by
  unfold evalIntervalBinConst at h
  cases hfast : evalIntervalBinConstFast f lo₁ hi₁ c with
  | some res =>
    rw [hfast] at h; injection h with h1; subst h1
    exact evalIntervalBinConstFast_sound hfast hx1 hx2 hfx
  | none =>
    rw [hfast] at h; dsimp only at h
    cases himg : smallImage (fun u => f.eval u c) lo₁ hi₁ with
    | some res =>
      rw [himg] at h; injection h with h1; subst h1
      exact smallImage_sound himg hx1 hx2 hfx
    | none =>
      rw [himg] at h; dsimp only at h
      cases f with
      | zbin op zt =>
        cases zt with
        | nat => cases op <;> simp at h
        | int =>
          cases op with
          | emod =>
            dsimp only at h; split_ifs at h with hc0
            injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
            simp [Fn2.eval, ZBin.evalInt, ZTy.holds] at hfx; subst hfx
            exact ⟨Int.emod_nonneg x (by omega), by have := Int.emod_lt_of_pos x hc0; omega⟩
          | _ => dsimp only at h; cases h
      | ibin op ty =>
        cases op with
        | and =>
          dsimp only at h; split_ifs at h with hc
          injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq] at hfx; subst hfx
          have hbx : (bitsOf ty.width (ty.read x) : ℤ) = x := by
            unfold bitsOf; rw [itype_read_nonneg_lt ty (x := x) (by omega) (by omega)]; exact Int.toNat_of_nonneg (by omega)
          have hbc : (bitsOf ty.width (ty.read c) : ℤ) = c := by
            unfold bitsOf; rw [itype_read_nonneg_lt ty (x := c) (by omega) (by omega)]; exact Int.toNat_of_nonneg (by omega)
          have hle1 : (bitsOf ty.width (ty.read x) &&& bitsOf ty.width (ty.read c)) ≤ bitsOf ty.width (ty.read x) := Nat.and_le_left
          have hle2 : (bitsOf ty.width (ty.read x) &&& bitsOf ty.width (ty.read c)) ≤ bitsOf ty.width (ty.read c) := Nat.and_le_right
          have hmod : (((bitsOf ty.width (ty.read x) &&& bitsOf ty.width (ty.read c)) : ℕ) : ℤ) % ((2 : ℤ) ^ ty.width.bits) =
              ((bitsOf ty.width (ty.read x) &&& bitsOf ty.width (ty.read c)) : ℕ) :=
            Int.emod_eq_of_lt (by positivity) (by omega)
          rw [hmod]; omega
        | rem =>
          dsimp only at h; split_ifs at h with hc
          injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨hlo0, hbu⟩, hc0⟩, hcw⟩ := hc
          simp only [Fn2.eval, IBin.eval, reduceCtorEq, ↓reduceIte] at hfx
          have hrx : ty.read x = x := by simp [ITy.read, hbu]
          have hrc : ty.read c = c := by simp [ITy.read, hbu]
          rw [hrx, hrc] at hfx
          split_ifs at hfx with hdiv0
          · cases hfx
          · simp only [Option.map_some, Option.some.injEq] at hfx
            have hmod0 : 0 ≤ x.tmod c := Int.tmod_nonneg c (by omega)
            have hmodLt : x.tmod c < c := by have := Int.tmod_lt_of_pos x hc0; omega
            rw [Int.emod_eq_of_lt hmod0 (by omega)] at hfx
            omega
        | _ => dsimp only at h; cases h
      | _ => dsimp only at h; cases h

private theorem evalIntervalBinPair_sound {f : Fn2} {lo₁ hi₁ lo₂ hi₂ lo hi x y z : ℤ}
    (h : evalIntervalBinPair f lo₁ hi₁ lo₂ hi₂ = some (lo, hi))
    (hx1 : lo₁ ≤ x) (hx2 : x ≤ hi₁) (hy1 : lo₂ ≤ y) (hy2 : y ≤ hi₂)
    (hfx : f.eval x y = some z) :
    lo ≤ z ∧ z ≤ hi := by
  unfold evalIntervalBinPair at h
  cases f with
  | zbin op zt =>
    cases zt with
    | nat => cases op <;> simp at h
    | int =>
      cases op with
      | add =>
        dsimp only at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp [Fn2.eval, ZBin.evalInt, ZTy.holds] at hfx; subst hfx; omega
      | sub =>
        dsimp only at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp [Fn2.eval, ZBin.evalInt, ZTy.holds] at hfx; subst hfx; omega
      | mul =>
        dsimp only at h; split_ifs at h with hc
        injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp [Fn2.eval, ZBin.evalInt, ZTy.holds] at hfx; subst hfx
        exact ⟨by nlinarith, by nlinarith⟩
      | _ => dsimp only at h; cases h
  | ibin op ty =>
    cases op with
    | add =>
      dsimp only at h; split_ifs at h with hc
      injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq] at hfx; subst hfx
      have hx_eq := itype_read_nonneg_lt ty (x := x) (by omega) (by omega)
      have hy_eq := itype_read_nonneg_lt ty (x := y) (by omega) (by omega)
      have hsum : (ty.read x + ty.read y) % ((2 : ℤ) ^ ty.width.bits) = x + y := by
        rw [Int.add_emod, hx_eq, hy_eq, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hsum]; omega
    | sub =>
      dsimp only at h; split_ifs at h with hc
      injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq] at hfx; subst hfx
      have hx_eq := itype_read_nonneg_lt ty (x := x) (by omega) (by omega)
      have hy_eq := itype_read_nonneg_lt ty (x := y) (by omega) (by omega)
      have hsub : (ty.read x - ty.read y) % ((2 : ℤ) ^ ty.width.bits) = x - y := by
        rw [Int.sub_emod, hx_eq, hy_eq, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hsub]; omega
    | xor =>
      dsimp only at h; split_ifs at h with hc
      cases hcap : pow2Cap hi₁ hi₂ with
      | none => rw [hcap] at h; cases h
      | some cap =>
        rw [hcap] at h; dsimp only at h; split_ifs at h with hcapw
        injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq] at hfx; subst hfx
        have hbx : (bitsOf ty.width (ty.read x) : ℤ) = x := by
          unfold bitsOf; rw [itype_read_nonneg_lt ty (x := x) (by omega) (by omega)]; exact Int.toNat_of_nonneg (by omega)
        have hby' : (bitsOf ty.width (ty.read y) : ℤ) = y := by
          unfold bitsOf; rw [itype_read_nonneg_lt ty (x := y) (by omega) (by omega)]; exact Int.toNat_of_nonneg (by omega)
        have hlt_cap : ((bitsOf ty.width (ty.read x) ^^^ bitsOf ty.width (ty.read y) : ℕ) : ℤ) < cap := by
          obtain ⟨k, hpow, hlt1, hlt2⟩ := pow2Cap_sound hcap
          have h1 := nat_xor_lt_pow2 (k := k) (a := bitsOf ty.width (ty.read x)) (b := bitsOf ty.width (ty.read y))
            (by exact_mod_cast (show (bitsOf ty.width (ty.read x) : ℤ) < (2 : ℤ) ^ k by omega))
            (by exact_mod_cast (show (bitsOf ty.width (ty.read y) : ℤ) < (2 : ℤ) ^ k by omega))
          rw [hpow]
          exact_mod_cast h1
        have hmod : (((bitsOf ty.width (ty.read x) ^^^ bitsOf ty.width (ty.read y) : ℕ) : ℤ)) % ((2 : ℤ) ^ ty.width.bits) =
            ((bitsOf ty.width (ty.read x) ^^^ bitsOf ty.width (ty.read y) : ℕ) : ℤ) :=
          Int.emod_eq_of_lt (by positivity) (by omega)
        rw [hmod]; exact ⟨by positivity, by omega⟩
    | or =>
      dsimp only at h; split_ifs at h with hc
      injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq] at hfx; subst hfx
      have hbx : (bitsOf ty.width (ty.read x) : ℤ) = x := by
        unfold bitsOf; rw [itype_read_nonneg_lt ty (x := x) (by omega) (by omega)]; exact Int.toNat_of_nonneg (by omega)
      have hby' : (bitsOf ty.width (ty.read y) : ℤ) = y := by
        unfold bitsOf; rw [itype_read_nonneg_lt ty (x := y) (by omega) (by omega)]; exact Int.toNat_of_nonneg (by omega)
      have hle1 := nat_le_or_left (bitsOf ty.width (ty.read x)) (bitsOf ty.width (ty.read y))
      have hle2 := nat_le_or_right (bitsOf ty.width (ty.read x)) (bitsOf ty.width (ty.read y))
      have hadd := nat_or_le_add (bitsOf ty.width (ty.read x)) (bitsOf ty.width (ty.read y))
      have hmod : (((bitsOf ty.width (ty.read x) ||| bitsOf ty.width (ty.read y) : ℕ) : ℤ)) % ((2 : ℤ) ^ ty.width.bits) =
          ((bitsOf ty.width (ty.read x) ||| bitsOf ty.width (ty.read y) : ℕ) : ℤ) :=
        Int.emod_eq_of_lt (by positivity) (by omega)
      rw [hmod]; omega
    | _ => dsimp only at h; cases h
  | _ => dsimp only at h; cases h

private theorem nat_add_eq_or_of_and_zero : ∀ (n a b : Nat), a < 2 ^ n → b < 2 ^ n →
    (a &&& b) = 0 → a + b = (a ||| b) := by
  intro n
  induction n with
  | zero => intro a b ha hb _; simp at ha hb; subst ha; subst hb; rfl
  | succ n ih =>
    intro a b ha hb h0
    have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Nat.testBit_div_two]
    have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have ht := congrArg (fun x => x.testBit (i + 1)) h0
      simpa [Nat.testBit_and, Nat.testBit_div_two] using ht
    have hmod_not_both : ¬(a % 2 = 1 ∧ b % 2 = 1) := by
      intro ⟨h1, h2⟩
      have ht : (a &&& b).testBit 0 = false := by rw [h0]; rfl
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at ht
      simp [h1, h2] at ht
    have hmod_or : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
      have ht := Nat.testBit_or a b 0
      simp only [Nat.testBit_zero] at ht
      have h0' : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
      have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases h1 with ha0 | ha1 <;> rcases h2 with hb0 | hb1 <;> rcases h0' with hc0 | hc1 <;> simp_all
    have hih := ih (a / 2) (b / 2) (by omega) (by omega) hdiv_and
    have hmod_eq : a % 2 + b % 2 = (a % 2 ||| b % 2) := by
      have ha' : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb' : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl
      · exact absurd ⟨h1, h2⟩ hmod_not_both
    omega

private theorem nat_and_add_and_le (x m₁ m₂ : Nat) (hdisj : m₁ &&& m₂ = 0) :
    (x &&& m₁) + (x &&& m₂) ≤ x ∧ (x &&& m₁) + (x &&& m₂) ≤ m₁ + m₂ := by
  refine ⟨?_, Nat.add_le_add Nat.and_le_right Nat.and_le_right⟩
  have hand0 : (x &&& m₁) &&& (x &&& m₂) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have h0 : (m₁ &&& m₂).testBit i = false := by simp [hdisj]
    rw [Nat.testBit_and] at h0
    simp only [Nat.testBit_and, Nat.zero_testBit]
    cases hm1 : m₁.testBit i <;> cases hm2 : m₂.testBit i <;> simp_all
  have hor : (x &&& m₁) + (x &&& m₂) = (x &&& m₁) ||| (x &&& m₂) :=
    nat_add_eq_or_of_and_zero (max (x &&& m₁) (x &&& m₂)) _ _
      (Nat.lt_of_le_of_lt (le_max_left _ _) Nat.lt_two_pow_self)
      (Nat.lt_of_le_of_lt (le_max_right _ _) Nat.lt_two_pow_self) hand0
  have hdist : (x &&& m₁) ||| (x &&& m₂) = x &&& (m₁ ||| m₂) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m₁.testBit i <;> cases m₂.testBit i <;> rfl
  rw [hor, hdist]
  exact Nat.and_le_left

private theorem evalDisjointMaskSum_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {evalRec : SymTerm → Option (ℤ × ℤ)}
    (hrec : ∀ {e : SymTerm} {lo hi : ℤ} {v : Val 𝕜},
      evalRec e = some (lo, hi) → e.evalVal env M₀ = some v → ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi)
    {e : SymTerm} {lo hi : ℤ} {v : Val 𝕜}
    (h : evalDisjointMaskSum evalRec e = some (lo, hi))
    (hev : e.evalVal env M₀ = some v) :
    ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  unfold evalDisjointMaskSum at h
  split at h
  · rename_i ty₁ ty₂ ty₃ x m₁ y ty₄ x' m₂
    by_cases hc : (ty₁.width == .w32 && ty₂.width == .w32 && ty₃.width == .w32 && ty₄.width == .w32 &&
        symTermEq x x' && decide (0 ≤ m₁) && decide (m₁ < 4294967296) &&
        decide (0 ≤ m₂) && decide (m₂ < 4294967296) && (m₁.toNat &&& m₂.toNat == 0)) = true
    · simp only [hc, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩, hxeq⟩, hm10⟩, hm1u⟩, hm20⟩, hm2u⟩, hdisj⟩ := hc
      have hxEq : x = x' := (symTermEq_iff _ _).mp hxeq; subst hxEq
      cases hrx : evalRec x with
      | none => rw [hrx] at h; cases h
      | some px =>
        cases hry : evalRec y with
        | none => rw [hrx, hry] at h; cases h
        | some py =>
          rcases px with ⟨loX, hiX⟩; rcases py with ⟨loY, hiY⟩
          rw [hrx, hry] at h; dsimp only at h
          by_cases hok : (decide (0 ≤ loX) && decide (hiX < 4294967296) && decide (0 ≤ loY) &&
              decide (min hiX (m₁ + m₂) + hiY < 4294967296)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            obtain ⟨⟨⟨hloX, hhiX⟩, hloY⟩, hsumLt⟩ := hok
            cases hvx : x.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hvx] at hev
            | some vx =>
              cases hvy : y.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hvx, hvy] at hev
              | some vy =>
                obtain ⟨zx, rfl, hzx1, hzx2⟩ := hrec hrx hvx
                obtain ⟨zy, rfl, hzy1, hzy2⟩ := hrec hry hvy
                have hbits1 : (2 : ℤ) ^ ty₁.width.bits = 4294967296 := by rw [hw1]; rfl
                have hbits2 : (2 : ℤ) ^ ty₂.width.bits = 4294967296 := by rw [hw2]; rfl
                have hbits3 : (2 : ℤ) ^ ty₃.width.bits = 4294967296 := by rw [hw3]; rfl
                have hbits4 : (2 : ℤ) ^ ty₄.width.bits = 4294967296 := by rw [hw4]; rfl
                have hbx3 : bitsOf ty₃.width (ty₃.read zx) = zx.toNat := by
                  have h1 : (bitsOf ty₃.width (ty₃.read zx) : ℤ) = zx := by
                    unfold bitsOf; rw [itype_read_nonneg_lt ty₃ (by omega) (by rw [hbits3]; omega)]; exact Int.toNat_of_nonneg (by omega)
                  omega
                have hbx4 : bitsOf ty₄.width (ty₄.read zx) = zx.toNat := by
                  have h1 : (bitsOf ty₄.width (ty₄.read zx) : ℤ) = zx := by
                    unfold bitsOf; rw [itype_read_nonneg_lt ty₄ (by omega) (by rw [hbits4]; omega)]; exact Int.toNat_of_nonneg (by omega)
                  omega
                have hbm1 : bitsOf ty₃.width (ty₃.read m₁) = m₁.toNat := by
                  have h1 : (bitsOf ty₃.width (ty₃.read m₁) : ℤ) = m₁ := by
                    unfold bitsOf; rw [itype_read_nonneg_lt ty₃ (by omega) (by rw [hbits3]; omega)]; exact Int.toNat_of_nonneg (by omega)
                  omega
                have hbm2 : bitsOf ty₄.width (ty₄.read m₂) = m₂.toNat := by
                  have h1 : (bitsOf ty₄.width (ty₄.read m₂) : ℤ) = m₂ := by
                    unfold bitsOf; rw [itype_read_nonneg_lt ty₄ (by omega) (by rw [hbits4]; omega)]; exact Int.toNat_of_nonneg (by omega)
                  omega
                obtain ⟨hleX, hleM⟩ := nat_and_add_and_le zx.toNat m₁.toNat m₂.toNat hdisj
                set a1 : Nat := zx.toNat &&& m₁.toNat
                set a2 : Nat := zx.toNat &&& m₂.toNat
                have ha1_lt : (a1 : ℤ) < 4294967296 := by omega
                have ha2_lt : (a2 : ℤ) < 4294967296 := by omega
                have hsum_le : (a1 : ℤ) + (a2 : ℤ) ≤ min hiX (m₁ + m₂) := by omega
                have ha1y_lt : (a1 : ℤ) + zy < 4294967296 := by omega
                have ha1ya2_lt : (a1 : ℤ) + zy + (a2 : ℤ) < 4294967296 := by omega
                simp only [SymTerm.evalVal, hvx, hvy, Option.bind_eq_bind, Option.bind_some,
                  Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                  IBin.eval, Option.map_some, hbx3, hbx4, hbm1, hbm2, hbits1, hbits2, hbits3, hbits4] at hev
                have hm_a1 : ((a1 : ℤ) % 4294967296) = (a1 : ℤ) := Int.emod_eq_of_lt (by omega) ha1_lt
                have hm_a2 : ((a2 : ℤ) % 4294967296) = (a2 : ℤ) := Int.emod_eq_of_lt (by omega) ha2_lt
                have hr_a1 : ty₂.read (a1 : ℤ) % 4294967296 = (a1 : ℤ) := by
                  simpa [hbits2] using itype_read_nonneg_lt ty₂ (x := (a1 : ℤ)) (by omega) (by rw [hbits2]; omega)
                have hr_zy : ty₂.read zy % 4294967296 = zy := by
                  simpa [hbits2] using itype_read_nonneg_lt ty₂ (x := zy) (by omega) (by rw [hbits2]; omega)
                have hm_mid : (ty₂.read (a1 : ℤ) + ty₂.read zy) % 4294967296 = (a1 : ℤ) + zy := by
                  rw [Int.add_emod, hr_a1, hr_zy, Int.emod_eq_of_lt (by omega) ha1y_lt]
                have hr_mid : ty₁.read ((a1 : ℤ) + zy) % 4294967296 = (a1 : ℤ) + zy := by
                  simpa [hbits1] using itype_read_nonneg_lt ty₁ (x := (a1 : ℤ) + zy) (by omega) (by rw [hbits1]; omega)
                have hr_a2 : ty₁.read (a2 : ℤ) % 4294967296 = (a2 : ℤ) := by
                  simpa [hbits1] using itype_read_nonneg_lt ty₁ (x := (a2 : ℤ)) (by omega) (by rw [hbits1]; omega)
                have hm_fin : (ty₁.read ((a1 : ℤ) + zy) + ty₁.read (a2 : ℤ)) % 4294967296 = (a1 : ℤ) + zy + (a2 : ℤ) := by
                  rw [Int.add_emod, hr_mid, hr_a2, Int.emod_eq_of_lt (by omega) ha1ya2_lt]
                rw [hm_a1, hm_a2, hm_mid, hm_fin] at hev
                injection hev with hveq; subst hveq
                exact ⟨(a1 : ℤ) + zy + (a2 : ℤ), rfl, by omega, by omega⟩
          · simp only [hok, ↓reduceIte] at h; cases h
    · simp only [hc, ↓reduceIte] at h; cases h
  · cases h

theorem evalIntervalGo_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {ntid : Nat}
    {bnds : List (SymTerm × ℤ × ℤ)} {gConjs : List SymTerm}
    (htid : ∃ t < ntid, env .tid = some (.int t))
    (hiterNn : ∀ d u, env (.iter d) = some u → ∃ k : Nat, u = .int k)
    (hvalid : BoundsValid env M₀ bnds)
    (hg : ∀ c ∈ gConjs, evalInt env M₀ c = some 1) :
    ∀ {fuel : Nat} {e : SymTerm} {lo hi : ℤ} {v : Val 𝕜},
      evalIntervalGo fuel ntid bnds gConjs e = some (lo, hi) →
      e.evalVal env M₀ = some v →
      ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  intro fuel
  induction fuel with
  | zero => intro e lo hi v h _; cases h
  | succ fuel ih =>
    intro e lo hi v h hev
    simp only [evalIntervalGo] at h
    cases hl : lookupBound e bnds with
    | some b =>
      rw [hl] at h; injection h with hb; subst hb
      exact lookupBound_sound hvalid hl hev
    | none =>
      rw [hl] at h; dsimp only at h
      rcases hpt : evalPureTidInterval ntid e with _ | b
      swap
      · rw [hpt] at h; injection h with hb; subst hb
        exact evalPureTidInterval_sound htid hpt hev
      rw [hpt] at h; dsimp only at h
      rcases hsb : evalFromSmallBounds gConjs bnds e with _ | b
      swap
      · rw [hsb] at h; injection h with hb; subst hb
        exact evalFromSmallBounds_sound hg hvalid hsb hev
      rw [hsb] at h; dsimp only at h
      rcases hdm : evalDisjointMaskSum (evalIntervalGo fuel ntid bnds gConjs) e with _ | b
      swap
      · rw [hdm] at h; injection h with hb; subst hb
        exact evalDisjointMaskSum_sound ih hdm hev
      rw [hdm] at h; dsimp only at h
      cases e with
      | const c =>
        injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
        simp [SymTerm.evalVal] at hev; exact ⟨c, hev.symm, le_refl _, le_refl _⟩
      | var u =>
        cases u with
        | tid =>
          split_ifs at h with hpos
          injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
          obtain ⟨t, ht, hteq⟩ := htid
          simp [SymTerm.evalVal, hteq] at hev; subst hev; exact ⟨t, rfl, by omega, by omega⟩
        | _ => cases h
      | unknown => cases h
      | app1 f a =>
        dsimp only at h; split_ifs at h with hf
        cases ha : evalIntervalGo fuel ntid bnds gConjs a with
        | none => rw [ha] at h; cases h
        | some p =>
          rw [ha] at h
          cases hva : a.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, hva] at hev
          | some va =>
            obtain ⟨x, rfl, hx1, hx2⟩ := ih ha hva
            simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
              fn1_evalVal_pureInt M₀ hf x] at hev
            cases hfx : f.eval x with
            | none => rw [hfx] at hev; cases hev
            | some y =>
              rw [hfx] at hev; injection hev with hvy; subst hvy
              obtain ⟨h1, h2⟩ := smallImage_sound h hx1 hx2 hfx
              exact ⟨y, rfl, h1, h2⟩
      | app2 f a b =>
        have hremIter : ∀ (ty : ITy) (d : Nat) (c : ℤ),
            f = .ibin .rem ty → a = .var (.iter d) → b = .const c →
            (if ty.basic == .u && 0 < c && c < 2 ^ ty.width.bits then some ((0 : ℤ), c - 1) else none) = some (lo, hi) →
            ∃ z, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
          intro ty d c hf ha hb hrm
          subst hf; subst ha; subst hb
          split_ifs at hrm with hc
          injection hrm with h1; injection h1 with hlo hhi; subst hlo; subst hhi
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨hbu, hcpos⟩, hclt⟩ := hc
          cases hva : env (.iter d) with
          | none => simp [SymTerm.evalVal, hva] at hev
          | some va =>
            obtain ⟨k, rfl⟩ := hiterNn d va hva
            have hcne : c ≠ 0 := by omega
            simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
              Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
              IBin.eval, ITy.read, hbu, reduceCtorEq, hcne, false_and, or_self,
              Option.map_some, Option.some.injEq] at hev
            subst hev
            have htmod : (k : ℤ).tmod c = (k : ℤ) % c := Int.tmod_eq_emod_of_nonneg (by omega)
            have hm0 : 0 ≤ (k : ℤ) % c := Int.emod_nonneg _ (by omega)
            have hm1 : (k : ℤ) % c < c := Int.emod_lt_of_pos _ (by omega)
            rw [htmod, Int.emod_eq_of_lt hm0 (by omega)]
            exact ⟨(k : ℤ) % c, rfl, hm0, by omega⟩
        have hconst_case : ∀ (c : ℤ), b = .const c → isPureIntFn2 f = true →
            (match evalIntervalGo fuel ntid bnds gConjs a with
              | some (lo₁, hi₁) => evalIntervalBinConst f lo₁ hi₁ c
              | none => none) = some (lo, hi) →
            ∃ z, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
          intro c hb_eq hf hmc
          subst hb_eq
          cases ha : evalIntervalGo fuel ntid bnds gConjs a with
          | none => rw [ha] at hmc; cases hmc
          | some pa =>
            rw [ha] at hmc
            cases hva : a.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva] at hev
            | some va =>
              obtain ⟨x, rfl, hx1, hx2⟩ := ih ha hva
              simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
                fn2_evalVal_pureInt env M₀ hf x c] at hev
              cases hfx : f.eval x c with
              | none => rw [hfx] at hev; cases hev
              | some z =>
                rw [hfx] at hev; injection hev with hvz; subst hvz
                obtain ⟨h1, h2⟩ := evalIntervalBinConst_sound hmc hx1 hx2 hfx
                exact ⟨z, rfl, h1, h2⟩
        have hpair_case : isPureIntFn2 f = true →
            (match evalIntervalGo fuel ntid bnds gConjs a, evalIntervalGo fuel ntid bnds gConjs b with
              | some (lo₁, hi₁), some (lo₂, hi₂) => evalIntervalBinPair f lo₁ hi₁ lo₂ hi₂
              | _, _ => none) = some (lo, hi) →
            ∃ z, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
          intro hf hmp
          cases ha : evalIntervalGo fuel ntid bnds gConjs a with
          | none => rw [ha] at hmp; cases hmp
          | some pa =>
            cases hb : evalIntervalGo fuel ntid bnds gConjs b with
            | none => rw [ha, hb] at hmp; cases hmp
            | some pb =>
              rw [ha, hb] at hmp
              cases hva : a.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva] at hev
              | some va =>
                cases hvb : b.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva, hvb] at hev
                | some vb =>
                  obtain ⟨x, rfl, hx1, hx2⟩ := ih ha hva
                  obtain ⟨y, rfl, hy1, hy2⟩ := ih hb hvb
                  simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                    fn2_evalVal_pureInt env M₀ hf x y] at hev
                  cases hfx : f.eval x y with
                  | none => rw [hfx] at hev; cases hev
                  | some z =>
                    rw [hfx] at hev; injection hev with hvz; subst hvz
                    obtain ⟨h1, h2⟩ := evalIntervalBinPair_sound hmp hx1 hx2 hy1 hy2 hfx
                    exact ⟨z, rfl, h1, h2⟩
        cases f with
        | ibin op ty =>
          cases op with
          | rem =>
            cases a with
            | var u =>
              cases u with
              | iter d =>
                cases b with
                | const c => exact hremIter ty d c rfl rfl rfl h
                | _ => dsimp only at h; split_ifs at h with hf; exact hpair_case hf h
              | _ =>
                cases b with
                | const c => dsimp only at h; split_ifs at h with hf; exact hconst_case c rfl hf h
                | _ => dsimp only at h; split_ifs at h with hf; exact hpair_case hf h
            | _ =>
              cases b with
              | const c => dsimp only at h; split_ifs at h with hf; exact hconst_case c rfl hf h
              | _ => dsimp only at h; split_ifs at h with hf; exact hpair_case hf h
          | _ =>
            cases b with
            | const c => dsimp only at h; split_ifs at h with hf; exact hconst_case c rfl hf h
            | _ => dsimp only at h; split_ifs at h with hf; exact hpair_case hf h
        | _ =>
          cases b with
          | const c => dsimp only at h; split_ifs at h with hf; exact hconst_case c rfl hf h
          | _ => dsimp only at h; split_ifs at h with hf; exact hpair_case hf h
      | app3 f cond a b =>
        cases f with
        | selp =>
          dsimp only at h
          have hunion : ∀ (lo₁ hi₁ lo₂ hi₂ : ℤ),
              evalIntervalGo fuel ntid bnds gConjs a = some (lo₁, hi₁) →
              evalIntervalGo fuel ntid bnds gConjs b = some (lo₂, hi₂) →
              ∃ z, v = .int z ∧ min lo₁ lo₂ ≤ z ∧ z ≤ max hi₁ hi₂ := by
            intro lo₁ hi₁ lo₂ hi₂ ha hb
            cases hvc : cond.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hvc] at hev
            | some vc =>
              simp only [SymTerm.evalVal, hvc, Option.bind_eq_bind, Option.bind_some] at hev
              split_ifs at hev with h1
              · obtain ⟨z, rfl, h1, h2⟩ := ih ha hev
                exact ⟨z, rfl, le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩
              · obtain ⟨z, rfl, h1, h2⟩ := ih hb hev
                exact ⟨z, rfl, le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩
          cases cond with
          | app2 cf c1 c2 =>
            cases cf with
            | zcmp cmp =>
              cases cmp with
              | le =>
                cases c1 with
                | const thresh =>
                  dsimp only at h
                  cases hx : evalIntervalGo fuel ntid bnds gConjs c2 with
                  | some px =>
                    rw [hx] at h; dsimp only at h
                    split_ifs at h with hlt
                    · cases hvx : c2.evalVal env M₀ with
                      | none => simp [SymTerm.evalVal, hvx] at hev
                      | some vx =>
                        obtain ⟨ix, rfl, _, hix⟩ := ih hx hvx
                        simp only [SymTerm.evalVal, hvx, Option.bind_eq_bind, Option.bind_some,
                          Fn2.evalVal, Cmp.eval, show ¬(thresh ≤ ix) by omega, ↓reduceIte,
                          Val.int.injEq, zero_ne_one] at hev
                        exact ih h hev
                    · cases ha : evalIntervalGo fuel ntid bnds gConjs a with
                      | none => rw [ha] at h; cases h
                      | some pa =>
                        cases hb : evalIntervalGo fuel ntid bnds gConjs b with
                        | none => rw [ha, hb] at h; cases h
                        | some pb =>
                          rw [ha, hb] at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
                          exact hunion pa.1 pa.2 pb.1 pb.2 ha hb
                  | none =>
                    rw [hx] at h; dsimp only at h
                    cases ha : evalIntervalGo fuel ntid bnds gConjs a with
                    | none => rw [ha] at h; cases h
                    | some pa =>
                      cases hb : evalIntervalGo fuel ntid bnds gConjs b with
                      | none => rw [ha, hb] at h; cases h
                      | some pb =>
                        rw [ha, hb] at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
                        exact hunion pa.1 pa.2 pb.1 pb.2 ha hb
                | _ =>
                  dsimp only at h
                  cases ha : evalIntervalGo fuel ntid bnds gConjs a with
                  | none => rw [ha] at h; cases h
                  | some pa =>
                    cases hb : evalIntervalGo fuel ntid bnds gConjs b with
                    | none => rw [ha, hb] at h; cases h
                    | some pb =>
                      rw [ha, hb] at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
                      exact hunion pa.1 pa.2 pb.1 pb.2 ha hb
              | _ =>
                dsimp only at h
                cases ha : evalIntervalGo fuel ntid bnds gConjs a with
                | none => rw [ha] at h; cases h
                | some pa =>
                  cases hb : evalIntervalGo fuel ntid bnds gConjs b with
                  | none => rw [ha, hb] at h; cases h
                  | some pb =>
                    rw [ha, hb] at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
                    exact hunion pa.1 pa.2 pb.1 pb.2 ha hb
            | _ =>
              dsimp only at h
              cases ha : evalIntervalGo fuel ntid bnds gConjs a with
              | none => rw [ha] at h; cases h
              | some pa =>
                cases hb : evalIntervalGo fuel ntid bnds gConjs b with
                | none => rw [ha, hb] at h; cases h
                | some pb =>
                  rw [ha, hb] at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
                  exact hunion pa.1 pa.2 pb.1 pb.2 ha hb
          | _ =>
            dsimp only at h
            cases ha : evalIntervalGo fuel ntid bnds gConjs a with
            | none => rw [ha] at h; cases h
            | some pa =>
              cases hb : evalIntervalGo fuel ntid bnds gConjs b with
              | none => rw [ha, hb] at h; cases h
              | some pb =>
                rw [ha, hb] at h; injection h with h1; injection h1 with hlo hhi; subst hlo; subst hhi
                exact hunion pa.1 pa.2 pb.1 pb.2 ha hb
        | _ => cases h

/-- Complementary integer comparison predicate (`eq ↔ ne`, `lt ↔ ge`, `le ↔ gt`). -/
private def cmpIntNeg : Cmp → Option Cmp
  | .eq => some .ne | .ne => some .eq
  | .lt => some .ge | .ge => some .lt
  | .le => some .gt | .gt => some .le
  | _ => none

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

/-- Whether a list of proven guard conjuncts entails atomic guard `c` directly or via
exact integer comparison complement (`setp c' ↔ pnot (setp c)`). -/
private def guardListEntailsAtom (gConjs : List SymTerm) (c : SymTerm) : Bool :=
  gConjs.any (fun g => symTermEq g c) ||
  match c with
  | .app1 .pnot (.app2 (.setp cmp ty) a b) =>
    match cmpIntNeg cmp with
    | some cmp' => gConjs.any (fun g => symTermEq g (.app2 (.setp cmp' ty) a b))
    | none => false
  | .app2 (.setp cmp ty) a b =>
    match cmpIntNeg cmp with
    | some cmp' => gConjs.any (fun g => symTermEq g (.app1 .pnot (.app2 (.setp cmp' ty) a b)))
    | none => false
  | _ => false

private theorem guardListEntailsAtom_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {gConjs : List SymTerm}
    (hg : ∀ c ∈ gConjs, evalInt env M₀ c = some 1) {c : SymTerm}
    (h : guardListEntailsAtom gConjs c = true) :
    evalInt env M₀ c = some 1 := by
  unfold guardListEntailsAtom at h
  simp only [Bool.or_eq_true] at h
  rcases h with hdir | hneg
  · obtain ⟨g, hgMem, hgeq⟩ := List.any_eq_true.mp hdir
    rw [← (symTermEq_iff _ _).mp hgeq]; exact hg g hgMem
  · cases c with
    | app1 f1 inner =>
      cases f1 with
      | pnot =>
        cases inner with
        | app2 f2 a b =>
          cases f2 with
          | setp cmp ty =>
            cases hc : cmpIntNeg cmp with
            | none => simp [hc] at hneg
            | some cmp' =>
              simp only [hc, List.any_eq_true] at hneg
              obtain ⟨g, hgMem, hgeq⟩ := hneg
              have hg1 := hg g hgMem
              rw [(symTermEq_iff _ _).mp hgeq] at hg1
              unfold evalInt at hg1 ⊢
              cases hva : a.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva] at hg1
              | some va =>
                cases hvb : b.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva, hvb] at hg1
                | some vb =>
                  rw [SymTerm.evalVal, hva, hvb] at hg1
                  simp only [Option.bind_eq_bind, Option.bind_some] at hg1
                  cases hfv : Fn2.evalVal env M₀ (.setp cmp' ty) va vb with
                  | none => rw [hfv] at hg1; cases hg1
                  | some vr =>
                    rw [hfv] at hg1
                    rcases evalVal_setp_cmpIntNeg hc ty va vb vr hfv with ⟨rfl, h0⟩ | ⟨rfl, _⟩
                    · rw [SymTerm.evalVal, SymTerm.evalVal, hva, hvb]
                      simp [Option.bind_eq_bind, h0, Fn1.evalVal, Fn1.isData, Fn1.eval]
                    · simp at hg1
          | _ => simp at hneg
        | _ => simp at hneg
      | _ => simp at hneg
    | app2 f2 a b =>
      cases f2 with
      | setp cmp ty =>
        cases hc : cmpIntNeg cmp with
        | none => simp [hc] at hneg
        | some cmp' =>
          simp only [hc, List.any_eq_true] at hneg
          obtain ⟨g, hgMem, hgeq⟩ := hneg
          have hg1 := hg g hgMem
          rw [(symTermEq_iff _ _).mp hgeq] at hg1
          unfold evalInt at hg1 ⊢
          cases hva : a.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, hva] at hg1
          | some va =>
            cases hvb : b.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva, hvb] at hg1
            | some vb =>
              rw [SymTerm.evalVal, SymTerm.evalVal, hva, hvb] at hg1
              simp only [Option.bind_eq_bind, Option.bind_some] at hg1
              cases hfv : Fn2.evalVal env M₀ (.setp cmp' ty) va vb with
              | none => rw [hfv] at hg1; cases hg1
              | some vr =>
                rw [hfv] at hg1
                rcases evalVal_setp_cmpIntNeg hc ty va vb vr hfv with ⟨rfl, _⟩ | ⟨rfl, h1⟩
                · simp [Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.eval] at hg1
                · rw [SymTerm.evalVal, hva, hvb]
                  simp [Option.bind_eq_bind, h1]
      | _ => simp at hneg
    | _ => simp at hneg

/-- Whether a list of proven guard conjuncts syntactically entails `t` (conjunction of members,
exact integer comparison complements, or `1`). -/
def guardImpliesList (gConjs : List SymTerm) : SymTerm → Bool
  | .const 1 => true
  | .app2 (.pbin .and) a b => guardImpliesList gConjs a && guardImpliesList gConjs b
  | c => guardListEntailsAtom gConjs c

theorem guardImpliesList_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {gConjs : List SymTerm}
    (hg : ∀ c ∈ gConjs, evalInt env M₀ c = some 1) :
    ∀ {t : SymTerm}, guardImpliesList gConjs t = true → evalInt env M₀ t = some 1 := by
  intro t
  induction t with
  | const c =>
    intro h
    cases c with
    | ofNat n =>
      cases n with
      | zero => exact guardListEntailsAtom_sound hg h
      | succ m =>
        cases m with
        | zero => rfl
        | succ _ => exact guardListEntailsAtom_sound hg h
    | negSucc _ => exact guardListEntailsAtom_sound hg h
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [guardImpliesList, Bool.and_eq_true] at h
        have ha := iha h.1
        have hb := ihb h.2
        unfold evalInt at ha hb ⊢
        cases hva : a.evalVal env M₀ with
        | none => rw [hva] at ha; cases ha
        | some va =>
          cases hvb : b.evalVal env M₀ with
          | none => rw [hvb] at hb; cases hb
          | some vb =>
            rw [hva] at ha; rw [hvb] at hb
            cases va with
            | int za =>
              cases vb with
              | int zb =>
                simp only [Option.some.injEq] at ha hb; subst ha; subst hb
                simp [SymTerm.evalVal, hva, hvb, Fn2.evalVal, Fn2.isData, Fn2.eval]
              | _ => cases hb
            | _ => cases ha
      | or | xor => exact guardListEntailsAtom_sound hg h
    | _ => exact guardListEntailsAtom_sound hg h
  | _ =>
    intro h
    exact guardListEntailsAtom_sound hg h

private theorem evalInt_pbin_or_pnot_left {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {cond body : SymTerm}
    (hor : evalInt env M₀ (.app2 (.pbin .or) (.app1 .pnot cond) body) = some 1)
    (hc : evalInt env M₀ cond = some 1) :
    evalInt env M₀ body = some 1 := by
  unfold evalInt at hor hc ⊢
  cases hvc : cond.evalVal env M₀ with
  | none => rw [hvc] at hc; cases hc
  | some vc =>
    rw [hvc] at hc
    cases vc with
    | int zc =>
      simp only [Option.some.injEq] at hc; subst hc
      cases hvb : body.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, hvc, hvb, Fn1.evalVal, Fn1.isData, Fn1.eval] at hor
      | some vb =>
        cases vb with
        | int zb =>
          simp only [SymTerm.evalVal, hvc, hvb, Option.bind_eq_bind, Option.bind_some,
            Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Fn2.evalVal, Fn2.isData, Fn2.eval, Option.map_some, Option.some.injEq] at hor
          split_ifs at hor with hcond
          · simp only [Bool.or_eq_true, beq_iff_eq] at hcond
            have hzb : zb = 1 := by omega
            subst hzb; rfl
          · cases hor
        | num _ _ | pair _ _ =>
          simp only [SymTerm.evalVal, hvc, hvb, Option.bind_eq_bind, Option.bind_some,
            Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Option.map_some, Fn2.evalVal] at hor
          cases hor
    | num _ _ | pair _ _ => cases hc

private theorem evalInt_pbin_or_pnot_right {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {body cond : SymTerm}
    (hor : evalInt env M₀ (.app2 (.pbin .or) body (.app1 .pnot cond)) = some 1)
    (hc : evalInt env M₀ cond = some 1) :
    evalInt env M₀ body = some 1 := by
  unfold evalInt at hor hc ⊢
  cases hvc : cond.evalVal env M₀ with
  | none => rw [hvc] at hc; cases hc
  | some vc =>
    rw [hvc] at hc
    cases vc with
    | int zc =>
      simp only [Option.some.injEq] at hc; subst hc
      cases hvb : body.evalVal env M₀ with
      | none => simp [SymTerm.evalVal, hvc, hvb, Fn1.evalVal, Fn1.isData, Fn1.eval] at hor
      | some vb =>
        cases vb with
        | int zb =>
          simp only [SymTerm.evalVal, hvc, hvb, Option.bind_eq_bind, Option.bind_some,
            Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Fn2.evalVal, Fn2.isData, Fn2.eval, Option.map_some, Option.some.injEq] at hor
          split_ifs at hor with hcond
          · simp only [Bool.or_eq_true, beq_iff_eq] at hcond
            have hzb : zb = 1 := by omega
            subst hzb; rfl
          · cases hor
        | num _ _ | pair _ _ =>
          simp only [SymTerm.evalVal, hvc, hvb, Option.bind_eq_bind, Option.bind_some,
            Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Option.map_some, Fn2.evalVal] at hor
          cases hor
    | num _ _ | pair _ _ => cases hc

/-- Extract integer interval bounds `(x, lo, hi)` from a conjunction/implication tree of `zcmp`
facts (such as `S.sync.cutFacts` and `a.guard`), discharging conditional implications `¬c ∨ body`
when `guardImpliesList gConjs c = true`. Pure structural recursion. -/
def extractFactBoundsIn (gConjs : List SymTerm) : SymTerm → List (SymTerm × ℤ × ℤ)
  | .app2 (.pbin .and) a b =>
    let paired := match a, b with
      | .app2 (.zcmp .le) (.const lo) x₁, .app2 (.zcmp .lt) x₂ (.const hi) =>
        if symTermEq x₁ x₂ && lo < hi then [(x₁, lo, hi - 1)] else []
      | .app2 (.zcmp .le) (.const lo) x₁, .app2 (.zcmp .le) x₂ (.const hi) =>
        if symTermEq x₁ x₂ && lo ≤ hi then [(x₁, lo, hi)] else []
      | _, _ => []
    paired ++ extractFactBoundsIn gConjs a ++ extractFactBoundsIn gConjs b
  | .app2 (.pbin .or) a b =>
    let leftB := match a with
      | .app1 .pnot cond => if guardImpliesList gConjs cond then extractFactBoundsIn gConjs b else []
      | _ => []
    let rightB := match b with
      | .app1 .pnot cond => if guardImpliesList gConjs cond then extractFactBoundsIn gConjs a else []
      | _ => []
    leftB ++ rightB
  | _ => []

theorem extractFactBoundsIn_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {gConjs : List SymTerm}
    (hg : ∀ c ∈ gConjs, evalInt env M₀ c = some 1) :
    ∀ {t : SymTerm}, evalInt env M₀ t = some 1 → BoundsValid env M₀ (extractFactBoundsIn gConjs t) := by
  intro t ht
  induction t with
  | app2 f a b iha ihb =>
    cases f with
    | pbin op =>
      cases op with
      | and =>
        obtain ⟨ha, hb⟩ := evalInt_pbin_and_td ht
        have hva := iha ha
        have hvb := ihb hb
        intro k lo hi hmem v hv
        simp only [extractFactBoundsIn, List.mem_append] at hmem
        rcases hmem with (hp | hma) | hmb
        · cases a with
          | app2 fa a1 a2 =>
            cases fa with
            | zcmp ca =>
              cases ca with
              | le =>
                cases a1 with
                | const clo =>
                  cases b with
                  | app2 fb b1 b2 =>
                    cases fb with
                    | zcmp cb =>
                      cases cb with
                      | lt =>
                        cases b2 with
                        | const chi =>
                          dsimp only at hp
                          split_ifs at hp with hc
                          · simp only [List.mem_singleton, Prod.mk.injEq] at hp
                            obtain ⟨rfl, rfl, rfl⟩ := hp
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                            have heq : k = b1 := (symTermEq_iff _ _).mp hc.1
                            subst heq
                            unfold evalInt at ha hb
                            cases v with
                            | int iv =>
                              simp [SymTerm.evalVal, hv, Fn2.evalVal, Cmp.eval] at ha hb
                              exact ⟨iv, rfl, by omega, by omega⟩
                            | num _ _ | pair _ _ =>
                              simp [SymTerm.evalVal, hv, Fn2.evalVal] at ha
                          · cases hp
                        | _ => cases hp
                      | le =>
                        cases b2 with
                        | const chi =>
                          dsimp only at hp
                          split_ifs at hp with hc
                          · simp only [List.mem_singleton, Prod.mk.injEq] at hp
                            obtain ⟨rfl, rfl, rfl⟩ := hp
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                            have heq : k = b1 := (symTermEq_iff _ _).mp hc.1
                            subst heq
                            unfold evalInt at ha hb
                            cases v with
                            | int iv =>
                              simp [SymTerm.evalVal, hv, Fn2.evalVal, Cmp.eval] at ha hb
                              exact ⟨iv, rfl, by omega, by omega⟩
                            | num _ _ | pair _ _ =>
                              simp [SymTerm.evalVal, hv, Fn2.evalVal] at ha
                          · cases hp
                        | _ => cases hp
                      | _ => cases hp
                    | _ => cases hp
                  | _ => cases hp
                | _ => cases hp
              | _ => cases hp
            | _ => cases hp
          | _ => cases hp
        · exact hva k lo hi hma v hv
        · exact hvb k lo hi hmb v hv
      | or =>
        intro k lo hi hmem v hv
        simp only [extractFactBoundsIn, List.mem_append] at hmem
        rcases hmem with hl | hr
        · cases a with
          | app1 fa cond =>
            cases fa with
            | pnot =>
              dsimp only at hl
              split_ifs at hl with hc
              · have hcond := guardImpliesList_sound hg hc
                have hbody := evalInt_pbin_or_pnot_left ht hcond
                exact ihb hbody k lo hi hl v hv
              · cases hl
            | _ => cases hl
          | _ => cases hl
        · cases b with
          | app1 fb cond =>
            cases fb with
            | pnot =>
              dsimp only at hr
              split_ifs at hr with hc
              · have hcond := guardImpliesList_sound hg hc
                have hbody := evalInt_pbin_or_pnot_right ht hcond
                exact iha hbody k lo hi hr v hv
              · cases hr
            | _ => cases hr
          | _ => cases hr
      | xor => intro _ _ _ h; cases h
    | _ => intro _ _ _ h; cases h
  | _ => intro _ _ _ h; cases h

/-- Whether `gConjs` implies `0 ≤ toSigned .w32 x` (via `¬(x <s32 0)`, `x ≥s32 0`, or `x >s32 0`). -/
def guardImpliesNonNegS32 (gConjs : List SymTerm) (x : SymTerm) : Bool :=
  guardImpliesList gConjs (.app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) x (.const 0))) ||
  guardImpliesList gConjs (.app2 (.setp .ge ⟨.s, .w32⟩) x (.const 0)) ||
  guardImpliesList gConjs (.app2 (.setp .gt ⟨.s, .w32⟩) x (.const 0))

private theorem guardImpliesNonNegS32_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {gConjs : List SymTerm} {x : SymTerm} {xv : ℤ}
    (hg : ∀ c ∈ gConjs, evalInt env M₀ c = some 1)
    (hnn : guardImpliesNonNegS32 gConjs x = true)
    (hvx : x.evalVal env M₀ = some (.int xv)) :
    0 ≤ toSigned .w32 xv := by
  simp only [guardImpliesNonNegS32, Bool.or_eq_true] at hnn
  rcases hnn with (h1 | h2) | h3
  · have he := guardImpliesList_sound hg h1
    unfold evalInt at he
    simp only [SymTerm.evalVal, hvx, Option.bind_eq_bind, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval,
      Fn1.evalVal, Fn1.isData, Fn1.eval, Option.map_some, Option.some.injEq] at he
    have h0 : toSigned .w32 0 = 0 := by decide
    rw [h0] at he
    by_contra hlt; push_neg at hlt
    simp [hlt] at he
  · have he := guardImpliesList_sound hg h2
    unfold evalInt at he
    simp only [SymTerm.evalVal, hvx, Option.bind_eq_bind, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval,
      Option.map_some, Option.some.injEq] at he
    have h0 : toSigned .w32 0 = 0 := by decide
    rw [h0] at he
    by_contra hlt; push_neg at hlt
    have hnge : ¬ (toSigned .w32 xv ≥ 0) := by omega
    simp [hnge] at he
  · have he := guardImpliesList_sound hg h3
    unfold evalInt at he
    simp only [SymTerm.evalVal, hvx, Option.bind_eq_bind, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval,
      Option.map_some, Option.some.injEq] at he
    have h0 : toSigned .w32 0 = 0 := by decide
    rw [h0] at he
    by_contra hlt; push_neg at hlt
    have hngt : ¬ (toSigned .w32 xv > 0) := by omega
    simp [hngt] at he

/-- Tighten unsigned 32-bit bounds from signed 32-bit `toSigned32 x` bounds when `gConjs`
guarantees `0 ≤ toSigned .w32 x`. -/
def tightenNonNegSignedBounds (gConjs : List SymTerm) (bnds : List (SymTerm × ℤ × ℤ)) :
    List (SymTerm × ℤ × ℤ) :=
  bnds.flatMap fun (k, loS, hiS) =>
    match k with
    | .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) x₁)
        (.app2 (.zbin .sub .int) x₂ (.const 4294967296)) x₃ =>
      if symTermEq x₁ x₂ && symTermEq x₁ x₃ && guardImpliesNonNegS32 gConjs x₁ &&
         decide (max 0 loS ≤ hiS) then
        match lookupBound x₁ bnds with
        | some (loX, hiX) =>
          if decide (0 ≤ loX) && decide (hiX < 4294967296) then
            [(x₁, max 0 loS, hiS)]
          else []
        | none => []
      else []
    | _ => []

theorem tightenNonNegSignedBounds_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {gConjs : List SymTerm} {bnds : List (SymTerm × ℤ × ℤ)}
    (hg : ∀ c ∈ gConjs, evalInt env M₀ c = some 1)
    (hvalid : BoundsValid env M₀ bnds) :
    BoundsValid env M₀ (tightenNonNegSignedBounds gConjs bnds) := by
  intro t lo hi hmem v hv
  unfold tightenNonNegSignedBounds at hmem
  obtain ⟨⟨k, loS, hiS⟩, hkMem, hEntry⟩ := List.mem_flatMap.mp hmem
  cases k with
  | app3 f cond a b =>
    cases f with
    | selp =>
      cases cond with
      | app2 cf c1 c2 =>
        cases cf with
        | zcmp cmp =>
          cases cmp with
          | le =>
            cases c1 with
            | const thresh =>
              dsimp only at hEntry
              by_cases hth : thresh = 2147483648
              · subst hth
                cases a with
                | app2 fa a1 a2 =>
                  cases fa with
                  | zbin op zty =>
                    cases op with
                    | sub =>
                      cases zty with
                      | int =>
                        cases a2 with
                        | const cmod =>
                          by_cases hcm : cmod = 4294967296
                          · subst hcm
                            simp only [↓reduceIte] at hEntry
                            split_ifs at hEntry with hc
                            · cases hlu : lookupBound c2 bnds with
                              | none => rw [hlu] at hEntry; cases hEntry
                              | some px =>
                                rcases px with ⟨loX, hiX⟩
                                rw [hlu] at hEntry; dsimp only at hEntry
                                split_ifs at hEntry with hpx
                                · simp only [List.mem_singleton, Prod.mk.injEq] at hEntry
                                  obtain ⟨rfl, rfl, rfl⟩ := hEntry
                                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc hpx
                                  obtain ⟨⟨⟨heq12, heq13⟩, hnn⟩, _⟩ := hc
                                  have h12 : t = a1 := (symTermEq_iff _ _).mp heq12
                                  have h13 : t = b := (symTermEq_iff _ _).mp heq13
                                  subst h12; subst h13
                                  obtain ⟨xv, rfl, hloX, hhiX⟩ := lookupBound_sound hvalid hlu hv
                                  have hsgn := guardImpliesNonNegS32_sound hg hnn hv
                                  have hxv_lt : xv < 2147483648 := by
                                    unfold toSigned at hsgn
                                    have hb1 : (2 : ℤ) ^ (Width.w32.bits - 1) = 2147483648 := by decide
                                    have hb2 : (2 : ℤ) ^ Width.w32.bits = 4294967296 := by decide
                                    rw [hb1, hb2] at hsgn
                                    by_contra hge; push_neg at hge
                                    simp [hge] at hsgn; omega
                                  have hkEv : (SymTerm.app3 .selp
                                      (.app2 (.zcmp .le) (.const 2147483648) t)
                                      (.app2 (.zbin .sub .int) t (.const 4294967296)) t).evalVal env M₀ = some (.int xv) := by
                                    simp [SymTerm.evalVal, hv, Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval,
                                      show ¬((2147483648 : ℤ) ≤ xv) by omega]
                                  obtain ⟨zk, hzk, hloS, hhiS⟩ := hvalid _ loS hi hkMem (.int xv) hkEv
                                  injection hzk with ezk; subst ezk
                                  exact ⟨xv, rfl, by omega, by omega⟩
                                · cases hEntry
                            · cases hEntry
                          · simp [hcm] at hEntry
                        | _ => cases hEntry
                      | _ => cases hEntry
                    | _ => cases hEntry
                  | _ => cases hEntry
                | _ => cases hEntry
              · simp [hth] at hEntry
            | _ => cases hEntry
          | _ => cases hEntry
        | _ => cases hEntry
      | _ => cases hEntry
    | _ => cases hEntry
  | _ => cases hEntry

/-! ## 2.5. Pure `(tid, iter 0 % P)` Ring-Buffer Address Evaluator (`evalPureTidRemGo`) -/

/-- Helper matching `(iter 0) % P` (unsigned `rem` or signed `emod`) for `evalPureTidRemGo`. -/
def evalIter0Rem? (P r : Nat) : Fn2 → SymTerm → SymTerm → Option ℤ
  | .ibin .rem ty, .var (.iter 0), .const p =>
    if ty.basic == .u && 0 < P && p == (P : ℤ) && (P : ℤ) < 2 ^ ty.width.bits then
      some ((r % P : Nat) : ℤ)
    else none
  | .zbin .emod .int, .var (.iter 0), .const p =>
    if 0 < P && p == (P : ℤ) then some ((r % P : Nat) : ℤ) else none
  | _, _, _ => none

/-- Pure `(tid, iter 0 % P)` evaluator: evaluates `e` to a concrete integer given `t` and
`r = k % P` whenever `Var.iter 0` appears only inside unsigned `rem _ P` or `emod _ P`.
Pure fuel-bounded recursion (reducible in `decide`). -/
def evalPureTidRemGo : Nat → Nat → Nat → Nat → SymTerm → Option ℤ
  | 0, _, _, _, _ => none
  | fuel + 1, P, t, r, e =>
    match e with
    | .const c => some c
    | .var .tid => some (t : ℤ)
    | .var _ | .unknown => none
    | .app1 f a =>
      if isPureIntFn1 f then (evalPureTidRemGo fuel P t r a).bind f.eval else none
    | .app2 f a b =>
      match evalIter0Rem? P r f a b with
      | some z => some z
      | none =>
        if isPureIntFn2 f then
          match evalPureTidRemGo fuel P t r a, evalPureTidRemGo fuel P t r b with
          | some x, some y => f.eval x y
          | _, _ => none
        else none
    | .app3 .selp a b c =>
      match evalPureTidRemGo fuel P t r a with
      | some 1 => evalPureTidRemGo fuel P t r b
      | some _ => evalPureTidRemGo fuel P t r c
      | none => none
    | .app3 f a b c =>
      if isPureIntFn3 f then
        match evalPureTidRemGo fuel P t r a, evalPureTidRemGo fuel P t r b, evalPureTidRemGo fuel P t r c with
        | some x, some y, some z => f.eval x y z
        | _, _, _ => none
      else none

private theorem evalIter0Rem?_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {P r : Nat}
    (hiter : ∀ u, env (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % P = r % P) :
    ∀ {f : Fn2} {a b : SymTerm} {z : ℤ} {v : Val 𝕜},
      evalIter0Rem? P r f a b = some z →
      (SymTerm.app2 f a b).evalVal env M₀ = some v →
      v = .int z := by
  intro f a b z v h hev
  unfold evalIter0Rem? at h
  split at h
  · rename_i ty p
    split_ifs at h with hc
    injection h with hz; subst hz
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hbu, hPpos⟩, hpEq⟩, hPw⟩ := hc
    subst hpEq
    cases hva : env (.iter 0) with
    | none => simp [SymTerm.evalVal, hva] at hev
    | some va =>
      obtain ⟨k, rfl, hkr⟩ := hiter va hva
      have hPne : (P : ℤ) ≠ 0 := by omega
      simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        IBin.eval, ITy.read, hbu, reduceCtorEq, hPne, false_and, or_self,
        Option.map_some, Option.some.injEq] at hev
      have htmod : (k : ℤ).tmod (P : ℤ) = ((k % P : Nat) : ℤ) := by
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact_mod_cast rfl
      rw [htmod, hkr, Int.emod_eq_of_lt (by positivity) (by
        have hlt : r % P < P := Nat.mod_lt r hPpos
        omega)] at hev
      exact hev.symm
  · rename_i p
    split_ifs at h with hc
    injection h with hz; subst hz
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨hPpos, hpEq⟩ := hc; subst hpEq
    cases hva : env (.iter 0) with
    | none => simp [SymTerm.evalVal, hva] at hev
    | some va =>
      obtain ⟨k, rfl, hkr⟩ := hiter va hva
      simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
        Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hev
      have hmod : (k : ℤ) % (P : ℤ) = ((k % P : Nat) : ℤ) := by exact_mod_cast rfl
      rw [hmod, hkr] at hev; exact hev.symm
  · cases h

theorem evalPureTidRemGo_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {P t r : Nat}
    (htid : env .tid = some (.int t))
    (hiter : ∀ u, env (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % P = r % P) :
    ∀ {fuel : Nat} {e : SymTerm} {z : ℤ} {v : Val 𝕜},
      evalPureTidRemGo fuel P t r e = some z →
      e.evalVal env M₀ = some v →
      v = .int z := by
  intro fuel
  induction fuel with
  | zero => intro e z v h _; cases h
  | succ fuel ih =>
    intro e z v h hev
    cases e with
    | const c =>
      simp only [evalPureTidRemGo, Option.some.injEq] at h; subst h
      simp [SymTerm.evalVal] at hev; exact hev.symm
    | var u =>
      cases u with
      | tid =>
        simp only [evalPureTidRemGo, Option.some.injEq] at h; subst h
        simp [SymTerm.evalVal, htid] at hev; exact hev.symm
      | _ => simp [evalPureTidRemGo] at h
    | unknown => simp [evalPureTidRemGo] at h
    | app1 f a =>
      simp only [evalPureTidRemGo] at h; split_ifs at h with hf
      cases ha : evalPureTidRemGo fuel P t r a with
      | none => rw [ha] at h; cases h
      | some x =>
        rw [ha] at h
        cases hva : a.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, hva] at hev
        | some va =>
          have hvx := ih ha hva; subst hvx
          simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
            fn1_evalVal_pureInt M₀ hf x] at hev
          simp only [Option.bind_some] at h
          rw [h] at hev; injection hev with hveq; exact hveq.symm
    | app2 f a b =>
      have hgen : isPureIntFn2 f = true →
          (match evalPureTidRemGo fuel P t r a, evalPureTidRemGo fuel P t r b with
            | some x, some y => f.eval x y
            | _, _ => none) = some z →
          v = .int z := by
        intro hf hmg
        cases ha : evalPureTidRemGo fuel P t r a with
        | none => rw [ha] at hmg; cases hmg
        | some x =>
          cases hb : evalPureTidRemGo fuel P t r b with
          | none => rw [ha, hb] at hmg; cases hmg
          | some y =>
            rw [ha, hb] at hmg
            cases hva : a.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva] at hev
            | some va =>
              cases hvb : b.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva, hvb] at hev
              | some vb =>
                have hvx := ih ha hva; subst hvx
                have hvy := ih hb hvb; subst hvy
                simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                  fn2_evalVal_pureInt env M₀ hf x y, hmg, Option.map_some, Option.some.injEq] at hev
                exact hev.symm
      simp only [evalPureTidRemGo] at h
      cases hrem : evalIter0Rem? P r f a b with
      | some z0 =>
        rw [hrem] at h; injection h with hz; subst hz
        exact evalIter0Rem?_sound hiter hrem hev
      | none =>
        rw [hrem] at h; dsimp only at h; split_ifs at h with hf
        exact hgen hf h
    | app3 f a b c =>
      cases f with
      | selp =>
        simp only [evalPureTidRemGo] at h
        cases ha : evalPureTidRemGo fuel P t r a with
        | none => rw [ha] at h; cases h
        | some cv =>
          rw [ha] at h
          cases hva : a.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, hva] at hev
          | some va =>
            have hvcv := ih ha hva; subst hvcv
            by_cases h1 : cv = 1
            · subst h1
              simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some, ↓reduceIte] at hev
              exact ih h hev
            · have hbody : evalPureTidRemGo fuel P t r c = some z := by
                cases cv with
                | ofNat n =>
                  cases n with
                  | zero => exact h
                  | succ m => cases m with | zero => exact absurd rfl h1 | succ _ => exact h
                | negSucc _ => exact h
              simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
                Val.int.injEq, h1, ↓reduceIte] at hev
              exact ih hbody hev
      | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ =>
        simp [evalPureTidRemGo, isPureIntFn3] at h
      | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
        simp only [evalPureTidRemGo] at h; split_ifs at h with hf
        cases ha : evalPureTidRemGo fuel P t r a with
        | none => rw [ha] at h; cases h
        | some x =>
          cases hb : evalPureTidRemGo fuel P t r b with
          | none => rw [ha, hb] at h; cases h
          | some y =>
            cases hc : evalPureTidRemGo fuel P t r c with
            | none => rw [ha, hb, hc] at h; cases h
            | some w =>
              rw [ha, hb, hc] at h; dsimp only at h
              cases hva : a.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva] at hev
              | some va =>
                cases hvb : b.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva, hvb] at hev
                | some vb =>
                  cases hvc : c.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva, hvb, hvc] at hev
                  | some vc =>
                    have hvx := ih ha hva; subst hvx
                    have hvy := ih hb hvb; subst hvy
                    have hvw := ih hc hvc; subst hvw
                    simp only [SymTerm.evalVal, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some,
                      fn3_evalVal_pureInt hf x y w, h, Option.map_some, Option.some.injEq] at hev
                    exact hev.symm

/-! ## 3. General `SyncModel.Before` Lookup Lemmas (`allEvaluatedThreadsTagged`) -/

/-- Whether a `SymTerm` does not mention `Var.accessPart`. -/
def noPartVar : SymTerm → Bool
  | .const _ | .unknown => true
  | .var .accessPart => false
  | .var _ => true
  | .app1 _ a => noPartVar a
  | .app2 _ a b => noPartVar a && noPartVar b
  | .app3 f a b c => isNoEnvFn3 f && noPartVar a && noPartVar b && noPartVar c

private theorem fn2_evalVal_congr_nonLocal {env₁ env₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    (h : ∀ v, v ≠ .tid → (∀ s, v ≠ .sreg s) → (∀ d, v ≠ .iter d) → v ≠ .accessPart → env₁ v = env₂ v)
    (f : Fn2) (u v : Val 𝕜) :
    Fn2.evalVal env₁ M₀ f u v = Fn2.evalVal env₂ M₀ f u v := by
  cases f with
  | initElem tr w =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal, TensorRef.cell]
    cases tr with
    | tmap idx =>
      simp only [h (.tmapBase idx) (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e),
        h (.tmapStride idx 1) (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e)]
    | ptr p ss =>
      cases ss with
      | nil =>
        simp only [h (.param p .w64) (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e)]
      | cons s1 tl =>
        cases tl with
        | nil => rfl
        | cons s2 tl2 =>
          cases tl2 with
          | nil =>
            simp only [h (.param p .w64) (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e),
              h (.param s1 .w32) (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e),
              h (.param s2 .w32) (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e)]
          | cons _ _ => rfl
  | carried s c i =>
    cases u <;> cases v <;> try rfl
    exact h _ (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e)
  | cutValue s w =>
    cases u <;> cases v <;> try rfl
    exact h _ (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e)
  | readOf g s j =>
    cases u <;> cases v <;> try rfl
    exact h _ (by intro e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) (by intro e; cases e)
  | _ => cases u <;> cases v <;> rfl

theorem evalVal_noPartVar {env₁ env₂ : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (h : ∀ v, v ≠ .accessPart → env₁ v = env₂ v) :
    ∀ {e : SymTerm}, noPartVar e = true → e.evalVal env₁ M₀ = e.evalVal env₂ M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, hv => by
    cases v with
    | accessPart => cases hv
    | _ => exact h _ (by intro heq; cases heq)
  | .app1 f a, hv => by
    simp only [noPartVar] at hv
    simp only [SymTerm.evalVal, evalVal_noPartVar h hv]
  | .app2 f a b, hv => by
    simp only [noPartVar, Bool.and_eq_true] at hv
    simp only [SymTerm.evalVal, evalVal_noPartVar h hv.1, evalVal_noPartVar h hv.2]
    cases a.evalVal env₂ M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal env₂ M₀ with
      | none => rfl
      | some vb =>
        exact fn2_evalVal_congr_nonLocal M₀ (fun v _ _ _ hp => h v hp) f va vb
  | .app3 f a b c, hv => by
    simp only [noPartVar, Bool.and_eq_true] at hv
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := hv
    cases f <;> try simp [isNoEnvFn3] at hf
    all_goals simp only [SymTerm.evalVal, evalVal_noPartVar h ha, evalVal_noPartVar h hb, evalVal_noPartVar h hc]

theorem evalInt_accessValEnv_noPartVar {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p : Nat} {iters : List (Nat × Nat)} {e : SymTerm} (hnp : noPartVar e = true) :
    evalInt (accessValEnv cuts L cid t p iters) M₀ e =
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ e := by
  unfold evalInt
  rw [evalVal_noPartVar (env₂ := iterListEnv (cutThreadEnv cuts L cid t) iters) (fun v hv => by
    cases v with
    | accessPart => exact absurd rfl hv
    | iter d => simp only [accessValEnv, iterListEnv]; cases iters.lookup d <;> rfl
    | _ => rfl) hnp]

/-- Whether an `SReg` is CTA-uniform (same value for every thread `t` in a CTA in `threadEnv L cid t`). -/
def isUniformSReg : SReg → Bool
  | .tidX | .tidY | .tidZ | .laneid
  | .clusterCtarank | .clusterCtaidX | .clusterCtaidY | .clusterCtaidZ => false
  | _ => true

/-- Whether a `SymTerm` is CTA-uniform (no `tid`, thread-varying `sreg`, `iter`, `accessPart`, or env-capturing `Fn3`). -/
def isUniformTerm : SymTerm → Bool
  | .const _ | .unknown => true
  | .var .tid | .var (.iter _) | .var .accessPart => false
  | .var (.sreg s) => isUniformSReg s
  | .var _ => true
  | .app1 _ a => isUniformTerm a
  | .app2 _ a b => isUniformTerm a && isUniformTerm b
  | .app3 f a b c => isNoEnvFn3 f && isUniformTerm a && isUniformTerm b && isUniformTerm c

theorem evalVal_isUniformTerm {env₁ env₂ : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (h : ∀ v, v ≠ .tid → (∀ s, isUniformSReg s = false → v ≠ .sreg s) → (∀ d, v ≠ .iter d) → v ≠ .accessPart → env₁ v = env₂ v) :
    ∀ {e : SymTerm}, isUniformTerm e = true → e.evalVal env₁ M₀ = e.evalVal env₂ M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, hv => by
    cases v with
    | tid | iter _ | accessPart => cases hv
    | sreg s =>
      simp only [isUniformTerm] at hv
      exact h (.sreg s) (by intro he; cases he) (fun s' hs' he => by injection he with heq; subst heq; rw [hv] at hs'; cases hs') (fun _ he => by cases he) (by intro he; cases he)
    | _ => exact h _ (by intro he; cases he) (fun _ _ he => by cases he) (fun _ he => by cases he) (by intro he; cases he)
  | .app1 f a, hv => by
    simp only [isUniformTerm] at hv
    simp only [SymTerm.evalVal, evalVal_isUniformTerm h hv]
  | .app2 f a b, hv => by
    simp only [isUniformTerm, Bool.and_eq_true] at hv
    simp only [SymTerm.evalVal, evalVal_isUniformTerm h hv.1, evalVal_isUniformTerm h hv.2]
    cases a.evalVal env₂ M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal env₂ M₀ with
      | none => rfl
      | some vb =>
        exact fn2_evalVal_congr_nonLocal M₀ (fun v ht hs hi hp => h v ht (fun s _ => hs s) hi hp) f va vb
  | .app3 f a b c, hv => by
    simp only [isUniformTerm, Bool.and_eq_true] at hv
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := hv
    cases f <;> try simp [isNoEnvFn3] at hf
    all_goals simp only [SymTerm.evalVal, evalVal_isUniformTerm h ha, evalVal_isUniformTerm h hb, evalVal_isUniformTerm h hc]

private theorem threadEnv_uniform_sreg {L : Launch 𝕜} {cid : Dim3} {t₁ t₂ : Nat}
    {s : SReg} (hu : isUniformSReg s = true) :
    threadEnv L cid t₁ (.sreg s) = threadEnv L cid t₂ (.sreg s) := by
  cases s <;> first | rfl | cases hu

theorem evalInt_uniform_access_to_thread {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t₁ t₂ p₁ : Nat} {it₁ : List (Nat × Nat)} {e : SymTerm} (hu : isUniformTerm e = true) :
    evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ e = evalInt (cutThreadEnv cuts L cid t₂) M₀ e := by
  unfold evalInt
  rw [evalVal_isUniformTerm (env₂ := cutThreadEnv cuts L cid t₂) (fun v h1 hs h2 h3 => by
    cases v with
    | tid => exact absurd rfl h1
    | sreg s =>
      cases hsu : isUniformSReg s with
      | false => exact absurd rfl (hs s hsu)
      | true =>
        simp only [accessValEnv, cutThreadEnv, withCutVal]
        exact threadEnv_uniform_sreg hsu
    | iter d => exact absurd rfl (h2 d)
    | accessPart => exact absurd rfl h3
    | _ => rfl) hu]

theorem evalInt_uniform_thread_congr {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t₁ t₂ : Nat} {e : SymTerm} (hu : isUniformTerm e = true) :
    evalInt (cutThreadEnv cuts L cid t₁) M₀ e = evalInt (cutThreadEnv cuts L cid t₂) M₀ e := by
  unfold evalInt
  rw [evalVal_isUniformTerm (env₂ := cutThreadEnv cuts L cid t₂) (fun v h1 hs h2 h3 => by
    cases v with
    | tid => exact absurd rfl h1
    | sreg s =>
      cases hsu : isUniformSReg s with
      | false => exact absurd rfl (hs s hsu)
      | true =>
        simp only [cutThreadEnv, withCutVal]
        exact threadEnv_uniform_sreg hsu
    | iter d => exact absurd rfl (h2 d)
    | accessPart => exact absurd rfl h3
    | _ => rfl) hu]

/-! ### 3A. `allEvaluatedThreadsTagged` CTA & Copy Thread Lookup -/

theorem allEvaluatedThreadsTagged_cta_get (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    {t : Nat} {grp : SyncGroupSummary}
    (hdyn : S.dynamicCopyWg = false ∧ S.usesExtEval = false ∧ S.explicitWarpSync = false) (ht : t < S.ntid)
    (hfind : S.groups.find? (fun g => g.threads.contains t) = some grp) :
    (S.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? =
      some (DlfSummary.numberRawActsTagged (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1).1 := by
  unfold DlfSummary.allEvaluatedThreadsTagged
  simp only [hdyn.1, hdyn.2.1, hdyn.2.2, Bool.false_eq_true, ↓reduceIte, List.getElem?_toArray]
  rw [List.getElem?_append_left (by simp [ht])]
  simp only [List.getElem?_map, List.getElem?_range ht, Option.map_some, hfind]

theorem allEvaluatedThreadsTagged_copy_mem (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    {t : Nat} {grp : SyncGroupSummary} {cp : List (SyncActTag × SyncAct × ℤ)}
    (hdyn : S.dynamicCopyWg = false ∧ S.usesExtEval = false ∧ S.explicitWarpSync = false) (ht : t < S.ntid)
    (hfind : S.groups.find? (fun g => g.threads.contains t) = some grp)
    (hcp : cp ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).2) :
    ∃ tidC : Nat, (S.allEvaluatedThreadsTagged L cid M₀ cuts)[tidC]? = some cp := by
  let f : Nat → (List (SyncActTag × SyncAct × ℤ) × List (Nat × Nat)) × List (List (SyncActTag × SyncAct × ℤ)) :=
    fun u => match S.groups.find? (fun g => g.threads.contains u) with
      | none => (([], []), [])
      | some g =>
        let (raw, copies) := DlfSummary.evalItemsTagged u (cutThreadEnv cuts L cid u) M₀ [] [] g.items
        (DlfSummary.numberRawActsTagged raw, copies)
  have hmem : cp ∈ ((List.range S.ntid).map f).flatMap (·.2) := by
    refine List.mem_flatMap.mpr ⟨f t, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩, ?_⟩
    simp only [f, hfind]; exact hcp
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨S.ntid + k, ?_⟩
  unfold DlfSummary.allEvaluatedThreadsTagged
  simp only [hdyn.1, hdyn.2.1, hdyn.2.2, Bool.false_eq_true, ↓reduceIte, List.getElem?_toArray]
  have hlen : (((List.range S.ntid).map f).map (·.1.1)).length = S.ntid := by simp
  change ((((List.range S.ntid).map f).map (·.1.1)) ++ (((List.range S.ntid).map f).flatMap (·.2)))[S.ntid + k]? = some cp
  rw [List.getElem?_append_right (by omega), hlen, show S.ntid + k - S.ntid = k by omega,
    List.getElem?_eq_getElem hk_lt, hk_eq]

/-! ### 3B. `numberRawActsTagged` Preservation & Top-Level `bar.sync 0` Tracking -/

theorem numberRawActsTagged_foldl_append
    (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)) :
    ∃ tail,
      (raw.foldl (init := (acc, cnts)) fun (a, c) (tag, act, fixedNum, isSym) =>
        if !isSym then (a ++ [(tag, act, fixedNum)], c)
        else match act with
          | .contrib o amt =>
            let r := (c.lookup o).getD 0
            let c' := (o, r + 1) :: c.filter (·.1 != o)
            (a ++ [(tag, .contrib o amt, (r : ℤ)), (tag, .waitRound o, (r : ℤ))], c')
          | _ => (a, c)).1 = acc ++ tail := by
  induction raw generalizing acc cnts with
  | nil => exact ⟨[], by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨tag, act, fixedNum, isSym⟩
    simp only [List.foldl_cons]
    by_cases hns : !isSym
    · simp only [hns, ↓reduceIte]
      obtain ⟨tail, ht⟩ := ih (acc ++ [(tag, act, fixedNum)]) cnts
      exact ⟨(tag, act, fixedNum) :: tail, by simpa [List.append_assoc] using ht⟩
    · simp only [hns, Bool.false_eq_true, ↓reduceIte]
      cases act with
      | contrib o amt =>
        let r := (cnts.lookup o).getD 0
        obtain ⟨tail, ht⟩ := ih (acc ++ [(tag, .contrib o amt, (r : ℤ)), (tag, .waitRound o, (r : ℤ))])
          ((o, r + 1) :: cnts.filter (·.1 != o))
        exact ⟨(tag, .contrib o amt, (r : ℤ)) :: (tag, .waitRound o, (r : ℤ)) :: tail,
          by simpa [List.append_assoc] using ht⟩
      | waitParity _ _ | waitRound _ => exact ih acc cnts

private theorem numberRawActsTagged_foldl_mem_nonSym
    {raw : List (SyncActTag × SyncAct × ℤ × Bool)}
    {acc : List (SyncActTag × SyncAct × ℤ)} {cnts : List (Nat × Nat)}
    {tag : SyncActTag} {act : SyncAct} {n : ℤ}
    (hmem : (tag, act, n, false) ∈ raw) :
    ∃ idx ≥ acc.length,
      (raw.foldl (init := (acc, cnts)) fun (a, c) (tg, ac, fn, isSym) =>
        if !isSym then (a ++ [(tg, ac, fn)], c)
        else match ac with
          | .contrib o amt =>
            let r := (c.lookup o).getD 0
            let c' := (o, r + 1) :: c.filter (·.1 != o)
            (a ++ [(tg, .contrib o amt, (r : ℤ)), (tg, .waitRound o, (r : ℤ))], c')
          | _ => (a, c)).1[idx]? = some (tag, act, n) := by
  induction raw generalizing acc cnts with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨tg, ac, fn, isSym⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with h0 | htl
    · injection h0 with h1 h23; injection h23 with h2 h34; injection h34 with h3 h4
      subst h1; subst h2; subst h3; subst h4
      simp only [Bool.not_false, ↓reduceIte]
      obtain ⟨tail, htail⟩ := numberRawActsTagged_foldl_append tl (acc ++ [(tag, act, n)]) cnts
      refine ⟨acc.length, le_refl _, ?_⟩
      rw [htail, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    · by_cases hns : !isSym
      · simp only [hns, ↓reduceIte]
        obtain ⟨idx, hge, hget⟩ := ih (acc := acc ++ [(tg, ac, fn)]) (cnts := cnts) htl
        exact ⟨idx, by simp at hge; omega, hget⟩
      · simp only [hns, Bool.false_eq_true, ↓reduceIte]
        cases ac with
        | contrib o amt =>
          let r := (cnts.lookup o).getD 0
          obtain ⟨idx, hge, hget⟩ := ih (acc := acc ++ [(tg, .contrib o amt, (r : ℤ)), (tg, .waitRound o, (r : ℤ))])
            (cnts := (o, r + 1) :: cnts.filter (·.1 != o)) htl
          exact ⟨idx, by simp at hge; omega, hget⟩
        | waitParity _ _ | waitRound _ => exact ih htl

theorem numberRawActsTagged_mem_nonSym
    {raw : List (SyncActTag × SyncAct × ℤ × Bool)}
    {tag : SyncActTag} {act : SyncAct} {n : ℤ}
    (hmem : (tag, act, n, false) ∈ raw) :
    ∃ idx : Nat, (DlfSummary.numberRawActsTagged raw).1[idx]? = some (tag, act, n) := by
  obtain ⟨idx, _, hget⟩ := numberRawActsTagged_foldl_mem_nonSym (acc := []) (cnts := []) hmem
  exact ⟨idx, hget⟩

/-- Whether a list of `SyncItemSummary` contains only non-symmetric operations (`warpCollective`,
`cpIssue`, `cpWait`, and nested loops of the same), so it never modifies symmetric barrier round
counters in `numberRawActsTagged`. -/
def itemsNoSymOpGo : Nat → List SyncItemSummary → Bool
  | 0, _ => false
  | _, [] => true
  | fuel + 1, .op _ _ _ (.warpCollective _ _) _ :: rest
  | fuel + 1, .op _ _ _ (.cpIssue _ _) _ :: rest
  | fuel + 1, .op _ _ _ (.cpWait _) _ :: rest =>
    itemsNoSymOpGo fuel rest
  | fuel + 1, .loop _ _ _ _ _ _ body :: rest =>
    itemsNoSymOpGo fuel body && itemsNoSymOpGo fuel rest
  | _ + 1, _ :: _ => false

def itemsNoSymOp (items : List SyncItemSummary) : Bool := itemsNoSymOpGo 256 items

/-- Collect top-level CTA-uniform `bar.sync 0` items as `(place, guard)` pairs when all loops have
`itemsNoSymOp` (e.g., warp collectives and `cp.async` issue/wait loops) and no non-`barSync 0`
symmetric ops exist. Pure structural recursion. -/
def topBar0SkelPlaced (ntid : Nat) : List SyncItemSummary → Option (List (Nat × SymTerm))
  | [] => some []
  | .op _ place g (.barSync 0 cnt?) _ :: rest =>
    if isUniformTerm g && cnt?.all (· == ntid) then
      (topBar0SkelPlaced ntid rest).map ((place, g) :: ·)
    else none
  | .op _ _ _ (.warpCollective _ _) _ :: rest
  | .op _ _ _ (.cpIssue _ _) _ :: rest
  | .op _ _ _ (.cpWait _) _ :: rest
  | .op _ _ _ (.mbarArrive _ _ _ _) _ :: rest
  | .op _ _ _ (.mbarExpectTx _ _) _ :: rest
  | .op _ _ _ (.mbarWaitParity _ _) _ :: rest
  | .op _ _ _ (.tmaLoad _ _) _ :: rest
  | .op _ _ _ (.tmaLoadAt _ _ _) _ :: rest =>
    topBar0SkelPlaced ntid rest
  | .loop _ _ _ _ _ _ body :: rest =>
    if itemsNoSymOp body then topBar0SkelPlaced ntid rest else none
  | _ :: _ => none

theorem numberRawActsTagged_foldl_noSym
    (xs : List (SyncActTag × SyncAct × ℤ × Bool))
    (hns : ∀ x ∈ xs, x.2.2.2 = false)
    (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)) :
    xs.foldl (init := (acc, cnts)) (fun (a, c) (tg, ac, fn, isSym) =>
      if !isSym then (a ++ [(tg, ac, fn)], c)
      else match ac with
        | .contrib o amt =>
          let r := (c.lookup o).getD 0
          let c' := (o, r + 1) :: c.filter (·.1 != o)
          (a ++ [(tg, .contrib o amt, (r : ℤ)), (tg, .waitRound o, (r : ℤ))], c')
        | _ => (a, c)) = (acc ++ xs.map (fun x => (x.1, x.2.1, x.2.2.1)), cnts) := by
  induction xs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨tg, ac, fn, isSym⟩
    have hhd : isSym = false := hns _ (List.mem_cons_self ..)
    subst hhd
    simp only [List.foldl_cons, Bool.not_false, ↓reduceIte, List.map_cons]
    rw [ih (fun x hx => hns x (List.mem_cons_of_mem _ hx)) (acc ++ [(tg, ac, fn)])]
    simp [List.append_assoc]

theorem evalItemsTagged_noSymOp (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) :
    ∀ (fuel : Nat) (body : List SyncItemSummary) (iters : List (Nat × Nat)),
      itemsNoSymOpGo fuel body = true →
      ∀ x ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters body).1, x.2.2.2 = false
  | 0, _, _, h => by simp [itemsNoSymOpGo] at h
  | fuel + 1, [], _, _ => by simp [DlfSummary.evalItemsTagged]
  | fuel + 1, item :: rest, iters, h => by
    cases item with
    | op site place guard op num =>
      cases op with
      | warpCollective _ _ =>
        simp only [itemsNoSymOpGo] at h
        have hrest := evalItemsTagged_noSymOp t env M₀ pathPfx fuel rest iters h
        intro x hx; simp only [DlfSummary.evalItemsTagged] at hx
        split_ifs at hx <;> exact hrest x (by simpa using hx)
      | cpIssue sl gr =>
        simp only [itemsNoSymOpGo] at h
        have hrest := evalItemsTagged_noSymOp t env M₀ pathPfx fuel rest iters h
        intro x hx; simp only [DlfSummary.evalItemsTagged] at hx
        split_ifs at hx
        · exact hrest x (by simpa using hx)
        · simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hx
          rcases hx with rfl | hr
          · rfl
          · exact hrest x hr
      | cpWait gr =>
        simp only [itemsNoSymOpGo] at h
        have hrest := evalItemsTagged_noSymOp t env M₀ pathPfx fuel rest iters h
        intro x hx; simp only [DlfSummary.evalItemsTagged] at hx
        split_ifs at hx
        · exact hrest x (by simpa using hx)
        · simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hx
          rcases hx with rfl | hr
          · rfl
          · exact hrest x hr
      | _ => simp [itemsNoSymOpGo] at h
    | loop d site place lg trips th inner =>
      simp only [itemsNoSymOpGo, Bool.and_eq_true] at h
      have hrest := evalItemsTagged_noSymOp t env M₀ pathPfx fuel rest iters h.2
      have hfold : ∀ (ks : List Nat) (a0 : List (SyncActTag × SyncAct × ℤ × Bool))
          (c0 : List (List (SyncActTag × SyncAct × ℤ))),
          (∀ x ∈ a0, x.2.2.2 = false) →
          ∀ x ∈ (ks.foldl (fun (aA, cA) k =>
            let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ (pathPfx ++ [place]) ((d, k) :: iters) inner
            (aA ++ bA, cA ++ bC)) (a0, c0)).1, x.2.2.2 = false := by
        intro ks
        induction ks with
        | nil => intro a0 c0 ha0 x hx; exact ha0 x hx
        | cons k ks' ihk =>
          intro a0 c0 ha0 x hx
          dsimp only [List.foldl_cons] at hx
          apply ihk (a0 ++ (DlfSummary.evalItemsTagged t env M₀ (pathPfx ++ [place]) ((d, k) :: iters) inner).1) _ _ x hx
          intro y hy
          rcases List.mem_append.mp hy with h1 | h2
          · exact ha0 y h1
          · exact evalItemsTagged_noSymOp t env M₀ (pathPfx ++ [place]) fuel inner ((d, k) :: iters) h.1 y h2
      intro x hx; simp only [DlfSummary.evalItemsTagged] at hx
      split_ifs at hx
      · exact hrest x (by simpa using hx)
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hfold _ [] [] (fun _ hm => by cases hm) x h1
        · exact hrest x h2

/-- Extract the exact sequence of symmetric `bar.sync 0` entries produced by `evalItemsTagged` under
`topBar0SkelPlaced`, tracking both `(barObjId 0)` round count and prefix ordering for 2-hop waits. -/
private theorem evalItemsTagged_topBar0_foldl
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid : Nat} :
    ∀ {items : List SyncItemSummary} {skel : List (Nat × SymTerm)},
      topBar0SkelPlaced ntid items = some skel →
      ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
        let raw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] items).1
        let res := raw.foldl (init := (acc, cnts)) fun (a, c) (tg, ac, fn, isSym) =>
          if !isSym then (a ++ [(tg, ac, fn)], c)
          else match ac with
            | .contrib o amt =>
              let r := (c.lookup o).getD 0
              let c' := (o, r + 1) :: c.filter (·.1 != o)
              (a ++ [(tg, .contrib o amt, (r : ℤ)), (tg, .waitRound o, (r : ℤ))], c')
            | _ => (a, c)
        (∀ (barIdx bp : Nat) (gb : SymTerm), skel[barIdx]? = some (bp, gb) →
          evalInt (cutThreadEnv cuts L cid t) M₀ gb = some 1 →
          let r := (cnts.lookup (barObjId 0)).getD 0 +
            ((skel.take barIdx).filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length
          ∃ idx ≥ acc.length,
            res.1[idx]? = some ({ issuerTid := t, path := [bp], iters := [], isCopy := false },
              .contrib (barObjId 0) 1, (r : ℤ)) ∧
            res.1[idx + 1]? = some ({ issuerTid := t, path := [bp], iters := [], isCopy := false },
              .waitRound (barObjId 0), (r : ℤ))) ∧ True := by
  intro items
  induction items with
  | nil =>
    intro skel hsk acc cnts
    simp only [topBar0SkelPlaced, Option.some.injEq] at hsk; subst hsk
    exact ⟨fun _ _ _ h => by simp at h, trivial⟩
  | cons item rest ih =>
    intro skel hsk acc cnts
    refine ⟨?_, trivial⟩
    cases item with
    | op site place g op num =>
      cases op with
      | barSync id cnt? =>
        cases id with
        | zero =>
          simp only [topBar0SkelPlaced] at hsk
          split_ifs at hsk with hc
          simp only [Option.map_eq_some_iff] at hsk
          obtain ⟨skRest, hskRest, rfl⟩ := hsk
          simp only [Bool.and_eq_true] at hc
          have huni := hc.1
          have hiter : iterListEnv (cutThreadEnv cuts L cid t) [] = cutThreadEnv cuts L cid t := by
            funext v; cases v <;> rfl
          have hgd0 : evalInt (cutThreadEnv cuts L cid t) M₀ g = evalInt (cutThreadEnv cuts L cid 0) M₀ g :=
            evalInt_uniform_thread_congr huni
          intro barIdx bp gb hget hgb
          by_cases hgd : evalInt (cutThreadEnv cuts L cid t) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false := by
              rw [hiter]; simp [hgd]
            have hgd0_1 : evalInt (cutThreadEnv cuts L cid 0) M₀ g = some 1 := by rw [← hgd0]; exact hgd
            let r0 := (cnts.lookup (barObjId 0)).getD 0
            let tag0 : SyncActTag := { issuerTid := t, path := [place], iters := [], isCopy := false }
            let acc1 := acc ++ [(tag0, .contrib (barObjId 0) 1, (r0 : ℤ)), (tag0, .waitRound (barObjId 0), (r0 : ℤ))]
            let cnts1 := (barObjId 0, r0 + 1) :: cnts.filter (·.1 != barObjId 0)
            have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
                (.op site place g (.barSync 0 cnt?) num :: rest)).1 =
                (tag0, .contrib (barObjId 0) 1, (0 : ℤ), true) ::
                  (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
              simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hne, tag0]
            cases barIdx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
              obtain ⟨rfl, rfl⟩ := hget
              obtain ⟨tail, htail⟩ := numberRawActsTagged_foldl_append
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 acc1 cnts1
              refine ⟨acc.length, le_refl _, ?_, ?_⟩
              · simp only [hstep, List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                change (List.foldl _ (acc1, cnts1) _).1[acc.length]? = _
                rw [htail]; simp only [acc1, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
                simp [tag0, r0]
              · simp only [hstep, List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                change (List.foldl _ (acc1, cnts1) _).1[acc.length + 1]? = _
                rw [htail]; simp only [acc1, List.append_assoc,
                  List.getElem?_append_right (Nat.le_succ acc.length),
                  show acc.length + 1 - acc.length = 1 by omega]
                simp [tag0, r0]
            | succ bi' =>
              simp only [List.getElem?_cons_succ] at hget
              obtain ⟨idx, hge, h1, h2⟩ := (ih hskRest acc1 cnts1).1 bi' bp gb hget hgb
              have hcnt1 : (cnts1.lookup (barObjId 0)).getD 0 = r0 + 1 := by simp [cnts1]
              have htake : (((place, g) :: skRest).take (bi' + 1)).filter
                  (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1) =
                  (place, g) :: (skRest.take bi').filter
                    (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1) := by
                simp [List.take_succ_cons, List.filter_cons, hgd0_1]
              refine ⟨idx, by simp [acc1] at hge; omega, ?_, ?_⟩
              · simp only [hstep, List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [htake]; simp only [List.length_cons]
                have hreq : (cnts1.lookup (barObjId 0)).getD 0 + ((skRest.take bi').filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length =
                    r0 + (((skRest.take bi').filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length + 1) := by
                  rw [hcnt1]; omega
                rw [hreq] at h1
                simpa [acc1, cnts1, r0, tag0] using h1
              · simp only [hstep, List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [htake]; simp only [List.length_cons]
                have hreq : (cnts1.lookup (barObjId 0)).getD 0 + ((skRest.take bi').filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length =
                    r0 + (((skRest.take bi').filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length + 1) := by
                  rw [hcnt1]; omega
                rw [hreq] at h2
                simpa [acc1, cnts1, r0, tag0] using h2
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true := by
              rw [hiter]; simp [bne, hgd]
            have hgd0_ne : (evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1) = false := by
              rw [← hgd0]; exact beq_false_of_ne hgd
            have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
                (.op site place g (.barSync 0 cnt?) num :: rest)).1 =
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
              simp [DlfSummary.evalItemsTagged, hne]
            cases barIdx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
              obtain ⟨_, rfl⟩ := hget; exact absurd hgb hgd
            | succ bi' =>
              simp only [List.getElem?_cons_succ] at hget
              obtain ⟨idx, hge, h1, h2⟩ := (ih hskRest acc cnts).1 bi' bp gb hget hgb
              have htake : (((place, g) :: skRest).take (bi' + 1)).filter
                  (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1) =
                  (skRest.take bi').filter
                    (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1) := by
                simp [List.take_succ_cons, List.filter_cons, hgd0_ne]
              refine ⟨idx, hge, ?_, ?_⟩
              · simp only [hstep, htake]; exact h1
              · simp only [hstep, htake]; exact h2
        | succ _ => simp [topBar0SkelPlaced] at hsk
      | warpCollective kind mask =>
        simp only [topBar0SkelPlaced] at hsk
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            (.op site place g (.warpCollective kind mask) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        intro barIdx bp gb hget hgb
        simp only [hstep]; exact (ih hsk acc cnts).1 barIdx bp gb hget hgb
      | cpIssue sl gr =>
        simp only [topBar0SkelPlaced] at hsk
        intro barIdx bp gb hget hgb
        simp only [DlfSummary.evalItemsTagged]
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [hgd, ↓reduceIte, List.nil_append]
          exact (ih hsk acc cnts).1 barIdx bp gb hget hgb
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          simp only [hgd', Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            List.foldl_cons, Bool.not_false]
          let slVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ sl).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := false },
            .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ))]
          obtain ⟨idx, hge, h1, h2⟩ := (ih hsk acc1 cnts).1 barIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
      | cpWait gr =>
        simp only [topBar0SkelPlaced] at hsk
        intro barIdx bp gb hget hgb
        simp only [DlfSummary.evalItemsTagged]
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [hgd, ↓reduceIte, List.nil_append]
          exact (ih hsk acc cnts).1 barIdx bp gb hget hgb
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          simp only [hgd', Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            List.foldl_cons, Bool.not_false]
          let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ gr).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false },
            .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ))]
          obtain ⟨idx, hge, h1, h2⟩ := (ih hsk acc1 cnts).1 barIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
      | mbarExpectTx b tx =>
        simp only [topBar0SkelPlaced] at hsk
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            (.op site place g (.mbarExpectTx b tx) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        intro barIdx bp gb hget hgb
        simp only [hstep]; exact (ih hsk acc cnts).1 barIdx bp gb hget hgb
      | mbarArrive b c tx rel =>
        simp only [topBar0SkelPlaced] at hsk
        intro barIdx bp gb hget hgb
        simp only [DlfSummary.evalItemsTagged]
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [hgd, ↓reduceIte, List.nil_append]
          exact (ih hsk acc cnts).1 barIdx bp gb hget hgb
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          simp only [hgd', Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            List.foldl_cons, Bool.not_false]
          let amt := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ c).getD (1 : ℤ)).toNat
          let nv := (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ num).getD (0 : ℤ)
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := rel },
            .contrib (mbarObjId b) (max 1 amt), nv)]
          obtain ⟨idx, hge, h1, h2⟩ := (ih hsk acc1 cnts).1 barIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
      | mbarWaitParity b par =>
        simp only [topBar0SkelPlaced] at hsk
        intro barIdx bp gb hget hgb
        simp only [DlfSummary.evalItemsTagged]
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [hgd, ↓reduceIte, List.nil_append]
          exact (ih hsk acc cnts).1 barIdx bp gb hget hgb
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          simp only [hgd', Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            List.foldl_cons, Bool.not_false]
          let pv := (((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ par).getD (0 : ℤ)) % 2).toNat
          let nv := (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ num).getD (0 : ℤ)
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false },
            .waitParity (mbarObjId b) pv, nv)]
          obtain ⟨idx, hge, h1, h2⟩ := (ih hsk acc1 cnts).1 barIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
      | tmaLoad b bt =>
        simp only [topBar0SkelPlaced] at hsk
        intro barIdx bp gb hget hgb
        simp only [DlfSummary.evalItemsTagged]
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [hgd, ↓reduceIte, List.nil_append]
          exact (ih hsk acc cnts).1 barIdx bp gb hget hgb
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          simp only [hgd', Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            List.foldl_cons, Bool.not_false]
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := false },
            .contrib (copyObjId site) 1, (0 : ℤ))]
          obtain ⟨idx, hge, h1, h2⟩ := (ih hsk acc1 cnts).1 barIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
      | tmaLoadAt b sl bt =>
        simp only [topBar0SkelPlaced] at hsk
        intro barIdx bp gb hget hgb
        simp only [DlfSummary.evalItemsTagged]
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [hgd, ↓reduceIte, List.nil_append]
          exact (ih hsk acc cnts).1 barIdx bp gb hget hgb
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          simp only [hgd', Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            List.foldl_cons, Bool.not_false]
          let slVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ sl).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := false },
            .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ))]
          obtain ⟨idx, hge, h1, h2⟩ := (ih hsk acc1 cnts).1 barIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, h1, h2⟩
      | _ => simp [topBar0SkelPlaced] at hsk
    | loop d site place lg trips th body =>
      simp only [topBar0SkelPlaced] at hsk; split_ifs at hsk with hnb
      have hnsLoop : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
          [.loop d site place lg trips th body]).1, x.2.2.2 = false := by
        have hok : itemsNoSymOpGo 257 [.loop d site place lg trips th body] = true := by
          simp [itemsNoSymOpGo]; exact hnb
        exact evalItemsTagged_noSymOp t (cutThreadEnv cuts L cid t) M₀ [] 257 _ [] hok
      have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
          (.loop d site place lg trips th body :: rest)).1 =
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            [.loop d site place lg trips th body]).1 ++
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
        simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
      intro barIdx bp gb hget hgb
      rw [hsplit, List.foldl_append, numberRawActsTagged_foldl_noSym _ hnsLoop acc cnts]
      obtain ⟨idx, hge, h1, h2⟩ := (ih hsk (acc ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
        [.loop d site place lg trips th body]).1.map (fun x => (x.1, x.2.1, x.2.2.1))) cnts).1 barIdx bp gb hget hgb
      exact ⟨idx, by simp at hge; omega, h1, h2⟩

/-- General 1-hop `SyncModel.Before` witness across a CTA-uniform top-level `bar.sync 0` at index
`barIdx` (works across arbitrary groups with matching `topBar0SkelPlaced` guard prefixes). -/
theorem syncBefore_of_topBar0 {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List (Nat × SymTerm)} {barIdx bp₁ bp₂ : Nat} {gb : SymTerm}
    (he₁ : a₁.engine = false) (hpr : a₁.async = true ∨ a₂.async = false)
    (ht₁ : t₁ < S.sync.ntid) (ht₂ : t₂ < S.sync.ntid)
    (hfind₁ : S.sync.groups.find? (fun g => g.threads.contains t₁) = some grp₁)
    (hfind₂ : S.sync.groups.find? (fun g => g.threads.contains t₂) = some grp₂)
    (hsk₁ : topBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : topBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂)
    (hget₁ : sk₁[barIdx]? = some (bp₁, gb))
    (hget₂ : sk₂[barIdx]? = some (bp₂, gb))
    (hpfx : (sk₁.take barIdx).map (·.2) = (sk₂.take barIdx).map (·.2))
    (hgb : evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1)
    (hpos₁ : ProgramPosLe a₁.syncPath it₁ [bp₁] [])
    (hpos₂ : ProgramPosLt [bp₂] [] a₂.syncPath it₂)
    (hdyn : S.sync.dynamicCopyWg = false ∧ S.sync.usesExtEval = false ∧ S.sync.explicitWarpSync = false)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  have huni : isUniformTerm gb = true := by
    have hgo : ∀ {items : List SyncItemSummary} {sk : List (Nat × SymTerm)},
        topBar0SkelPlaced S.sync.ntid items = some sk → ∀ x ∈ sk, isUniformTerm x.2 = true := by
      intro items
      induction items with
      | nil => intro sk h x hx; simp [topBar0SkelPlaced] at h; subst h; cases hx
      | cons it rs ih =>
        intro sk h x hx
        cases it with
        | op _ p g op _ =>
          cases op with
          | barSync id _ =>
            cases id with
            | zero =>
              simp only [topBar0SkelPlaced] at h; split_ifs at h with hc
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨sk', hsk', rfl⟩ := h
              simp only [Bool.and_eq_true] at hc
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hc.1
              · exact ih hsk' x hx'
            | succ _ => simp [topBar0SkelPlaced] at h
          | warpCollective _ _ | cpIssue _ _ | cpWait _
          | mbarArrive _ _ _ _ | mbarExpectTx _ _ | mbarWaitParity _ _ | tmaLoad _ _ | tmaLoadAt _ _ _ =>
            exact ih h x hx
          | _ => simp [topBar0SkelPlaced] at h
        | loop _ _ _ _ _ _ bd =>
          simp only [topBar0SkelPlaced] at h; split_ifs at h; exact ih h x hx
    exact hgo hsk₁ (bp₁, gb) (List.mem_of_getElem? hget₁)
  have hgb₁ : evalInt (cutThreadEnv cuts L cid t₁) M₀ gb = some 1 := by
    rw [evalInt_uniform_thread_congr (t₂ := 0) huni]; exact hgb
  have hgb₂ : evalInt (cutThreadEnv cuts L cid t₂) M₀ gb = some 1 := by
    rw [evalInt_uniform_thread_congr (t₂ := 0) huni]; exact hgb
  obtain ⟨idx₁, _, hc₁, _⟩ := (evalItemsTagged_topBar0_foldl cuts L cid M₀ hsk₁ [] []).1 barIdx bp₁ gb hget₁ hgb₁
  obtain ⟨idx₂, _, _, hw₂⟩ := (evalItemsTagged_topBar0_foldl cuts L cid M₀ hsk₂ [] []).1 barIdx bp₂ gb hget₂ hgb₂
  have hcta₁ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
  have hcta₂ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
  have hreq : ((sk₁.take barIdx).filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length =
      ((sk₂.take barIdx).filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length := by
    have hfl : ∀ (xs : List (Nat × SymTerm)) (pred : SymTerm → Bool),
        (xs.filter (fun p => pred p.2)).length = ((xs.map (·.2)).filter pred).length := by
      intro xs pred
      induction xs with
      | nil => rfl
      | cons x rest ihx =>
        simp only [List.filter_cons, List.map_cons]
        cases pred x.2 <;> simp [ihx]
    rw [hfl (sk₁.take barIdx) (fun g => evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1),
        hfl (sk₂.take barIdx) (fun g => evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1), hpfx]
  exact DrfSummary.syncBefore_of_tagged_one_hop hcta₁ hc₁ rfl
    ⟨rfl, by simp [he₁, hpos₁]⟩
    hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, hpos₂⟩
    (by simp [hreq]) hE (Or.inl (by simp [hreq]))
    (fun ha₁ ha₂ => by rcases hpr with h | h <;> simp_all)

/-! ### 3C. `cp.async` Tagged Action Lookup (`cpIssue` & `cpWait` 1-Hop and 2-Hop) -/

theorem evalItemsTagged_mem_top_cpIssue {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {site place : Nat} {gIss sl num : SymTerm} {items : List SyncItemSummary}
    (hmem : .op site place gIss (.cpIssue sl sl) num ∈ items)
    (hgd : evalInt env M₀ gIss = some 1) :
    let slVal := ((evalInt env M₀ sl).getD (0 : ℤ)).toNat
    let ctag : SyncActTag := { issuerTid := t, path := [place], iters := [], isCopy := true }
    [(ctag, .waitParity (copyObjId (2 * slVal)) 0, (0 : ℤ)),
     (ctag, .contrib (copyObjId (2 * slVal + 1)) 1, (0 : ℤ))] ∈
      (DlfSummary.evalItemsTagged t env M₀ [] [] items).2 := by
  induction items with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hiter : iterListEnv env [] = env := by funext v; cases v <;> rfl
      have hne : (evalInt env M₀ gIss != some 1) = false := by simp [hgd]
      simp only [DlfSummary.evalItemsTagged, hiter, hne, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil, List.nil_append]
      exact List.mem_append_left _ (List.mem_cons_self ..)
    · unfold DlfSummary.evalItemsTagged; dsimp only
      exact List.mem_append_right _ (ih htl)

private theorem evalItemsTagged_mem_body_cpIssue {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pathPfx : List Nat} {iters : List (Nat × Nat)}
    {site place : Nat} {gIss sl num : SymTerm} {body : List SyncItemSummary}
    (hmem : .op site place gIss (.cpIssue sl sl) num ∈ body)
    (hgd : evalInt (iterListEnv env iters) M₀ gIss = some 1) :
    let slVal := ((evalInt (iterListEnv env iters) M₀ sl).getD (0 : ℤ)).toNat
    let ctag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters := iters, isCopy := true }
    [(ctag, .waitParity (copyObjId (2 * slVal)) 0, (0 : ℤ)),
     (ctag, .contrib (copyObjId (2 * slVal + 1)) 1, (0 : ℤ))] ∈
      (DlfSummary.evalItemsTagged t env M₀ pathPfx iters body).2 := by
  induction body with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hne : (evalInt (iterListEnv env iters) M₀ gIss != some 1) = false := by simp [hgd]
      simp only [DlfSummary.evalItemsTagged, hne, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil]
      exact List.mem_append_left _ (List.mem_cons_self ..)
    · unfold DlfSummary.evalItemsTagged; dsimp only
      exact List.mem_append_right _ (ih htl)

private theorem foldl_range_mem_snd {α β : Type} (f : Nat → List α × List β) :
    ∀ (n k : Nat) (initA : List α) (initB : List β) (x : β),
      k < n → x ∈ (f k).2 →
      x ∈ ((List.range n).foldl (init := (initA, initB)) fun (a, b) i => (a ++ (f i).1, b ++ (f i).2)).2 := by
  intro n
  induction n with
  | zero => intro k _ _ _ hk; omega
  | succ n ih =>
    intro k initA initB x hk hx
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact List.mem_append_left _ (ih k initA initB x hlt hx)
    · exact List.mem_append_right _ hx

private theorem foldl_range_mem_fst {α β : Type} (f : Nat → List α × List β) :
    ∀ (n k : Nat) (initA : List α) (initB : List β) (x : α),
      k < n → x ∈ (f k).1 →
      x ∈ ((List.range n).foldl (init := (initA, initB)) fun (a, b) i => (a ++ (f i).1, b ++ (f i).2)).1 := by
  intro n
  induction n with
  | zero => intro k _ _ _ hk; omega
  | succ n ih =>
    intro k initA initB x hk hx
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact List.mem_append_left _ (ih k initA initB x hlt hx)
    · exact List.mem_append_right _ hx

theorem evalItemsTagged_mem_loop_cpIssue {t k : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {lsite lp site place : Nat} {lg trips th gIss sl num : SymTerm}
    {body items : List SyncItemSummary}
    (hloop : .loop 0 lsite lp lg trips th body ∈ items)
    (hmem : .op site place gIss (.cpIssue sl sl) num ∈ body)
    (hlg : evalInt env M₀ lg = some 1)
    (hk : k < ((evalInt env M₀ trips).getD (0 : ℤ)).toNat)
    (hgd : evalInt (iterListEnv env [(0, k)]) M₀ gIss = some 1) :
    let slVal := ((evalInt (iterListEnv env [(0, k)]) M₀ sl).getD (0 : ℤ)).toNat
    let ctag : SyncActTag := { issuerTid := t, path := [lp, place], iters := [(0, k)], isCopy := true }
    [(ctag, .waitParity (copyObjId (2 * slVal)) 0, (0 : ℤ)),
     (ctag, .contrib (copyObjId (2 * slVal + 1)) 1, (0 : ℤ))] ∈
      (DlfSummary.evalItemsTagged t env M₀ [] [] items).2 := by
  induction items with
  | nil => cases hloop
  | cons hd tl ih =>
    rcases List.mem_cons.mp hloop with rfl | htl
    · have hiter : iterListEnv env [] = env := by funext v; cases v <;> rfl
      have hne : (evalInt env M₀ lg != some 1) = false := by simp [hlg]
      simp only [DlfSummary.evalItemsTagged, hiter, hne, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      apply List.mem_append_left
      exact foldl_range_mem_snd (fun i => DlfSummary.evalItemsTagged t env M₀ [lp] [(0, i)] body)
        _ k [] [] _ hk (evalItemsTagged_mem_body_cpIssue hmem hgd)
    · unfold DlfSummary.evalItemsTagged; dsimp only
      exact List.mem_append_right _ (ih htl)

theorem evalItemsTagged_mem_top_cpWait {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {site place : Nat} {gWt gr num : SymTerm} {items : List SyncItemSummary}
    (hmem : .op site place gWt (.cpWait gr) num ∈ items)
    (hgd : evalInt env M₀ gWt = some 1) :
    let grVal := ((evalInt env M₀ gr).getD (0 : ℤ)).toNat
    let wtag : SyncActTag := { issuerTid := t, path := [place], iters := [], isCopy := false }
    (wtag, .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ∈
      (DlfSummary.evalItemsTagged t env M₀ [] [] items).1 := by
  induction items with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hiter : iterListEnv env [] = env := by funext v; cases v <;> rfl
      have hne : (evalInt env M₀ gWt != some 1) = false := by simp [hgd]
      simp only [DlfSummary.evalItemsTagged, hiter, hne, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil, List.nil_append]
      exact List.mem_append_left _ (List.mem_cons_self ..)
    · unfold DlfSummary.evalItemsTagged; dsimp only
      exact List.mem_append_right _ (ih htl)

private theorem evalItemsTagged_mem_body_cpWait {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pathPfx : List Nat} {iters : List (Nat × Nat)}
    {site place : Nat} {gWt gr num : SymTerm} {body : List SyncItemSummary}
    (hmem : .op site place gWt (.cpWait gr) num ∈ body)
    (hgd : evalInt (iterListEnv env iters) M₀ gWt = some 1) :
    let grVal := ((evalInt (iterListEnv env iters) M₀ gr).getD (0 : ℤ)).toNat
    let wtag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters := iters, isCopy := false }
    (wtag, .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ∈
      (DlfSummary.evalItemsTagged t env M₀ pathPfx iters body).1 := by
  induction body with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hne : (evalInt (iterListEnv env iters) M₀ gWt != some 1) = false := by simp [hgd]
      simp only [DlfSummary.evalItemsTagged, hne, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil]
      exact List.mem_append_left _ (List.mem_cons_self ..)
    · unfold DlfSummary.evalItemsTagged; dsimp only
      exact List.mem_append_right _ (ih htl)

theorem evalItemsTagged_mem_loop_cpWait {t k : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {lsite lp site place : Nat} {lg trips th gWt gr num : SymTerm}
    {body items : List SyncItemSummary}
    (hloop : .loop 0 lsite lp lg trips th body ∈ items)
    (hmem : .op site place gWt (.cpWait gr) num ∈ body)
    (hlg : evalInt env M₀ lg = some 1)
    (hk : k < ((evalInt env M₀ trips).getD (0 : ℤ)).toNat)
    (hgd : evalInt (iterListEnv env [(0, k)]) M₀ gWt = some 1) :
    let grVal := ((evalInt (iterListEnv env [(0, k)]) M₀ gr).getD (0 : ℤ)).toNat
    let wtag : SyncActTag := { issuerTid := t, path := [lp, place], iters := [(0, k)], isCopy := false }
    (wtag, .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ∈
      (DlfSummary.evalItemsTagged t env M₀ [] [] items).1 := by
  induction items with
  | nil => cases hloop
  | cons hd tl ih =>
    rcases List.mem_cons.mp hloop with rfl | htl
    · have hiter : iterListEnv env [] = env := by funext v; cases v <;> rfl
      have hne : (evalInt env M₀ lg != some 1) = false := by simp [hlg]
      simp only [DlfSummary.evalItemsTagged, hiter, hne, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      apply List.mem_append_left
      exact foldl_range_mem_fst (fun i => DlfSummary.evalItemsTagged t env M₀ [lp] [(0, i)] body)
        _ k [] [] _ hk (evalItemsTagged_mem_body_cpWait hmem hgd)
    · unfold DlfSummary.evalItemsTagged; dsimp only
      exact List.mem_append_right _ (ih htl)

/-- Find a top-level `cpWait gr` item strictly before the `barIdx`-th `bar.sync 0` in `items` and
prove its resulting `waitParity` index strictly precedes that `bar.sync 0`'s `contrib` index! -/
def hasTopCpWaitBeforeBar0 (pWt : Nat) (gWt gr : SymTerm) : Nat → List SyncItemSummary → Bool
  | _, [] => false
  | barIdx, .op _ p g (.cpWait gr') _ :: rest =>
    if p == pWt && symTermEq g gWt && symTermEq gr' gr then true
    else hasTopCpWaitBeforeBar0 pWt gWt gr barIdx rest
  | 0, .op _ _ _ (.barSync 0 _) _ :: _ => false
  | barIdx + 1, .op _ _ _ (.barSync 0 _) _ :: rest =>
    hasTopCpWaitBeforeBar0 pWt gWt gr barIdx rest
  | barIdx, _ :: rest => hasTopCpWaitBeforeBar0 pWt gWt gr barIdx rest

private theorem evalItemsTagged_topCpWait_before_bar0
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid pWt : Nat} {gWt gr : SymTerm} :
    ∀ {items : List SyncItemSummary} {skel : List (Nat × SymTerm)} {barIdx bp : Nat} {gb : SymTerm},
      topBar0SkelPlaced ntid items = some skel →
      hasTopCpWaitBeforeBar0 pWt gWt gr barIdx items = true →
      skel[barIdx]? = some (bp, gb) →
      evalInt (cutThreadEnv cuts L cid t) M₀ gb = some 1 →
      evalInt (cutThreadEnv cuts L cid t) M₀ gWt = some 1 →
      ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
        let raw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] items).1
        let res := raw.foldl (init := (acc, cnts)) fun (a, c) (tg, ac, fn, isSym) =>
          if !isSym then (a ++ [(tg, ac, fn)], c)
          else match ac with
            | .contrib o amt =>
              let r := (c.lookup o).getD 0
              let c' := (o, r + 1) :: c.filter (·.1 != o)
              (a ++ [(tg, .contrib o amt, (r : ℤ)), (tg, .waitRound o, (r : ℤ))], c')
            | _ => (a, c)
        let r := (cnts.lookup (barObjId 0)).getD 0 +
          ((skel.take barIdx).filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length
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
    intro skel barIdx bp gb hsk hwb hget hgb hgw acc cnts
    cases item with
    | op site place g op num =>
      cases op with
      | cpWait gr' =>
        simp only [topBar0SkelPlaced] at hsk
        simp only [hasTopCpWaitBeforeBar0] at hwb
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
          obtain ⟨idxB, hgeB, hB, _⟩ := (evalItemsTagged_topBar0_foldl cuts L cid M₀ hsk acc1 cnts).1 barIdx bp gb hget hgb
          obtain ⟨tail, htail⟩ := numberRawActsTagged_foldl_append
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 acc1 cnts
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
              (.op site place g (.cpWait gr') num :: rest)).1 =
              ({ issuerTid := t, path := [place], iters := [], isCopy := false },
                .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ::
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hiter, hne, grVal]
          refine ⟨acc.length, idxB, le_refl _, by simp [acc1] at hgeB; omega, ?_, ?_⟩
          · rw [hstep]; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]
            change (List.foldl _ (acc1, cnts) _).1[acc.length]? = _
            rw [htail]; simp only [acc1, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
            rfl
          · rw [hstep]; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]
            exact hB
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
                List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hW
            · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hB
      | barSync id cnt? =>
        cases id with
        | zero =>
          cases barIdx with
          | zero => simp [hasTopCpWaitBeforeBar0] at hwb
          | succ bi' =>
            simp only [hasTopCpWaitBeforeBar0] at hwb
            simp only [topBar0SkelPlaced] at hsk; split_ifs at hsk with hc
            simp only [Option.map_eq_some_iff] at hsk
            obtain ⟨skRest, hskRest, rfl⟩ := hsk
            simp only [List.getElem?_cons_succ] at hget
            simp only [Bool.and_eq_true] at hc
            have hiter : iterListEnv (cutThreadEnv cuts L cid t) [] = cutThreadEnv cuts L cid t := by
              funext v; cases v <;> rfl
            have hgd0 : evalInt (cutThreadEnv cuts L cid t) M₀ g = evalInt (cutThreadEnv cuts L cid 0) M₀ g :=
              evalInt_uniform_thread_congr hc.1
            by_cases hgd : evalInt (cutThreadEnv cuts L cid t) M₀ g = some 1
            · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false := by
                rw [hiter]; simp [hgd]
              have hgd0_1 : evalInt (cutThreadEnv cuts L cid 0) M₀ g = some 1 := by rw [← hgd0]; exact hgd
              let r0 := (cnts.lookup (barObjId 0)).getD 0
              let tag0 : SyncActTag := { issuerTid := t, path := [place], iters := [], isCopy := false }
              let acc1 := acc ++ [(tag0, .contrib (barObjId 0) 1, (r0 : ℤ)), (tag0, .waitRound (barObjId 0), (r0 : ℤ))]
              let cnts1 := (barObjId 0, r0 + 1) :: cnts.filter (·.1 != barObjId 0)
              obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hskRest hwb hget hgb hgw acc1 cnts1
              have hcnt1 : (cnts1.lookup (barObjId 0)).getD 0 = r0 + 1 := by simp [cnts1]
              have htake : (((place, g) :: skRest).take (bi' + 1)).filter
                  (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1) =
                  (place, g) :: (skRest.take bi').filter
                    (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1) := by
                simp [List.take_succ_cons, List.filter_cons, hgd0_1]
              refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
              · simp only [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hne, Bool.false_eq_true, ↓reduceIte,
                  List.cons_append, List.nil_append, List.foldl_cons, Bool.not_true]; exact hW
              · simp only [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hne, Bool.false_eq_true, ↓reduceIte,
                  List.cons_append, List.nil_append, List.foldl_cons, Bool.not_true]
                rw [htake]; simp only [List.length_cons]
                have hreq : (cnts1.lookup (barObjId 0)).getD 0 + ((skRest.take bi').filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length =
                    r0 + (((skRest.take bi').filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length + 1) := by
                  rw [hcnt1]; omega
                rw [hreq] at hB
                simpa [acc1, cnts1, r0, tag0] using hB
            · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true := by
                rw [hiter]; simp [bne, hgd]
              have hgd0_ne : (evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1) = false := by
                rw [← hgd0]; exact beq_false_of_ne hgd
              obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hskRest hwb hget hgb hgw acc cnts
              have htake : (((place, g) :: skRest).take (bi' + 1)).filter
                  (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1) =
                  (skRest.take bi').filter
                    (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1) := by
                simp [List.take_succ_cons, List.filter_cons, hgd0_ne]
              refine ⟨idxW, idxB, hgeW, hlt, ?_, ?_⟩
              · simp only [DlfSummary.evalItemsTagged, hne, ↓reduceIte, List.nil_append]; exact hW
              · simp only [DlfSummary.evalItemsTagged, hne, ↓reduceIte, List.nil_append, htake]; exact hB
        | succ _ => simp [topBar0SkelPlaced] at hsk
      | warpCollective kind mask =>
        simp only [topBar0SkelPlaced] at hsk
        simp only [hasTopCpWaitBeforeBar0] at hwb
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            (.op site place g (.warpCollective kind mask) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        simp only [hstep]; exact ih hsk hwb hget hgb hgw acc cnts
      | cpIssue sl gr' =>
        simp only [topBar0SkelPlaced] at hsk
        simp only [hasTopCpWaitBeforeBar0] at hwb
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
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hW
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hB
      | mbarExpectTx b tx =>
        simp only [topBar0SkelPlaced] at hsk
        simp only [hasTopCpWaitBeforeBar0] at hwb
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            (.op site place g (.mbarExpectTx b tx) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        simp only [hstep]; exact ih hsk hwb hget hgb hgw acc cnts
      | mbarArrive b c tx rel =>
        simp only [topBar0SkelPlaced] at hsk
        simp only [hasTopCpWaitBeforeBar0] at hwb
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
          exact ih hsk hwb hget hgb hgw acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let amt := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ c).getD (1 : ℤ)).toNat
          let nv := (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ num).getD (0 : ℤ)
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := rel },
            .contrib (mbarObjId b) (max 1 amt), nv)]
          obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hsk hwb hget hgb hgw acc1 cnts
          refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hW
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hB
      | mbarWaitParity b par =>
        simp only [topBar0SkelPlaced] at hsk
        simp only [hasTopCpWaitBeforeBar0] at hwb
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
          exact ih hsk hwb hget hgb hgw acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let pv := (((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ par).getD (0 : ℤ)) % 2).toNat
          let nv := (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ num).getD (0 : ℤ)
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false },
            .waitParity (mbarObjId b) pv, nv)]
          obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hsk hwb hget hgb hgw acc1 cnts
          refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hW
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hB
      | tmaLoad b bt =>
        simp only [topBar0SkelPlaced] at hsk
        simp only [hasTopCpWaitBeforeBar0] at hwb
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
          exact ih hsk hwb hget hgb hgw acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := false },
            .contrib (copyObjId site) 1, (0 : ℤ))]
          obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hsk hwb hget hgb hgw acc1 cnts
          refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hW
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hB
      | tmaLoadAt b sl bt =>
        simp only [topBar0SkelPlaced] at hsk
        simp only [hasTopCpWaitBeforeBar0] at hwb
        by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = true
        · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
          exact ih hsk hwb hget hgb hgw acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let slVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ sl).getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := [place], iters := [], isCopy := false, releasing := false },
            .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ))]
          obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hsk hwb hget hgb hgw acc1 cnts
          refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hW
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, Bool.not_false]; exact hB
      | _ => simp [topBar0SkelPlaced] at hsk
    | loop d site place lg trips th body =>
      simp only [topBar0SkelPlaced] at hsk; split_ifs at hsk with hnb
      simp only [hasTopCpWaitBeforeBar0] at hwb
      have hnsLoop : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
          [.loop d site place lg trips th body]).1, x.2.2.2 = false := by
        have hok : itemsNoSymOpGo 257 [.loop d site place lg trips th body] = true := by
          simp [itemsNoSymOpGo]; exact hnb
        exact evalItemsTagged_noSymOp t (cutThreadEnv cuts L cid t) M₀ [] 257 _ [] hok
      have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
          (.loop d site place lg trips th body :: rest)).1 =
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
            [.loop d site place lg trips th body]).1 ++
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] rest).1 := by
        simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
      simp only [hsplit, List.foldl_append, numberRawActsTagged_foldl_noSym _ hnsLoop acc cnts]
      obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ := ih hsk hwb hget hgb hgw
        (acc ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] []
          [.loop d site place lg trips th body]).1.map (fun x => (x.1, x.2.1, x.2.2.1))) cnts
      exact ⟨idxW, idxB, by simp at hgeW; omega, hlt, hW, hB⟩

/-- General 2-hop `SyncModel.Before` witness: top-level `cpIssue` → top-level `cpWait` → top-level
CTA-uniform `bar.sync 0` (`copyObjId` then `barObjId 0`). -/
theorem syncBefore_of_cpTopBar0 {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    {grp₁ grp₂ : SyncGroupSummary} {sk₁ sk₂ : List (Nat × SymTerm)}
    {siteIss pIss pWt barIdx bp₁ bp₂ : Nat} {gIss gWt sl numIss gb : SymTerm}
    (he₁ : a₁.engine = true) (hpr : a₁.async = true ∨ a₂.async = false) (hp₁ : a₁.syncPath = [pIss]) (hit₁ : it₁ = [])
    (ht₁ : t₁ < S.sync.ntid) (ht₂ : t₂ < S.sync.ntid)
    (hfind₁ : S.sync.groups.find? (fun g => g.threads.contains t₁) = some grp₁)
    (hfind₂ : S.sync.groups.find? (fun g => g.threads.contains t₂) = some grp₂)
    (hsk₁ : topBar0SkelPlaced S.sync.ntid grp₁.items = some sk₁)
    (hsk₂ : topBar0SkelPlaced S.sync.ntid grp₂.items = some sk₂)
    (hiss : .op siteIss pIss gIss (.cpIssue sl sl) numIss ∈ grp₁.items)
    (hwb : hasTopCpWaitBeforeBar0 pWt gWt sl barIdx grp₁.items = true)
    (hget₁ : sk₁[barIdx]? = some (bp₁, gb))
    (hget₂ : sk₂[barIdx]? = some (bp₂, gb))
    (hpfx : (sk₁.take barIdx).map (·.2) = (sk₂.take barIdx).map (·.2))
    (hgIss : evalInt (cutThreadEnv cuts L cid t₁) M₀ gIss = some 1)
    (hgWt : evalInt (cutThreadEnv cuts L cid t₁) M₀ gWt = some 1)
    (hgb : evalInt (cutThreadEnv cuts L cid 0) M₀ gb = some 1)
    (hpos₂ : ProgramPosLt [bp₂] [] a₂.syncPath it₂)
    (hdyn : S.sync.dynamicCopyWg = false ∧ S.sync.usesExtEval = false ∧ S.sync.explicitWarpSync = false)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  have huni : isUniformTerm gb = true := by
    have hgo : ∀ {items : List SyncItemSummary} {sk : List (Nat × SymTerm)},
        topBar0SkelPlaced S.sync.ntid items = some sk → ∀ x ∈ sk, isUniformTerm x.2 = true := by
      intro items
      induction items with
      | nil => intro sk h x hx; simp [topBar0SkelPlaced] at h; subst h; cases hx
      | cons it rs ih =>
        intro sk h x hx
        cases it with
        | op _ p g op _ =>
          cases op with
          | barSync id _ =>
            cases id with
            | zero =>
              simp only [topBar0SkelPlaced] at h; split_ifs at h with hc
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨sk', hsk', rfl⟩ := h; simp only [Bool.and_eq_true] at hc
              rcases List.mem_cons.mp hx with rfl | hx'; exact hc.1; exact ih hsk' x hx'
            | succ _ => simp [topBar0SkelPlaced] at h
          | warpCollective _ _ | cpIssue _ _ | cpWait _
          | mbarArrive _ _ _ _ | mbarExpectTx _ _ | mbarWaitParity _ _ | tmaLoad _ _ | tmaLoadAt _ _ _ =>
            exact ih h x hx
          | _ => simp [topBar0SkelPlaced] at h
        | loop _ _ _ _ _ _ bd =>
          simp only [topBar0SkelPlaced] at h; split_ifs at h; exact ih h x hx
    exact hgo hsk₁ (bp₁, gb) (List.mem_of_getElem? hget₁)
  have hgb₁ : evalInt (cutThreadEnv cuts L cid t₁) M₀ gb = some 1 := by
    rw [evalInt_uniform_thread_congr (t₂ := 0) huni]; exact hgb
  have hgb₂ : evalInt (cutThreadEnv cuts L cid t₂) M₀ gb = some 1 := by
    rw [evalInt_uniform_thread_congr (t₂ := 0) huni]; exact hgb
  have hcpMem := evalItemsTagged_mem_top_cpIssue (t := t₁) hiss hgIss
  obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcpMem
  obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
    evalItemsTagged_topCpWait_before_bar0 cuts L cid M₀ hsk₁ hwb hget₁ hgb₁ hgWt [] []
  obtain ⟨idx₂, _, _, hw₂⟩ := (evalItemsTagged_topBar0_foldl cuts L cid M₀ hsk₂ [] []).1 barIdx bp₂ gb hget₂ hgb₂
  have hcta₁ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
  have hcta₂ := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
  have hreq : ((sk₁.take barIdx).filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length =
      ((sk₂.take barIdx).filter (fun p => evalInt (cutThreadEnv cuts L cid 0) M₀ p.2 == some 1)).length := by
    have hfl : ∀ (xs : List (Nat × SymTerm)) (pred : SymTerm → Bool),
        (xs.filter (fun p => pred p.2)).length = ((xs.map (·.2)).filter pred).length := by
      intro xs pred; induction xs with
      | nil => rfl
      | cons x rest ihx => simp only [List.filter_cons, List.map_cons]; cases pred x.2 <;> simp [ihx]
    rw [hfl (sk₁.take barIdx) (fun g => evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1),
        hfl (sk₂.take barIdx) (fun g => evalInt (cutThreadEnv cuts L cid 0) M₀ g == some 1), hpfx]
  exact DrfSummary.syncBefore_of_tagged_two_hops
    htidC (idx₁ := 1) rfl rfl ⟨rfl, by simp [he₁, hp₁, hit₁]⟩
    hcta₁ hW rfl (Or.inl ⟨0, rfl⟩) hB rfl (Nat.le_of_lt hltWB)
    hcta₂ hw₂ (Or.inr rfl) ⟨rfl, rfl, hpos₂⟩
    (le_refl 0) (by simp [hreq]) hE (Or.inl rfl) (Or.inl (by simp [hreq]))
    (fun ha₁ ha₂ => by rcases hpr with h | h <;> simp_all)

/-! ## 4. General `TrackedPairRule` Checker & `DrfSummary.trackedSharedDRF_of_rules` -/

/-- Exact 32-bit modular byte-span disjointness check (`DisjointMod 4294967296`). -/
def bytesDisj32 (a : ℤ) (la : Nat) (b : ℤ) (lb : Nat) : Bool :=
  decide (0 < la) && decide (0 < lb) &&
  decide ((la : ℤ) ≤ (b - a) % 4294967296) &&
  decide ((lb : ℤ) ≤ (a - b) % 4294967296)

theorem bytesDisj32_sound {a b : ℤ} {la lb : Nat} (h : bytesDisj32 a la b lb = true) :
    DisjointMod 4294967296 a la b lb := by
  simp only [bytesDisj32, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

/-- Modular residue-class byte-span disjointness check (`DisjointMod 4294967296` via `spanLowRange`). -/
def bytesDisjMod (m : Nat) (ra : ℤ) (la : Nat) (rb : ℤ) (lb : Nat) : Bool :=
  decide (0 < m) && decide (4294967296 % m = 0) &&
  decide (0 < la) && decide (0 < lb) &&
  decide (ra + (la : ℤ) ≤ (m : ℤ)) && decide (rb + (lb : ℤ) ≤ (m : ℤ)) &&
  (decide (ra + (la : ℤ) ≤ rb) || decide (rb + (lb : ℤ) ≤ ra))

theorem bytesDisjMod_sound {m : Nat} {a b ra rb : ℤ} {la lb : Nat}
    (h : bytesDisjMod m ra la rb lb = true)
    (ha : a % (m : ℤ) = ra) (hb : b % (m : ℤ) = rb) :
    DisjointMod 4294967296 a la b lb := by
  simp only [bytesDisjMod, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hdvd⟩, hla⟩, hlb⟩, hta⟩, htb⟩, hsep⟩ := h
  have hdvdZ : (m : ℤ) ∣ (4294967296 : ℤ) := by
    have : m ∣ 4294967296 := Nat.dvd_of_mod_eq_zero hdvd
    exact_mod_cast this
  exact disjointMod_of_spanLowRange (m := (m : ℤ)) (by omega) hdvdZ (by omega)
    (by omega) (by omega) (by rw [ha]; exact hta) (by rw [hb]; exact htb)
    (by rw [ha, hb]; exact hsep)

/-- List of thread IDs `t < ntid` permitted by the pure-`tid` conjuncts of guard `g`. -/
def activeTids (ntid : Nat) (g : SymTerm) : List Nat :=
  (List.range ntid).filter (fun t => pureTidAllowed g t)

theorem mem_activeTids_of_active {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a : SharedAccessSummary} {t p : Nat} {iters : List (Nat × Nat)}
    (hocc : S.ActiveSharedOcc L cid M₀ cuts a t p iters) :
    t ∈ activeTids S.ntid a.guard := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hocc.1, ?_⟩
  have hgd : evalInt (accessValEnv cuts L cid t p iters) M₀ a.guard = some 1 := by
    unfold evalInt; rw [hocc.2.2.2]
  exact pureTidAllowed_sound (env := accessValEnv cuts L cid t p iters) (M₀ := M₀) rfl hgd

/-- Check that `S.sync.groups` partitions thread IDs disjointly and every shared access's active
threads lie strictly inside its declared group `S.sync.groups[a.group]?`. -/
def checkGroupPartition (S : DrfSummary) : Bool :=
  let allT := List.range S.ntid
  (S.ntid == S.sync.ntid) &&
  (List.range S.sync.groups.length).all (fun g₁ =>
    (List.range S.sync.groups.length).all (fun g₂ =>
      if g₁ == g₂ then true
      else match S.sync.groups[g₁]?, S.sync.groups[g₂]? with
        | some grp₁, some grp₂ => grp₁.threads.all (fun t => !grp₂.threads.contains t)
        | _, _ => false)) &&
  S.sharedAccesses.all (fun a =>
    match S.sync.groups[a.group]? with
    | some grp => (grp.threads == allT) || (activeTids S.ntid a.guard).all (fun t => grp.threads.contains t)
    | none => false) &&
  (!S.sync.dynamicCopyWg && !S.sync.usesExtEval && !S.sync.explicitWarpSync)

theorem dynamicCopyWg_false_of_checkGroupPartition {S : DrfSummary}
    (hpart : checkGroupPartition S = true) :
    S.sync.dynamicCopyWg = false ∧ S.sync.usesExtEval = false ∧ S.sync.explicitWarpSync = false := by
  simp only [checkGroupPartition, Bool.and_eq_true, Bool.not_eq_true'] at hpart
  exact ⟨hpart.2.1.1, hpart.2.1.2, hpart.2.2⟩

private theorem list_find?_of_unique_index {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) (x : α),
      xs[i]? = some x → p x = true →
      (∀ j < xs.length, j ≠ i → ∀ y, xs[j]? = some y → p y = false) →
      xs.find? p = some x
  | [], _, _, h, _, _ => by simp at h
  | hd :: tl, 0, x, h, hp, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [List.find?, hp]
  | hd :: tl, i + 1, x, h, hp, huniq => by
    have hhd : p hd = false := huniq 0 (by simp) (by omega) hd rfl
    simp only [List.find?, hhd]
    exact list_find?_of_unique_index p tl i x (by simpa using h) hp
      (fun j hj hne y hy => huniq (j + 1) (by simp; omega) (by omega) y (by simpa using hy))

theorem find?_group_of_active {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a : SharedAccessSummary} {t p : Nat} {iters : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (haMem : a ∈ S.sharedAccesses)
    (hocc : S.ActiveSharedOcc L cid M₀ cuts a t p iters) :
    t < S.sync.ntid ∧
    ∃ grp, S.sync.groups[a.group]? = some grp ∧
      S.sync.groups.find? (fun g => g.threads.contains t) = some grp := by
  simp only [checkGroupPartition, Bool.and_eq_true, beq_iff_eq] at hpart
  obtain ⟨⟨⟨hntidEq, hdisj⟩, hcov⟩, _⟩ := hpart
  refine ⟨hntidEq ▸ hocc.1, ?_⟩
  have haOk := List.all_eq_true.mp hcov a haMem
  cases hg : S.sync.groups[a.group]? with
  | none => rw [hg] at haOk; cases haOk
  | some grp =>
    rw [hg] at haOk
    have htIn : grp.threads.contains t = true := by
      simp only [Bool.or_eq_true, beq_iff_eq] at haOk
      rcases haOk with hall | hact
      · rw [hall]; exact List.contains_iff_mem.mpr (List.mem_range.mpr hocc.1)
      · exact List.all_eq_true.mp hact t (mem_activeTids_of_active hocc)
    refine ⟨grp, rfl, list_find?_of_unique_index (fun g => g.threads.contains t) S.sync.groups a.group grp hg htIn ?_⟩
    intro j hj hne y hy
    have haLt : a.group < S.sync.groups.length := (List.getElem?_eq_some_iff.mp hg).1
    have h1 := List.all_eq_true.mp hdisj a.group (List.mem_range.mpr haLt)
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    simp only [Ne.symm hne, ↓reduceIte, hg, hy] at h2
    have hnot := List.all_eq_true.mp h2 t (List.contains_iff_mem.mp htIn)
    simpa using hnot

/-- Check `ProgramPosLe sp it [bp] []` structurally from `sp`. -/
def checkSyncPathLeBar (sp : List Nat) (bp : Nat) : Bool :=
  match sp with
  | [p] => decide (p ≤ bp)
  | lp :: _ :: _ => decide (lp < bp)
  | [] => false

theorem checkSyncPathLeBar_sound {sp : List Nat} {bp : Nat} {it : List (Nat × Nat)}
    (h : checkSyncPathLeBar sp bp = true) : ProgramPosLe sp it [bp] [] := by
  cases sp with
  | nil => cases h
  | cons p r =>
    cases r with
    | nil =>
      simp only [checkSyncPathLeBar, decide_eq_true_eq] at h
      rcases Nat.lt_or_eq_of_le h with hlt | rfl
      · left; simp [ProgramPosLt, programPosCmp, hlt]
      · right; simp [programPosCmp]
    | cons _ _ =>
      simp only [checkSyncPathLeBar, decide_eq_true_eq] at h
      left; simp [ProgramPosLt, programPosCmp, h]

/-- Check `ProgramPosLt [bp] [] sp it` structurally from `sp`. -/
def checkBarLtSyncPath (bp : Nat) (sp : List Nat) : Bool :=
  match sp with
  | p :: _ => decide (bp < p)
  | [] => false

theorem checkBarLtSyncPath_sound {bp : Nat} {sp : List Nat} {it : List (Nat × Nat)}
    (h : checkBarLtSyncPath bp sp = true) : ProgramPosLt [bp] [] sp it := by
  cases sp with
  | nil => cases h
  | cons p r =>
    simp only [checkBarLtSyncPath, decide_eq_true_eq] at h
    simp [ProgramPosLt, programPosCmp, h]

/-- Compare two `List (Nat × SymTerm)` guard prefixes for structural equality (`symTermEq`). -/
def guardPrefixEq (n : Nat) (sk₁ sk₂ : List (Nat × SymTerm)) : Bool :=
  let g₁ := (sk₁.take n).map (·.2)
  let g₂ := (sk₂.take n).map (·.2)
  g₁.length == g₂.length && (g₁.zip g₂).all (fun p => symTermEq p.1 p.2)

private theorem list_eq_of_zip_symTermEq :
    ∀ (xs ys : List SymTerm), xs.length = ys.length →
      (xs.zip ys).all (fun p => symTermEq p.1 p.2) = true → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    have hxy : x = y := (symTermEq_iff _ _).mp hall.1
    subst hxy
    exact congrArg (x :: ·) (list_eq_of_zip_symTermEq xs ys (by simp at hlen; omega) hall.2)
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem guardPrefixEq_sound {n : Nat} {sk₁ sk₂ : List (Nat × SymTerm)}
    (h : guardPrefixEq n sk₁ sk₂ = true) :
    (sk₁.take n).map (·.2) = (sk₂.take n).map (·.2) := by
  simp only [guardPrefixEq, Bool.and_eq_true, beq_iff_eq] at h
  exact list_eq_of_zip_symTermEq _ _ h.1 h.2

/-- Check top-level `bar.sync 0` separation (`a₁ → a₂` at `barIdx`). -/
def checkTopBar0Rule (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) (barIdx : Nat) : Bool :=
  !a₁.engine && (a₁.async || !a₂.async) &&
  match S.sync.groups[a₁.group]?, S.sync.groups[a₂.group]? with
  | some grp₁, some grp₂ =>
    match topBar0SkelPlaced S.sync.ntid grp₁.items, topBar0SkelPlaced S.sync.ntid grp₂.items with
    | some sk₁, some sk₂ =>
      match sk₁[barIdx]?, sk₂[barIdx]? with
      | some (bp₁, gb₁), some (bp₂, gb₂) =>
        symTermEq gb₁ gb₂ &&
        isUniformTerm gb₁ &&
        guardPrefixEq barIdx sk₁ sk₂ &&
        (guardImplies a₁.guard gb₁ || guardImplies a₂.guard gb₁) &&
        checkSyncPathLeBar a₁.syncPath bp₁ &&
        checkBarLtSyncPath bp₂ a₂.syncPath
      | _, _ => false
    | _, _ => false
  | _, _ => false

theorem syncBefore_of_checkTopBar0Rule {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ barIdx : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (ha₁ : a₁ ∈ S.sharedAccesses) (ha₂ : a₂ ∈ S.sharedAccesses)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hchk : checkTopBar0Rule S a₁ a₂ barIdx = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  obtain ⟨ht₁, grp₁, hg₁, hfind₁⟩ := find?_group_of_active hpart ha₁ hocc₁
  obtain ⟨ht₂, grp₂, hg₂, hfind₂⟩ := find?_group_of_active hpart ha₂ hocc₂
  unfold checkTopBar0Rule at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hg₁, hg₂] at hchk
  obtain ⟨⟨he₁, hpr⟩, hchk⟩ := hchk
  cases hsk₁ : topBar0SkelPlaced S.sync.ntid grp₁.items with
  | none => rw [hsk₁] at hchk; cases hchk
  | some sk₁ =>
    cases hsk₂ : topBar0SkelPlaced S.sync.ntid grp₂.items with
    | none => rw [hsk₁, hsk₂] at hchk; cases hchk
    | some sk₂ =>
      rw [hsk₁, hsk₂] at hchk; dsimp only at hchk
      cases hget₁ : sk₁[barIdx]? with
      | none => rw [hget₁] at hchk; cases hchk
      | some b₁ =>
        cases hget₂ : sk₂[barIdx]? with
        | none => rw [hget₁, hget₂] at hchk; cases hchk
        | some b₂ =>
          rcases b₁ with ⟨bp₁, gb₁⟩; rcases b₂ with ⟨bp₂, gb₂⟩
          rw [hget₁, hget₂] at hchk
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
          obtain ⟨⟨⟨⟨⟨hgbEq, huni⟩, hpfx⟩, himp⟩, hle⟩, hlt⟩ := hchk
          have hgbE : gb₁ = gb₂ := (symTermEq_iff _ _).mp hgbEq
          subst hgbE
          have hgb0 : evalInt (cutThreadEnv cuts L cid 0) M₀ gb₁ = some 1 := by
            rcases himp with h1 | h2
            · have ha1 : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by
                unfold evalInt; rw [hocc₁.2.2.2]
              have := evalInt_guardImplies h1 ha1
              rwa [evalInt_uniform_access_to_thread (t₂ := 0) huni] at this
            · have ha2 : evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.guard = some 1 := by
                unfold evalInt; rw [hocc₂.2.2.2]
              have := evalInt_guardImplies h2 ha2
              rwa [evalInt_uniform_access_to_thread (t₂ := 0) huni] at this
          exact syncBefore_of_topBar0 he₁ hpr ht₁ ht₂ hfind₁ hfind₂ hsk₁ hsk₂ hget₁ hget₂
            (guardPrefixEq_sound hpfx) hgb0 (checkSyncPathLeBar_sound hle) (checkBarLtSyncPath_sound hlt)
            (dynamicCopyWg_false_of_checkGroupPartition hpart) hE hN hG1

/-! ### General Top-Level Explicit-Numbered 1-Hop Rule (`barSyncAt`/`barArrive`/`mbarArrive`/`tmaLoad`/`tmaLoadAt` → `barSyncAt`/`mbarWaitParity`) -/

private theorem mem_numberRawActsTagged_foldl_nonSym
    (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat))
    {tag : SyncActTag} {act : SyncAct} {n : ℤ} :
    ((tag, act, n) ∈ acc ∨ (tag, act, n, false) ∈ raw) →
    (tag, act, n) ∈ (raw.foldl (init := (acc, cnts)) fun (a, c) (tg, ac, fn, isSym) =>
      if !isSym then (a ++ [(tg, ac, fn)], c)
      else match ac with
        | .contrib o amt =>
          let r := (c.lookup o).getD 0
          let c' := (o, r + 1) :: c.filter (·.1 != o)
          (a ++ [(tg, .contrib o amt, (r : ℤ)), (tg, .waitRound o, (r : ℤ))], c')
        | _ => (a, c)).1 := by
  induction raw generalizing acc cnts with
  | nil =>
    intro h; rcases h with h | h
    · exact h
    · cases h
  | cons hd tl ih =>
    intro h
    rcases hd with ⟨tg, ac, fn, isSym⟩
    simp only [List.foldl_cons]
    cases isSym with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      apply ih (acc ++ [(tg, ac, fn)]) cnts
      rcases h with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with heq | htl
        · injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3' _
          subst h1; subst h2'; subst h3'
          exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))
        · exact Or.inr htl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h' : (tag, act, n) ∈ acc ∨ (tag, act, n, false) ∈ tl := by
        rcases h with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with heq | htl
          · cases heq
          · exact Or.inr htl
      cases ac with
      | contrib o amt =>
        dsimp only
        exact ih (acc ++ [(tg, .contrib o amt, ((cnts.lookup o).getD 0 : ℤ)), (tg, .waitRound o, ((cnts.lookup o).getD 0 : ℤ))])
          ((o, (cnts.lookup o).getD 0 + 1) :: cnts.filter (·.1 != o))
          (h'.imp (List.mem_append_left _) id)
      | waitParity _ _ => exact ih acc cnts h'
      | waitRound _ => exact ih acc cnts h'

private theorem mem_evalItemsTagged_top_op {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {items : List SyncItemSummary} {site place : Nat} {g num : SymTerm} {op : SyncOpSym},
      SyncItemSummary.op site place g op num ∈ items →
      evalInt env M₀ g = some 1 →
      let nv := (evalInt env M₀ num).getD 0
      let tag : SyncActTag := { issuerTid := t, path := [place], iters := [], isCopy := false, releasing := op.ctaReleasing }
      let ctag : SyncActTag := { issuerTid := t, path := [place], iters := [], isCopy := true, releasing := true }
      match op with
      | .barSyncAt id _ =>
        (tag, .contrib (barObjId id) 1, nv, false) ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] items).1 ∧
        (tag, .waitRound (barObjId id), nv, false) ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] items).1
      | .barArrive id _ =>
        (tag, .contrib (barObjId id) 1, nv, false) ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] items).1
      | .mbarArrive b c _ _ =>
        let amt := ((evalInt env M₀ c).getD 1).toNat
        (tag, .contrib (mbarObjId b) (max 1 amt), nv, false) ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] items).1
      | .mbarWaitParity b par =>
        let p := (((evalInt env M₀ par).getD 0) % 2).toNat
        (tag, .waitParity (mbarObjId b) p, nv, false) ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] items).1
      | .tmaLoad b bt =>
        let bytes := max 1 ((evalInt env M₀ bt).getD 1).toNat
        [(ctag, .waitParity (copyObjId site) 0, (0 : ℤ)), (ctag, .contrib (mbarObjId b) bytes, nv)] ∈
          (DlfSummary.evalItemsTagged t env M₀ [] [] items).2
      | .tmaLoadAt b sl bt =>
        let slVal := ((evalInt env M₀ sl).getD 0).toNat
        let bytes := max 1 ((evalInt env M₀ bt).getD 1).toNat
        [(ctag, .waitParity (copyObjId (2 * slVal)) 0, (0 : ℤ)), (ctag, .contrib (mbarObjId b) bytes, nv)] ∈
          (DlfSummary.evalItemsTagged t env M₀ [] [] items).2
      | _ => True := by
  intro items
  induction items with
  | nil => intro _ _ _ _ _ hm; cases hm
  | cons hd tl ih =>
    intro site place g num op hm hg
    have hiter : iterListEnv env [] = env := by funext v; cases v <;> rfl
    rcases List.mem_cons.mp hm with rfl | htl
    · cases op <;> (first | exact trivial | simp [DlfSummary.evalItemsTagged, hiter, hg])
    · have hih := ih htl hg
      have h1 : ∀ x ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] tl).1,
          x ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] (hd :: tl)).1 := fun x hx => by
        cases hd <;> (unfold DlfSummary.evalItemsTagged; exact List.mem_append_right _ hx)
      have h2 : ∀ x ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] tl).2,
          x ∈ (DlfSummary.evalItemsTagged t env M₀ [] [] (hd :: tl)).2 := fun x hx => by
        cases hd <;> (unfold DlfSummary.evalItemsTagged; exact List.mem_append_right _ hx)
      cases op with
      | barSyncAt _ _ => exact ⟨h1 _ hih.1, h1 _ hih.2⟩
      | barArrive _ _ | mbarArrive _ _ _ _ | mbarWaitParity _ _ => exact h1 _ hih
      | tmaLoad _ _ | tmaLoadAt _ _ _ => exact h2 _ hih
      | _ => trivial

/-- Match top-level explicit-numbered contributing sync op for `a₁` (`isSym = false`). -/
def topOpContribObj? (a₁ : SharedAccessSummary) (item : SyncItemSummary) : Option (Nat × SymTerm × SymTerm) :=
  match item with
  | .op _ place g op num =>
    if !a₁.engine then
      if checkSyncPathLeBar a₁.syncPath place then
        match op with
        | .barSyncAt id _ => some (barObjId id, g, num)
        | .barArrive id _ => some (barObjId id, g, num)
        | .mbarArrive b _ _ rel => if rel then some (mbarObjId b, g, num) else none
        | _ => none
      else none
    else if a₁.iters.isEmpty && a₁.syncPath == [place] then
      match op with
      | .tmaLoad b _ => some (mbarObjId b, g, num)
      | .tmaLoadAt b _ _ => some (mbarObjId b, g, num)
      | _ => none
    else none
  | .loop .. => none

/-- Match top-level explicit-numbered waiting sync op for `a₂` (`isSym = false`). -/
def topOpWaitObj? (a₂ : SharedAccessSummary) (item : SyncItemSummary) : Option (Nat × SymTerm × SymTerm) :=
  match item with
  | .op _ place g op num =>
    if checkBarLtSyncPath place a₂.syncPath then
      match op with
      | .barSyncAt id _ => some (barObjId id, g, num)
      | .mbarWaitParity b _ => some (mbarObjId b, g, num)
      | _ => none
    else none
  | .loop .. => none

def checkNumLeUniform (n₁ n₂ : SymTerm) : Bool :=
  isUniformTerm n₁ && isUniformTerm n₂ && symTermEq n₁ n₂

/-- General 1-hop `SyncModel.BeforeWhen` checker for top-level explicit-numbered barriers, mbarriers,
and TMA loads (`barSyncAt`, `barArrive`, releasing `mbarArrive`, `tmaLoad`, `tmaLoadAt` → `barSyncAt`,
`mbarWaitParity`) at equal phase/round. -/
def checkTopExplicitOneHop (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) (srcIdx dstIdx : Nat) : Bool :=
  (a₁.async || !a₂.async) &&
  match S.sync.groups[a₁.group]?, S.sync.groups[a₂.group]? with
  | some grp₁, some grp₂ =>
    match grp₁.items[srcIdx]?, grp₂.items[dstIdx]? with
    | some it₁, some it₂ =>
      match topOpContribObj? a₁ it₁, topOpWaitObj? a₂ it₂ with
      | some (o₁, g₁, n₁), some (o₂, g₂, n₂) =>
        o₁ == o₂ &&
        isUniformTerm g₁ && isUniformTerm g₂ &&
        (guardImplies a₁.guard g₁ || guardImplies a₂.guard g₁) &&
        (guardImplies a₁.guard g₂ || guardImplies a₂.guard g₂) &&
        checkNumLeUniform n₁ n₂
      | _, _ => false
    | _, _ => false
  | _, _ => false

theorem validIters_nil_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {it : List (Nat × Nat)}
    (h : DrfSummary.ValidIters env M₀ [] it) : it = [] := by
  cases it with
  | nil => rfl
  | cons _ _ => exact absurd h (by simp [DrfSummary.ValidIters])

theorem syncBefore_of_checkTopExplicitOneHop {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ srcIdx dstIdx : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (ha₁ : a₁ ∈ S.sharedAccesses) (ha₂ : a₂ ∈ S.sharedAccesses)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hchk : checkTopExplicitOneHop S a₁ a₂ srcIdx dstIdx = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  obtain ⟨ht₁, grp₁, hg₁, hfind₁⟩ := find?_group_of_active hpart ha₁ hocc₁
  obtain ⟨ht₂, grp₂, hg₂, hfind₂⟩ := find?_group_of_active hpart ha₂ hocc₂
  unfold checkTopExplicitOneHop at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hg₁, hg₂] at hchk
  obtain ⟨hpr, hchk⟩ := hchk
  cases hit₁ : grp₁.items[srcIdx]? with
  | none => rw [hit₁] at hchk; cases hchk
  | some item₁ =>
    cases hit₂ : grp₂.items[dstIdx]? with
    | none => rw [hit₁, hit₂] at hchk; cases hchk
    | some item₂ =>
      rw [hit₁, hit₂] at hchk; dsimp only at hchk
      cases hc₁ : topOpContribObj? a₁ item₁ with
      | none => rw [hc₁] at hchk; cases hchk
      | some c1 =>
        cases hw₂ : topOpWaitObj? a₂ item₂ with
        | none => rw [hc₁, hw₂] at hchk; cases hchk
        | some w2 =>
          rcases c1 with ⟨o₁, g₁, n₁⟩; rcases w2 with ⟨o₂, g₂, n₂⟩
          rw [hc₁, hw₂] at hchk
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
          obtain ⟨⟨⟨⟨⟨hoEq, hug₁⟩, hug₂⟩, himp₁⟩, himp₂⟩, hnumLe⟩ := hchk
          subst hoEq
          have hg₁_t₁ : evalInt (cutThreadEnv cuts L cid t₁) M₀ g₁ = some 1 := by
            rcases himp₁ with h1 | h2
            · have ha1 : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by
                unfold evalInt; rw [hocc₁.2.2.2]
              have := evalInt_guardImplies h1 ha1
              rwa [evalInt_uniform_access_to_thread (t₂ := t₁) hug₁] at this
            · have ha2 : evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.guard = some 1 := by
                unfold evalInt; rw [hocc₂.2.2.2]
              have := evalInt_guardImplies h2 ha2
              rwa [evalInt_uniform_access_to_thread (t₂ := t₁) hug₁] at this
          have hg₂_t₂ : evalInt (cutThreadEnv cuts L cid t₂) M₀ g₂ = some 1 := by
            rcases himp₂ with h1 | h2
            · have ha1 : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by
                unfold evalInt; rw [hocc₁.2.2.2]
              have := evalInt_guardImplies h1 ha1
              rwa [evalInt_uniform_access_to_thread (t₂ := t₂) hug₂] at this
            · have ha2 : evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.guard = some 1 := by
                unfold evalInt; rw [hocc₂.2.2.2]
              have := evalInt_guardImplies h2 ha2
              rwa [evalInt_uniform_access_to_thread (t₂ := t₂) hug₂] at this
          have hnEq : (evalInt (cutThreadEnv cuts L cid t₁) M₀ n₁).getD 0 =
              (evalInt (cutThreadEnv cuts L cid t₂) M₀ n₂).getD 0 := by
            unfold checkNumLeUniform at hnumLe
            simp only [Bool.and_eq_true] at hnumLe
            obtain ⟨⟨hun₁, _⟩, heq⟩ := hnumLe
            have hne : n₁ = n₂ := (symTermEq_iff _ _).mp heq
            subst hne
            rw [evalInt_uniform_thread_congr (t₁ := t₁) (t₂ := t₂) hun₁]
          have hnLe : (evalInt (cutThreadEnv cuts L cid t₁) M₀ n₁).getD 0 ≤
              (evalInt (cutThreadEnv cuts L cid t₂) M₀ n₂).getD 0 := le_of_eq hnEq
          -- Extract destination wait event on thread `t₂`
          have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
          have hmem₂ : item₂ ∈ grp₂.items := List.mem_of_getElem? hit₂
          have ⟨xs₂, hxs₂, idx₂, tag₂, act₂, hidx₂, hwait₂, htag₂⟩ :
              ∃ xs₂, (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t₂]? = some xs₂ ∧
                ∃ (idx₂ : Nat) (tag₂ : SyncActTag) (act₂ : SyncAct),
                  xs₂[idx₂]? = some (tag₂, act₂, (evalInt (cutThreadEnv cuts L cid t₂) M₀ n₂).getD 0) ∧
                  ((∃ p, act₂ = .waitParity o₁ p) ∨ act₂ = .waitRound o₁) ∧
                  (tag₂.issuerTid = t₂ ∧ tag₂.isCopy = false ∧ ProgramPosLt tag₂.path tag₂.iters a₂.syncPath it₂) := by
            cases item₂ with
            | loop _ _ _ _ _ _ _ => simp [topOpWaitObj?] at hw₂
            | op s2 p2 gd2 op2 nm2 =>
              simp only [topOpWaitObj?] at hw₂
              split_ifs at hw₂ with hlt2
              have hltPos : ProgramPosLt [p2] [] a₂.syncPath it₂ := checkBarLtSyncPath_sound hlt2
              have hxs2_eq : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t₂]? =
                  some (DlfSummary.numberRawActsTagged
                    (DlfSummary.evalItemsTagged t₂ (cutThreadEnv cuts L cid t₂) M₀ [] [] grp₂.items).1).1 :=
                allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₂ hfind₂
              cases op2 with
              | barSyncAt id2 _ =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hw₂
                obtain ⟨rfl, rfl, rfl⟩ := hw₂
                have hraw := (mem_evalItemsTagged_top_op (t := t₂) hmem₂ hg₂_t₂).2
                have hnum := mem_numberRawActsTagged_foldl_nonSym _ [] [] (Or.inr hraw)
                obtain ⟨idx₂, hidx₂⟩ := List.mem_iff_getElem?.mp hnum
                exact ⟨_, hxs2_eq, idx₂, _, .waitRound (barObjId id2), hidx₂, Or.inr rfl, ⟨rfl, rfl, hltPos⟩⟩
              | mbarWaitParity b2 par2 =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hw₂
                obtain ⟨rfl, rfl, rfl⟩ := hw₂
                have hraw := mem_evalItemsTagged_top_op (t := t₂) hmem₂ hg₂_t₂
                have hnum := mem_numberRawActsTagged_foldl_nonSym _ [] [] (Or.inr hraw)
                obtain ⟨idx₂, hidx₂⟩ := List.mem_iff_getElem?.mp hnum
                exact ⟨_, hxs2_eq, idx₂, _, .waitParity (mbarObjId b2) _, hidx₂, Or.inl ⟨_, rfl⟩, ⟨rfl, rfl, hltPos⟩⟩
              | _ => cases hw₂
          -- Extract source contrib event (CTA thread `t₁` or copy thread spawned by `t₁`)
          have hmem₁ : item₁ ∈ grp₁.items := List.mem_of_getElem? hit₁
          cases item₁ with
          | loop _ _ _ _ _ _ _ => simp [topOpContribObj?] at hc₁
          | op s1 p1 gd1 op1 nm1 =>
            simp only [topOpContribObj?] at hc₁
            cases heng : a₁.engine with
            | false =>
              simp only [heng, Bool.not_false, ↓reduceIte] at hc₁
              split_ifs at hc₁ with hle1
              have hlePos : ProgramPosLe a₁.syncPath it₁ [p1] [] := checkSyncPathLeBar_sound hle1
              have hxs1_eq : (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t₁]? =
                  some (DlfSummary.numberRawActsTagged
                    (DlfSummary.evalItemsTagged t₁ (cutThreadEnv cuts L cid t₁) M₀ [] [] grp₁.items).1).1 :=
                allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht₁ hfind₁
              cases op1 with
              | barSyncAt id1 _ =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hc₁
                obtain ⟨rfl, rfl, rfl⟩ := hc₁
                have hraw := (mem_evalItemsTagged_top_op (t := t₁) hmem₁ hg₁_t₁).1
                have hnum := mem_numberRawActsTagged_foldl_nonSym _ [] [] (Or.inr hraw)
                obtain ⟨idx₁, hidx₁⟩ := List.mem_iff_getElem?.mp hnum
                exact DrfSummary.syncBefore_of_tagged_one_hop hxs1_eq hidx₁ rfl
                  ⟨rfl, by simp [heng, hlePos]⟩ hxs₂ hidx₂ hwait₂ htag₂ hnLe hE (Or.inl hnEq)
                  (fun ha₁ ha₂ => by rcases hpr with h | h <;> simp_all)
              | barArrive id1 _ =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hc₁
                obtain ⟨rfl, rfl, rfl⟩ := hc₁
                have hraw := mem_evalItemsTagged_top_op (t := t₁) hmem₁ hg₁_t₁
                have hnum := mem_numberRawActsTagged_foldl_nonSym _ [] [] (Or.inr hraw)
                obtain ⟨idx₁, hidx₁⟩ := List.mem_iff_getElem?.mp hnum
                exact DrfSummary.syncBefore_of_tagged_one_hop hxs1_eq hidx₁ rfl
                  ⟨rfl, by simp [heng, hlePos]⟩ hxs₂ hidx₂ hwait₂ htag₂ hnLe hE (Or.inl hnEq)
                  (fun ha₁ ha₂ => by rcases hpr with h | h <;> simp_all)
              | mbarArrive b1 c1 tx1 rel1 =>
                cases rel1 with
                | false => simp at hc₁
                | true =>
                  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc₁
                  obtain ⟨rfl, rfl, rfl⟩ := hc₁
                  have hraw := mem_evalItemsTagged_top_op (t := t₁) hmem₁ hg₁_t₁
                  have hnum := mem_numberRawActsTagged_foldl_nonSym _ [] [] (Or.inr hraw)
                  obtain ⟨idx₁, hidx₁⟩ := List.mem_iff_getElem?.mp hnum
                  exact DrfSummary.syncBefore_of_tagged_one_hop hxs1_eq hidx₁ rfl
                    ⟨rfl, by simp [heng, hlePos]⟩ hxs₂ hidx₂ hwait₂ htag₂ hnLe hE (Or.inl hnEq)
                    (fun ha₁ ha₂ => by rcases hpr with h | h <;> simp_all)
              | _ => simp at hc₁
            | true =>
              simp only [heng, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc₁
              split_ifs at hc₁ with hsp1
              simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hsp1
              obtain ⟨hitEmpty, hspEq⟩ := hsp1
              have hit1Nil : it₁ = [] := validIters_nil_eq (by have hv := hocc₁.2.2.1; rwa [hitEmpty] at hv)
              cases op1 with
              | tmaLoad b1 bt1 =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hc₁
                obtain ⟨rfl, rfl, rfl⟩ := hc₁
                have hcp := mem_evalItemsTagged_top_op (t := t₁) hmem₁ hg₁_t₁
                obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcp
                exact DrfSummary.syncBefore_of_tagged_one_hop htidC (idx₁ := 1) rfl rfl
                  ⟨rfl, by simp [heng, hspEq, hit1Nil]⟩ hxs₂ hidx₂ hwait₂ htag₂ hnLe hE (Or.inl hnEq)
                  (fun ha₁ ha₂ => by rcases hpr with h | h <;> simp_all)
              | tmaLoadAt b1 sl1 bt1 =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hc₁
                obtain ⟨rfl, rfl, rfl⟩ := hc₁
                have hcp := mem_evalItemsTagged_top_op (t := t₁) hmem₁ hg₁_t₁
                obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht₁ hfind₁ hcp
                exact DrfSummary.syncBefore_of_tagged_one_hop htidC (idx₁ := 1) rfl rfl
                  ⟨rfl, by simp [heng, hspEq, hit1Nil]⟩ hxs₂ hidx₂ hwait₂ htag₂ hnLe hE (Or.inl hnEq)
                  (fun ha₁ ha₂ => by rcases hpr with h | h <;> simp_all)
              | _ => simp at hc₁

/-- Check 2-hop top-level `cpIssue` → top-level `cpWait` → top-level `bar.sync 0` (`a₁ → a₂`). -/
def checkCpTopBar0Rule (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) (barIdx : Nat) : Bool :=
  a₁.engine && a₁.iters.isEmpty && (a₁.async || !a₂.async) &&
  match a₁.syncPath, S.sync.groups[a₁.group]?, S.sync.groups[a₂.group]? with
  | [pIss], some grp₁, some grp₂ =>
    match topBar0SkelPlaced S.sync.ntid grp₁.items, topBar0SkelPlaced S.sync.ntid grp₂.items with
    | some sk₁, some sk₂ =>
      match sk₁[barIdx]?, sk₂[barIdx]? with
      | some (_, gb₁), some (bp₂, gb₂) =>
        symTermEq gb₁ gb₂ &&
        isUniformTerm gb₁ &&
        guardPrefixEq barIdx sk₁ sk₂ &&
        (guardImplies a₁.guard gb₁ || guardImplies a₂.guard gb₁) &&
        checkBarLtSyncPath bp₂ a₂.syncPath &&
        grp₁.items.any (fun item =>
          match item with
          | .op _ p' gIss (.cpIssue sl sl') _ =>
            p' == pIss && symTermEq sl sl' && noIterOrPartVar gIss && guardImplies a₁.guard gIss &&
            grp₁.items.any (fun witem =>
              match witem with
              | .op _ pWt gWt (.cpWait gr) _ =>
                symTermEq gr sl && noIterOrPartVar gWt && guardImplies a₁.guard gWt &&
                hasTopCpWaitBeforeBar0 pWt gWt sl barIdx grp₁.items
              | _ => false)
          | _ => false)
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

theorem evalInt_access_to_thread_noIterOrPart {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p : Nat} {it : List (Nat × Nat)} {e : SymTerm} (h : noIterOrPartVar e = true) :
    evalInt (accessValEnv cuts L cid t p it) M₀ e = evalInt (cutThreadEnv cuts L cid t) M₀ e := by
  unfold evalInt
  rw [evalVal_noIterOrPartVar (env₂ := cutThreadEnv cuts L cid t) (fun v h1 h2 => by
    cases v with
    | iter d => exact absurd rfl (h1 d)
    | accessPart => exact absurd rfl h2
    | _ => rfl) h]

theorem syncBefore_of_checkCpTopBar0Rule {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ barIdx : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (ha₁ : a₁ ∈ S.sharedAccesses) (ha₂ : a₂ ∈ S.sharedAccesses)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hchk : checkCpTopBar0Rule S a₁ a₂ barIdx = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  obtain ⟨ht₁, grp₁, hg₁, hfind₁⟩ := find?_group_of_active hpart ha₁ hocc₁
  obtain ⟨ht₂, grp₂, hg₂, hfind₂⟩ := find?_group_of_active hpart ha₂ hocc₂
  unfold checkCpTopBar0Rule at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, hg₁, hg₂] at hchk
  obtain ⟨⟨⟨he₁, hitEmpty⟩, hpr⟩, hchk⟩ := hchk
  have hit₁ : it₁ = [] := by
    have hmap := hocc₁.2.2.1.1; rw [hitEmpty] at hmap; cases it₁ with | nil => rfl | cons _ _ => cases hmap
  cases hsp₁ : a₁.syncPath with
  | nil => rw [hsp₁] at hchk; cases hchk
  | cons pIss r₁ =>
    cases r₁ with
    | cons _ _ => rw [hsp₁] at hchk; cases hchk
    | nil =>
      rw [hsp₁] at hchk; dsimp only at hchk
      cases hsk₁ : topBar0SkelPlaced S.sync.ntid grp₁.items with
      | none => rw [hsk₁] at hchk; cases hchk
      | some sk₁ =>
        cases hsk₂ : topBar0SkelPlaced S.sync.ntid grp₂.items with
        | none => rw [hsk₁, hsk₂] at hchk; cases hchk
        | some sk₂ =>
          rw [hsk₁, hsk₂] at hchk; dsimp only at hchk
          cases hget₁ : sk₁[barIdx]? with
          | none => rw [hget₁] at hchk; cases hchk
          | some b₁ =>
            cases hget₂ : sk₂[barIdx]? with
            | none => rw [hget₁, hget₂] at hchk; cases hchk
            | some b₂ =>
              rcases b₁ with ⟨bp₁, gb₁⟩; rcases b₂ with ⟨bp₂, gb₂⟩
              rw [hget₁, hget₂] at hchk
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
              obtain ⟨⟨⟨⟨⟨hgbEq, huni⟩, hpfx⟩, himp⟩, hlt⟩, hissAny⟩ := hchk
              have hgbE : gb₁ = gb₂ := (symTermEq_iff _ _).mp hgbEq; subst hgbE
              obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
              cases item with
              | loop _ _ _ _ _ _ _ => cases hitemOk
              | op siteIss p' gIss opIss numIss =>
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
                      have ha1 : evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.guard = some 1 := by
                        unfold evalInt; rw [hocc₁.2.2.2]
                      have hgIss : evalInt (cutThreadEnv cuts L cid t₁) M₀ gIss = some 1 := by
                        rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoIss]
                        exact evalInt_guardImplies himpIss ha1
                      have hgWt : evalInt (cutThreadEnv cuts L cid t₁) M₀ gWt = some 1 := by
                        rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoWt]
                        exact evalInt_guardImplies himpWt ha1
                      have hgb0 : evalInt (cutThreadEnv cuts L cid 0) M₀ gb₁ = some 1 := by
                        rcases himp with h1 | h2
                        · have := evalInt_guardImplies h1 ha1
                          rwa [evalInt_uniform_access_to_thread (t₂ := 0) huni] at this
                        · have ha2 : evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.guard = some 1 := by
                            unfold evalInt; rw [hocc₂.2.2.2]
                          have := evalInt_guardImplies h2 ha2
                          rwa [evalInt_uniform_access_to_thread (t₂ := 0) huni] at this
                      exact syncBefore_of_cpTopBar0 he₁ hpr hsp₁ hit₁ ht₁ ht₂ hfind₁ hfind₂ hsk₁ hsk₂
                        hitemMem hwb hget₁ hget₂ (guardPrefixEq_sound hpfx) hgIss hgWt hgb0
                        (checkBarLtSyncPath_sound hlt) (dynamicCopyWg_false_of_checkGroupPartition hpart) hE hN hG1
                    | _ => cases hwOk
                | _ => cases hitemOk

/-- Build valid interval bounds for `a` from `S.sync.cutFacts`, `a.guard`, and `a.iters`. -/
def buildAccessBounds (ntid : Nat) (cutFacts : List SymTerm) (a : SharedAccessSummary) :
    List (SymTerm × ℤ × ℤ) :=
  let gConjs := guardConjuncts a.guard
  let cutBnds := (cutFacts.filter noIterOrPartVar).flatMap (extractFactBoundsIn gConjs)
  let rawBnds := cutBnds ++ extractFactBoundsIn gConjs a.guard
  let baseBnds := tightenNonNegSignedBounds gConjs rawBnds ++ rawBnds
  let iterBnds := a.iters.flatMap fun (d, trips) =>
    if noPartVar trips then
      match evalIntervalGo 64 ntid baseBnds gConjs trips with
      | some (_, hi) => if 0 < hi then [(SymTerm.var (.iter d), (0 : ℤ), hi - 1)] else []
      | none => []
    else []
  baseBnds ++ iterBnds

private theorem boundsValid_append {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b₁ b₂ : List (SymTerm × ℤ × ℤ)}
    (h₁ : BoundsValid env M₀ b₁) (h₂ : BoundsValid env M₀ b₂) :
    BoundsValid env M₀ (b₁ ++ b₂) := by
  intro k lo hi hm v hv
  rcases List.mem_append.mp hm with h | h
  · exact h₁ k lo hi h v hv
  · exact h₂ k lo hi h v hv

private theorem boundsValid_flatMap {α : Type} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {xs : List α} {f : α → List (SymTerm × ℤ × ℤ)}
    (h : ∀ x ∈ xs, BoundsValid env M₀ (f x)) :
    BoundsValid env M₀ (xs.flatMap f) := by
  intro k lo hi hm v hv
  obtain ⟨x, hx, hfx⟩ := List.mem_flatMap.mp hm
  exact h x hx k lo hi hfx v hv

private theorem hintEnv_accessValEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t p : Nat)
    (iters : List (Nat × Nat)) :
    ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart →
      ∀ u, accessValEnv cuts L cid t p iters v = some u → ∃ z : ℤ, u = .int z := by
  intro v hv u hu
  rcases hv with rfl | ⟨d, rfl⟩ | rfl
  · simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv] at hu; exact ⟨t, hu.symm⟩
  · simp only [accessValEnv] at hu
    cases hl : iters.lookup d with
    | none => rw [hl] at hu; cases hu
    | some k => rw [hl] at hu; injection hu with hu'; exact ⟨k, hu'.symm⟩
  · simp [accessValEnv] at hu; exact ⟨p, hu.symm⟩

private theorem hiterNn_accessValEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t p : Nat)
    (iters : List (Nat × Nat)) :
    ∀ d u, accessValEnv cuts L cid t p iters (.iter d) = some u → ∃ k : Nat, u = .int k := by
  intro d u hu
  simp only [accessValEnv] at hu
  cases hl : iters.lookup d with
  | none => rw [hl] at hu; cases hu
  | some k => rw [hl] at hu; injection hu with hu'; exact ⟨k, hu'.symm⟩

theorem buildAccessBounds_valid {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a : SharedAccessSummary} {t p : Nat} {iters : List (Nat × Nat)}
    (hntid : S.ntid = S.sync.ntid)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z)
    (hcuts : S.sync.CutValSatisfies L M₀ cuts)
    (hocc : S.ActiveSharedOcc L cid M₀ cuts a t p iters) :
    BoundsValid (accessValEnv cuts L cid t p iters) M₀ (buildAccessBounds S.ntid S.sync.cutFacts a) := by
  have hgEv : evalInt (accessValEnv cuts L cid t p iters) M₀ a.guard = some 1 := by
    unfold evalInt; rw [hocc.2.2.2]
  have hgConjs := evalInt_guardConjuncts hgEv
  let gConjs := guardConjuncts a.guard
  have hcutB : BoundsValid (accessValEnv cuts L cid t p iters) M₀
      ((S.sync.cutFacts.filter noIterOrPartVar).flatMap (extractFactBoundsIn gConjs)) := by
    apply boundsValid_flatMap
    intro f hf
    obtain ⟨hfMem, hno⟩ := List.mem_filter.mp hf
    have hingrid : InGrid L S.sync.ntid cid t := ⟨hcid.1, hcid.2.1, hcid.2.2, hntid ▸ hocc.1⟩
    have hfHolds := hcuts f hfMem cid t hingrid
    have hfEv : evalInt (accessValEnv cuts L cid t p iters) M₀ f = some 1 := by
      rw [evalInt_access_to_thread_noIterOrPart hno]; unfold evalInt; rw [hfHolds]
    exact extractFactBoundsIn_sound hgConjs hfEv
  have hgdB : BoundsValid (accessValEnv cuts L cid t p iters) M₀ (extractFactBoundsIn gConjs a.guard) :=
    extractFactBoundsIn_sound hgConjs hgEv
  have hraw := boundsValid_append hcutB hgdB
  have htight := tightenNonNegSignedBounds_sound hgConjs hraw
  have hbase := boundsValid_append htight hraw
  unfold buildAccessBounds
  apply boundsValid_append hbase
  apply boundsValid_flatMap
  intro dtr hdtr
  rcases dtr with ⟨d, trips⟩
  dsimp only
  split_ifs with hnp
  · cases hev : evalIntervalGo 64 S.ntid
        (tightenNonNegSignedBounds gConjs
            ((S.sync.cutFacts.filter noIterOrPartVar).flatMap (extractFactBoundsIn gConjs) ++
              extractFactBoundsIn gConjs a.guard) ++
          ((S.sync.cutFacts.filter noIterOrPartVar).flatMap (extractFactBoundsIn gConjs) ++
            extractFactBoundsIn gConjs a.guard))
        gConjs trips with
    | none => intro _ _ _ h; cases h
    | some pTr =>
      dsimp only
      split_ifs with hpos
      · intro k lo hi hm v hv
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        simp only [SymTerm.evalVal, accessValEnv] at hv
        cases hl : iters.lookup d with
        | none => rw [hl] at hv; cases hv
        | some kval =>
          rw [hl] at hv; injection hv with hveq; subst hveq
          have hmemIt : (d, kval) ∈ iters := by
            clear * - hl
            induction iters with
            | nil => cases hl
            | cons hd tl ih =>
              rcases hd with ⟨k, v⟩
              simp only [List.lookup] at hl
              by_cases h : (d == k) = true
              · rw [h] at hl; injection hl with hv; subst hv
                have hk : d = k := beq_iff_eq.mp h; subst hk; exact List.mem_cons_self ..
              · have hf : (d == k) = false := Bool.eq_false_iff.mpr h
                rw [hf] at hl; exact List.mem_cons_of_mem _ (ih hl)
          obtain ⟨n, hnEv, hklt⟩ := hocc.2.2.1.2 d trips kval hdtr hmemIt
          have hnAcc : evalInt (accessValEnv cuts L cid t p iters) M₀ trips = some n := by
            rw [evalInt_accessValEnv_noPartVar hnp]; exact hnEv
          have htrVal : trips.evalVal (accessValEnv cuts L cid t p iters) M₀ = some (.int n) := by
            unfold evalInt at hnAcc
            cases htv : trips.evalVal (accessValEnv cuts L cid t p iters) M₀ with
            | none => rw [htv] at hnAcc; cases hnAcc
            | some u =>
              rw [htv] at hnAcc; cases u with
              | int z => simp only [Option.some.injEq] at hnAcc; subst hnAcc; rfl
              | num _ _ | pair _ _ => cases hnAcc
          obtain ⟨zTr, hzEq, _, hhi⟩ := evalIntervalGo_sound ⟨t, hocc.1, rfl⟩
            (hiterNn_accessValEnv cuts L cid t p iters) hbase hgConjs hev htrVal
          injection hzEq with ez; subst ez
          exact ⟨kval, rfl, by omega, by omega⟩
      · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h

/-- Check interval disjointness (`evalIntervalGo` + `disjointMod_of_spanRange`). -/
def checkIntervalDisjRule (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) : Bool :=
  let b₁ := buildAccessBounds S.ntid S.sync.cutFacts a₁
  let b₂ := buildAccessBounds S.ntid S.sync.cutFacts a₂
  match evalIntervalGo 64 S.ntid b₁ (guardConjuncts a₁.guard) a₁.addr,
        evalIntervalGo 64 S.ntid b₂ (guardConjuncts a₂.guard) a₂.addr with
  | some (lo₁, hi₁), some (lo₂, hi₂) =>
    decide (0 ≤ lo₁) && decide (0 < a₁.bytes) && decide (hi₁ + (a₁.bytes : ℤ) - 1 < 4294967296) &&
    decide (0 ≤ lo₂) && decide (0 < a₂.bytes) && decide (hi₂ + (a₂.bytes : ℤ) - 1 < 4294967296) &&
    (decide (hi₁ + (a₁.bytes : ℤ) - 1 < lo₂) || decide (hi₂ + (a₂.bytes : ℤ) - 1 < lo₁))
  | _, _ => false

theorem disj_of_checkIntervalDisjRule {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hntid : S.ntid = S.sync.ntid)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z)
    (hcuts : S.sync.CutValSatisfies L M₀ cuts)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hchk : checkIntervalDisjRule S a₁ a₂ = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  unfold checkIntervalDisjRule at hchk; dsimp only at hchk
  cases h1 : evalIntervalGo 64 S.ntid (buildAccessBounds S.ntid S.sync.cutFacts a₁) (guardConjuncts a₁.guard) a₁.addr with
  | none => rw [h1] at hchk; cases hchk
  | some iv₁ =>
    cases h2 : evalIntervalGo 64 S.ntid (buildAccessBounds S.ntid S.sync.cutFacts a₂) (guardConjuncts a₂.guard) a₂.addr with
    | none => rw [h1, h2] at hchk; cases hchk
    | some iv₂ =>
      rw [h1, h2] at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨hlo₁, hb₁⟩, hhi₁⟩, hlo₂⟩, hb₂⟩, hhi₂⟩, hsep⟩ := hchk
      intro addr₁ addr₂ hev₁ hev₂
      have hv₁ : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ = some (.int addr₁) := by
        unfold evalInt at hev₁
        cases hv : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ with
        | none => rw [hv] at hev₁; cases hev₁
        | some v =>
          rw [hv] at hev₁; cases v with | int z => simp at hev₁; subst hev₁; rfl | _ => cases hev₁
      have hv₂ : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ = some (.int addr₂) := by
        unfold evalInt at hev₂
        cases hv : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ with
        | none => rw [hv] at hev₂; cases hev₂
        | some v =>
          rw [hv] at hev₂; cases v with | int z => simp at hev₂; subst hev₂; rfl | _ => cases hev₂
      have hg₁ : ∀ c ∈ guardConjuncts a₁.guard, evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ c = some 1 :=
        evalInt_guardConjuncts (by unfold evalInt; rw [hocc₁.2.2.2])
      have hg₂ : ∀ c ∈ guardConjuncts a₂.guard, evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ c = some 1 :=
        evalInt_guardConjuncts (by unfold evalInt; rw [hocc₂.2.2.2])
      obtain ⟨z₁, hz₁, ha1, ha2⟩ := evalIntervalGo_sound ⟨t₁, hocc₁.1, rfl⟩
        (hiterNn_accessValEnv cuts L cid t₁ p₁ it₁)
        (buildAccessBounds_valid hntid hcid hcuts hocc₁) hg₁ h1 hv₁
      obtain ⟨z₂, hz₂, hb1, hb2⟩ := evalIntervalGo_sound ⟨t₂, hocc₂.1, rfl⟩
        (hiterNn_accessValEnv cuts L cid t₂ p₂ it₂)
        (buildAccessBounds_valid hntid hcid hcuts hocc₂) hg₂ h2 hv₂
      injection hz₁ with ez₁; subst ez₁
      injection hz₂ with ez₂; subst ez₂
      exact disjointMod_of_spanRange hlo₁ (by omega) ⟨ha1, by omega⟩ hhi₁
        hlo₂ (by omega) ⟨hb1, by omega⟩ hhi₂ hsep

/-- Check pure-`tid` byte disjointness across all `(t₁, t₂)` (or `t₁ ≠ t₂` / `t₁ = t₂`). -/
def checkPureTidPairs (ntid : Nat) (a₁ a₂ : SharedAccessSummary) (mode : Nat) : Bool :=
  -- mode 0 = all pairs, 1 = diff tid (`t₁ ≠ t₂`), 2 = same tid (`t₁ = t₂`)
  let ts₁ := activeTids ntid a₁.guard
  let ts₂ := activeTids ntid a₂.guard
  if mode == 2 then
    ts₁.all fun t =>
      if !pureTidAllowed a₂.guard t then true
      else match evalPureTidGo 64 t a₁.addr, evalPureTidGo 64 t a₂.addr with
        | some z₁, some z₂ => bytesDisj32 z₁ a₁.bytes z₂ a₂.bytes
        | _, _ => false
  else
    ts₁.all fun t₁ =>
      match evalPureTidGo 64 t₁ a₁.addr with
      | none => false
      | some z₁ =>
        ts₂.all fun t₂ =>
          if mode == 1 && t₁ == t₂ then true
          else match evalPureTidGo 64 t₂ a₂.addr with
            | none => false
            | some z₂ => bytesDisj32 z₁ a₁.bytes z₂ a₂.bytes

/-- Check pure-`tid` modular disjointness (`evalPureTidModGo m`) for all `t₁ ≠ t₂`. -/
def checkPureTidModDiff (ntid m : Nat) (a₁ a₂ : SharedAccessSummary) : Bool :=
  decide (0 < m) && decide (4294967296 % m = 0) &&
  let ts₁ := activeTids ntid a₁.guard
  let ts₂ := activeTids ntid a₂.guard
  ts₁.all fun t₁ =>
    match evalPureTidModGo 64 m t₁ a₁.addr with
    | none => false
    | some r₁ =>
      ts₂.all fun t₂ =>
        if t₁ == t₂ then true
        else match evalPureTidModGo 64 m t₂ a₂.addr with
          | none => false
          | some r₂ => bytesDisjMod m r₁ a₁.bytes r₂ a₂.bytes

/-- Check that `a₁` is statically strictly before `a₂` in same-thread program order regardless of
loop iterations (so `a₁.engine = false` alone suffices via `DrfSummary.syncBefore_of_progOrder`,
even when `a₂.engine = true`). -/
def checkStaticProgBefore (a₁ a₂ : SharedAccessSummary) : Bool :=
  !a₁.engine && (a₁.async || !a₂.async) && (a₁.group == a₂.group) &&
  match a₁.syncPath, a₂.syncPath with
  | [p₁], [p₂] => decide (p₁ < p₂) || (p₁ == p₂ && decide (a₁.syncOrder < a₂.syncOrder))
  | [lp₁, _], [lp₂, _] => decide (lp₁ < lp₂)
  | [p₁], lp₂ :: _ :: _ => decide (p₁ < lp₂)
  | lp₁ :: _ :: _, [p₂] => decide (lp₁ < p₂)
  | _, _ => false

theorem syncBefore_of_checkStaticProgBefore {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {cuts : CutVal} {a₁ a₂ : SharedAccessSummary} {t : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hchk : checkStaticProgBefore a₁ a₂ = true) :
    S.SyncBefore L cid M₀ cuts a₁ t it₁ a₂ t it₂ := by
  unfold checkStaticProgBefore at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
  obtain ⟨⟨⟨he₁, hpr⟩, hg⟩, hbody⟩ := hchk
  have hf : a₁.async = false → a₂.async = true → S.HasProxyFenceBetween L cid M₀ cuts a₁ t it₁ a₂ it₂ :=
    fun ha₁ ha₂ => by rcases hpr with h | h <;> simp_all
  cases hsp1 : a₁.syncPath with
  | nil => rw [hsp1] at hbody; cases hbody
  | cons x₁ r₁ =>
    cases r₁ with
    | nil =>
      cases hsp2 : a₂.syncPath with
      | nil => rw [hsp1, hsp2] at hbody; cases hbody
      | cons x₂ r₂ =>
        cases r₂ with
        | nil =>
          rw [hsp1, hsp2] at hbody
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody
          rcases hbody with hlt | ⟨rfl, ho⟩
          · exact DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hlt])) hf
          · exact DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inr ⟨by simp [programPosCmp, hsp1, hsp2], ho⟩) hf
        | cons y₂ r₂' =>
          rw [hsp1, hsp2] at hbody; simp only [decide_eq_true_eq] at hbody
          exact DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hbody])) hf
    | cons y₁ r₁' =>
      cases hsp2 : a₂.syncPath with
      | nil => rw [hsp1, hsp2] at hbody; cases r₁' <;> cases hbody
      | cons x₂ r₂ =>
        cases r₂ with
        | nil =>
          rw [hsp1, hsp2] at hbody; simp only [decide_eq_true_eq] at hbody
          exact DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hbody])) hf
        | cons y₂ r₂' =>
          cases r₁' with
          | cons _ _ => rw [hsp1, hsp2] at hbody; cases hbody
          | nil =>
            cases r₂' with
            | cons _ _ => rw [hsp1, hsp2] at hbody; cases hbody
            | nil =>
              rw [hsp1, hsp2] at hbody; simp only [decide_eq_true_eq] at hbody
              exact DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hbody])) hf

/-- Check same-thread static synchronous program order comparability (`a₁.engine = false ∧ a₂.engine = false`),
strict one-way static program order (`checkStaticProgBefore` where only the earlier access needs `engine = false`),
or straight-line single-part self-pair vacuosity (`sameIdx ∧ iters = [] ∧ parts = 1`, even for async copies). -/
def checkStaticProgOrder (sameIdx : Bool) (a₁ a₂ : SharedAccessSummary) : Bool :=
  if sameIdx && a₁.iters.isEmpty && (a₁.parts == 1) then true
  else if !sameIdx && (checkStaticProgBefore a₁ a₂ || checkStaticProgBefore a₂ a₁) then true
  else
  !a₁.engine && !a₂.engine && !a₁.async && !a₂.async && (a₁.group == a₂.group) && (a₁.parts == 1) && (a₂.parts == 1) &&
  if sameIdx then
    (match a₁.iters, a₁.syncPath with
     | [(0, _)], [_, _] => true
     | _, _ => false)
  else
    match a₁.syncPath, a₂.syncPath with
    | [p₁], [p₂] => (p₁ != p₂) || (a₁.syncOrder != a₂.syncOrder)
    | [lp₁, p₁], [lp₂, p₂] => (lp₁ != lp₂) || (p₁ != p₂) || (a₁.syncOrder != a₂.syncOrder)
    | [p₁], lp₂ :: _ :: _ => p₁ != lp₂
    | lp₁ :: _ :: _, [p₂] => lp₁ != p₂
    | _, _ => false

theorem syncHbOrdered_of_progOrder {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {t p₁ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hsame : i = j → a₁ = a₂)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t p₂ it₂)
    (hne : (i, t, p₁, it₁) ≠ (j, t, p₂, it₂))
    (hchk : checkStaticProgOrder (i == j) a₁ a₂ = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t it₁ a₂ t it₂ := by
  unfold checkStaticProgOrder at hchk
  by_cases htriv : ((i == j) && a₁.iters.isEmpty && (a₁.parts == 1)) = true
  · simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at htriv
    obtain ⟨⟨hij, hnil⟩, hp1⟩ := htriv
    subst hij
    have haEq := hsame rfl; subst haEq
    have hp10 : p₁ = 0 := by have := hocc₁.2.1; omega
    have hp20 : p₂ = 0 := by have := hocc₂.2.1; omega
    subst hp10; subst hp20
    have hit1 : it₁ = [] := by
      have := hocc₁.2.2.1.1; rw [hnil] at this; cases it₁ with | nil => rfl | cons _ _ => cases this
    have hit2 : it₂ = [] := by
      have := hocc₂.2.2.1.1; rw [hnil] at this; cases it₂ with | nil => rfl | cons _ _ => cases this
    subst hit1; subst hit2; exact absurd rfl hne
  rw [if_neg htriv] at hchk
  by_cases hdir : (!(i == j) && (checkStaticProgBefore a₁ a₂ || checkStaticProgBefore a₂ a₁)) = true
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at hdir
    rcases hdir.2 with h12 | h21
    · exact Or.inl (syncBefore_of_checkStaticProgBefore h12)
    · exact Or.inr (syncBefore_of_checkStaticProgBefore h21)
  rw [if_neg hdir] at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨he₁, he₂⟩, ha₁F⟩, ha₂F⟩, hg⟩, hp₁⟩, hp₂⟩, hbody⟩ := hchk
  have hf12 : ∀ {it1 it2}, a₁.async = false → a₂.async = true → S.HasProxyFenceBetween L cid M₀ cuts a₁ t it1 a₂ it2 :=
    fun _ h => by simp [ha₂F] at h
  have hf21 : ∀ {it1 it2}, a₂.async = false → a₁.async = true → S.HasProxyFenceBetween L cid M₀ cuts a₂ t it2 a₁ it1 :=
    fun _ h => by simp [ha₁F] at h
  have hp10 : p₁ = 0 := by have := hocc₁.2.1; omega
  have hp20 : p₂ = 0 := by have := hocc₂.2.1; omega
  subst hp10; subst hp20
  by_cases hij : i = j
  · subst hij
    have haEq := hsame rfl; subst haEq
    simp only [↓reduceIte] at hbody
    cases hitSpec : a₁.iters with
    | nil => rw [hitSpec] at hbody; simp at hbody
    | cons dtr rest =>
      cases rest with
      | cons _ _ => rw [hitSpec] at hbody; simp at hbody
      | nil =>
        rcases dtr with ⟨d, tr⟩
        cases d with
        | succ _ => rw [hitSpec] at hbody; simp at hbody
        | zero =>
          cases hsp : a₁.syncPath with
          | nil => rw [hitSpec, hsp] at hbody; simp at hbody
          | cons x r =>
            cases r with
            | nil => rw [hitSpec, hsp] at hbody; simp at hbody
            | cons y r' =>
              cases r' with
              | cons _ _ => rw [hitSpec, hsp] at hbody; simp at hbody
              | nil =>
                have hit1 : ∃ k₁, it₁ = [(0, k₁)] := by
                  have hm := hocc₁.2.2.1.1; rw [hitSpec] at hm
                  cases it₁ with
                  | nil => simp at hm
                  | cons p1 r1 =>
                    cases r1 with
                    | cons _ _ => simp at hm
                    | nil =>
                      rcases p1 with ⟨d1, k1⟩
                      simp at hm; subst hm; exact ⟨k1, rfl⟩
                have hit2 : ∃ k₂, it₂ = [(0, k₂)] := by
                  have hm := hocc₂.2.2.1.1; rw [hitSpec] at hm
                  cases it₂ with
                  | nil => simp at hm
                  | cons p2 r2 =>
                    cases r2 with
                    | cons _ _ => simp at hm
                    | nil =>
                      rcases p2 with ⟨d2, k2⟩
                      simp at hm; subst hm; exact ⟨k2, rfl⟩
                obtain ⟨k₁, rfl⟩ := hit1
                obtain ⟨k₂, rfl⟩ := hit2
                have hkne : k₁ ≠ k₂ := fun h => hne (by rw [h])
                rcases lt_or_gt_of_ne hkne with hlt | hgt
                · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ rfl rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp, hlt])) hf12)
                · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₁ rfl rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp, hgt])) hf12)
  · simp only [hij, ↓reduceIte] at hbody
    cases hsp1 : a₁.syncPath with
    | nil => rw [hsp1] at hbody; cases hbody
    | cons x₁ r₁ =>
      cases r₁ with
      | nil =>
        cases hsp2 : a₂.syncPath with
        | nil => rw [hsp1, hsp2] at hbody; cases hbody
        | cons x₂ r₂ =>
          cases r₂ with
          | nil =>
            rw [hsp1, hsp2] at hbody
            simp only [Bool.or_eq_true, bne_iff_ne] at hbody
            by_cases hlt : x₁ < x₂
            · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hlt])) hf12)
            · by_cases hgt : x₂ < x₁
              · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hgt])) hf21)
              · have hx : x₁ = x₂ := by omega
                have hord : a₁.syncOrder ≠ a₂.syncOrder := hbody.resolve_left (by omega)
                rcases lt_or_gt_of_ne hord with ho | ho
                · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inr ⟨by simp [programPosCmp, hsp1, hsp2, hx], ho⟩) hf12)
                · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl (Or.inr ⟨by simp [programPosCmp, hsp1, hsp2, hx], ho⟩) hf21)
          | cons y₂ r₂' =>
            rw [hsp1, hsp2] at hbody; simp only [bne_iff_ne] at hbody
            rcases lt_or_gt_of_ne hbody with hlt | hgt
            · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hlt])) hf12)
            · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hgt])) hf21)
      | cons y₁ r₁' =>
        cases hsp2 : a₂.syncPath with
        | nil => rw [hsp1, hsp2] at hbody; cases r₁' <;> cases hbody
        | cons x₂ r₂ =>
          cases r₂ with
          | nil =>
            rw [hsp1, hsp2] at hbody; simp only [bne_iff_ne] at hbody
            rcases lt_or_gt_of_ne hbody with hlt | hgt
            · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hlt])) hf12)
            · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hgt])) hf21)
          | cons y₂ r₂' =>
            cases r₁' with
            | cons _ _ => rw [hsp1, hsp2] at hbody; cases hbody
            | nil =>
              cases r₂' with
              | cons _ _ => rw [hsp1, hsp2] at hbody; cases hbody
              | nil =>
                rw [hsp1, hsp2] at hbody
                simp only [Bool.or_eq_true, bne_iff_ne] at hbody
                by_cases hl : x₁ < x₂
                · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hl])) hf12)
                · by_cases hg1 : x₂ < x₁
                  · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hg1])) hf21)
                  · have hx : x₁ = x₂ := by omega
                    let k₁ := (it₁.lookup 0).getD 0
                    let k₂ := (it₂.lookup 0).getD 0
                    by_cases hk1 : k₁ < k₂
                    · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hx, k₁, k₂, hk1])) hf12)
                    · by_cases hk2 : k₂ < k₁
                      · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hx, k₁, k₂, hk2])) hf21)
                      · have hk : k₁ = k₂ := by omega
                        by_cases hy1 : y₁ < y₂
                        · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hx, k₁, k₂, hk, hy1])) hf12)
                        · by_cases hy2 : y₂ < y₁
                          · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp1, hsp2, hx, k₁, k₂, hk, hy2])) hf21)
                          · have hy : y₁ = y₂ := by omega
                            have hord : a₁.syncOrder ≠ a₂.syncOrder := by
                              rcases hbody with (h | h) | h
                              · exact absurd hx h
                              · exact absurd hy h
                              · exact h
                            rcases lt_or_gt_of_ne hord with ho | ho
                            · exact Or.inl (DrfSummary.syncBefore_of_progOrder he₁ hg rfl (Or.inr ⟨by simp [programPosCmp, hsp1, hsp2, hx, k₁, k₂, hk, hy], ho⟩) hf12)
                            · exact Or.inr (DrfSummary.syncBefore_of_progOrder he₂ hg.symm rfl (Or.inr ⟨by simp [programPosCmp, hsp1, hsp2, hx, k₁, k₂, hk, hy], ho⟩) hf21)

/-! ### 4B. Soundness of Pure-`tid`, Mod-`m`, Ring-Buffer, and `cp.async` 1-Hop Rules -/

theorem disj_of_checkPureTidPairs {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ mode : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hmode : mode = 0 ∨ (mode = 1 ∧ t₁ ≠ t₂) ∨ (mode = 2 ∧ t₁ = t₂))
    (hchk : checkPureTidPairs S.ntid a₁ a₂ mode = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  have hm₁ := mem_activeTids_of_active hocc₁
  have hm₂ := mem_activeTids_of_active hocc₂
  intro addr₁ addr₂ hev₁ hev₂
  unfold checkPureTidPairs at hchk
  rcases hmode with rfl | ⟨rfl, hne⟩ | ⟨rfl, rfl⟩
  · simp only [beq_iff_eq, OfNat.zero_ne_ofNat, ↓reduceIte] at hchk
    have h1 := List.all_eq_true.mp hchk t₁ hm₁
    cases hp₁ : evalPureTidGo 64 t₁ a₁.addr with
    | none => rw [hp₁] at h1; cases h1
    | some z₁ =>
      rw [hp₁] at h1
      have h2 := List.all_eq_true.mp h1 t₂ hm₂
      have h01 : ((0 : Nat) == 1) = false := rfl
      simp only [h01, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2
      cases hp₂ : evalPureTidGo 64 t₂ a₂.addr with
      | none => rw [hp₂] at h2; cases h2
      | some z₂ =>
        rw [hp₂] at h2
        have hz1 := evalPureTidGo_sound (env := accessValEnv cuts L cid t₁ p₁ it₁) (M₀ := M₀) rfl hp₁
        have hz2 := evalPureTidGo_sound (env := accessValEnv cuts L cid t₂ p₂ it₂) (M₀ := M₀) rfl hp₂
        rw [hz1] at hev₁; rw [hz2] at hev₂
        injection hev₁ with e1; injection hev₂ with e2; subst e1; subst e2
        exact bytesDisj32_sound h2
  · simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte] at hchk
    have h1 := List.all_eq_true.mp hchk t₁ hm₁
    cases hp₁ : evalPureTidGo 64 t₁ a₁.addr with
    | none => rw [hp₁] at h1; cases h1
    | some z₁ =>
      rw [hp₁] at h1
      have h2 := List.all_eq_true.mp h1 t₂ hm₂
      have hneB : (t₁ == t₂) = false := beq_false_of_ne hne
      simp only [beq_self_eq_true, Bool.true_and, hneB, Bool.false_eq_true, ↓reduceIte] at h2
      cases hp₂ : evalPureTidGo 64 t₂ a₂.addr with
      | none => rw [hp₂] at h2; cases h2
      | some z₂ =>
        rw [hp₂] at h2
        have hz1 := evalPureTidGo_sound (env := accessValEnv cuts L cid t₁ p₁ it₁) (M₀ := M₀) rfl hp₁
        have hz2 := evalPureTidGo_sound (env := accessValEnv cuts L cid t₂ p₂ it₂) (M₀ := M₀) rfl hp₂
        rw [hz1] at hev₁; rw [hz2] at hev₂
        injection hev₁ with e1; injection hev₂ with e2; subst e1; subst e2
        exact bytesDisj32_sound h2
  · simp only [beq_self_eq_true, ↓reduceIte] at hchk
    have h1 := List.all_eq_true.mp hchk t₁ hm₁
    have ha2 : pureTidAllowed a₂.guard t₁ = true := (List.mem_filter.mp hm₂).2
    simp only [ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    cases hp₁ : evalPureTidGo 64 t₁ a₁.addr with
    | none => rw [hp₁] at h1; cases h1
    | some z₁ =>
      cases hp₂ : evalPureTidGo 64 t₁ a₂.addr with
      | none => rw [hp₁, hp₂] at h1; cases h1
      | some z₂ =>
        rw [hp₁, hp₂] at h1
        have hz1 := evalPureTidGo_sound (env := accessValEnv cuts L cid t₁ p₁ it₁) (M₀ := M₀) rfl hp₁
        have hz2 := evalPureTidGo_sound (env := accessValEnv cuts L cid t₁ p₂ it₂) (M₀ := M₀) rfl hp₂
        rw [hz1] at hev₁; rw [hz2] at hev₂
        injection hev₁ with e1; injection hev₂ with e2; subst e1; subst e2
        exact bytesDisj32_sound h1

theorem disj_of_checkPureTidModDiff {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ m : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hne : t₁ ≠ t₂)
    (hchk : checkPureTidModDiff S.ntid m a₁ a₂ = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  unfold checkPureTidModDiff at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨_, hall⟩ := hchk
  have h1 := List.all_eq_true.mp hall t₁ (mem_activeTids_of_active hocc₁)
  cases hp₁ : evalPureTidModGo 64 m t₁ a₁.addr with
  | none => rw [hp₁] at h1; cases h1
  | some r₁ =>
    rw [hp₁] at h1
    have h2 := List.all_eq_true.mp h1 t₂ (mem_activeTids_of_active hocc₂)
    have hneB : (t₁ == t₂) = false := beq_false_of_ne hne
    simp only [hneB, Bool.false_eq_true, ↓reduceIte] at h2
    cases hp₂ : evalPureTidModGo 64 m t₂ a₂.addr with
    | none => rw [hp₂] at h2; cases h2
    | some r₂ =>
      rw [hp₂] at h2
      intro addr₁ addr₂ hev₁ hev₂
      have hv₁ : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ = some (.int addr₁) := by
        unfold evalInt at hev₁
        cases hv : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ with
        | none => rw [hv] at hev₁; cases hev₁
        | some v => rw [hv] at hev₁; cases v with | int z => simp at hev₁; subst hev₁; rfl | _ => cases hev₁
      have hv₂ : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ = some (.int addr₂) := by
        unfold evalInt at hev₂
        cases hv : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ with
        | none => rw [hv] at hev₂; cases hev₂
        | some v => rw [hv] at hev₂; cases v with | int z => simp at hev₂; subst hev₂; rfl | _ => cases hev₂
      obtain ⟨z₁, hz₁, hr1⟩ := evalPureTidModGo_sound rfl (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hp₁ hv₁
      obtain ⟨z₂, hz₂, hr2⟩ := evalPureTidModGo_sound rfl (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hp₂ hv₂
      injection hz₁ with ez1; subst ez1
      injection hz₂ with ez2; subst ez2
      exact bytesDisjMod_sound h2 hr1 hr2

/-- Pure constant + `(iter 0 % P)` evaluator (independent of `tid`, structural & reducible in `decide`). -/
def evalConstRem (P r : Nat) : Nat → SymTerm → Option ℤ
  | 0, _ => none
  | _, .const c => some c
  | _, .var _ | _, .unknown => none
  | fuel + 1, .app1 f a =>
    if isPureIntFn1 f then (evalConstRem P r fuel a).bind f.eval else none
  | fuel + 1, .app2 f a b =>
    match evalIter0Rem? P r f a b with
    | some z => some z
    | none =>
      if isPureIntFn2 f then
        match evalConstRem P r fuel a, evalConstRem P r fuel b with
        | some x, some y => f.eval x y
        | _, _ => none
      else none
  | _ + 1, .app3 _ _ _ _ => none

private theorem evalConstRem_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {P r : Nat}
    (hiter : ∀ u, env (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % P = r % P) :
    ∀ {fuel : Nat} {e : SymTerm} {z : ℤ} {v : Val 𝕜},
      evalConstRem P r fuel e = some z →
      e.evalVal env M₀ = some v →
      v = .int z := by
  intro fuel
  induction fuel with
  | zero => intro e z v h _; cases h
  | succ fuel ih =>
    intro e z v h hev
    cases e with
    | const c =>
      simp only [evalConstRem, Option.some.injEq] at h; subst h
      simp [SymTerm.evalVal] at hev; exact hev.symm
    | var _ | unknown | app3 _ _ _ _ => simp [evalConstRem] at h
    | app1 f a =>
      simp only [evalConstRem] at h; split_ifs at h with hf
      cases ha : evalConstRem P r fuel a with
      | none => rw [ha] at h; cases h
      | some x =>
        rw [ha] at h
        cases hva : a.evalVal env M₀ with
        | none => simp [SymTerm.evalVal, hva] at hev
        | some va =>
          have hvx := ih ha hva; subst hvx
          simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
            fn1_evalVal_pureInt M₀ hf x] at hev
          simp only [Option.bind_some] at h
          rw [h] at hev; injection hev with hveq; exact hveq.symm
    | app2 f a b =>
      simp only [evalConstRem] at h
      cases hrem : evalIter0Rem? P r f a b with
      | some zr =>
        rw [hrem] at h; injection h with hz; subst hz
        exact evalIter0Rem?_sound hiter hrem hev
      | none =>
        rw [hrem] at h; split_ifs at h with hf
        cases ha : evalConstRem P r fuel a with
        | none => rw [ha] at h; cases h
        | some x =>
          cases hb : evalConstRem P r fuel b with
          | none => rw [ha, hb] at h; cases h
          | some y =>
            rw [ha, hb] at h
            cases hva : a.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva] at hev
            | some va =>
              cases hvb : b.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva, hvb] at hev
              | some vb =>
                have hvx := ih ha hva; have hvy := ih hb hvb; subst hvx; subst hvy
                simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                  fn2_evalVal_pureInt env M₀ hf x y] at hev
                dsimp only at h
                rw [h] at hev; injection hev with hveq; exact hveq.symm

/-- Decompose a 32-bit address expression `(with iter 0 % P = r)` into `(off, core)` such that
`val(e) % 2^32 = (val(core) + off) % 2^32`. Distributes shifts over additive offsets. -/
def splitOffset32 (P r : Nat) : Nat → SymTerm → ℤ × SymTerm
  | 0, e => (0, e)
  | fuel + 1, e =>
    match e with
    | .app2 (.ibin .add ty) a b =>
      if ty.width == .w32 then
        match evalConstRem P r 32 a with
        | some ca =>
          if isIntExpr b then
            let (ob, cb) := splitOffset32 P r fuel b
            ((ca + ob) % 4294967296, cb)
          else (0, e)
        | none =>
          match evalConstRem P r 32 b with
          | some cb =>
            if isIntExpr a then
              let (oa, ca) := splitOffset32 P r fuel a
              ((oa + cb) % 4294967296, ca)
            else (0, e)
          | none => (0, e)
      else (0, e)
    | .app2 (.shl ty) a (.const s) =>
      if ty.width == .w32 && isIntExpr a && 0 ≤ s && s.toNat ≤ 32 then
        let (oa, ca) := splitOffset32 P r fuel a
        if oa == 0 then (0, e)
        else ((oa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296, .app2 (.shl ty) ca (.const s))
      else (0, e)
    | _ => (0, e)

private theorem splitOffset32_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {P r : Nat}
    (hintEnv : ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart → ∀ u, env v = some u → ∃ z, u = .int z)
    (hiter : ∀ u, env (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % P = r % P) :
    ∀ {fuel : Nat} {e core : SymTerm} {off z : ℤ},
      splitOffset32 P r fuel e = (off, core) →
      e.evalVal env M₀ = some (.int z) →
      ∃ x : ℤ, core.evalVal env M₀ = some (.int x) ∧ z % 4294967296 = (x + off) % 4294967296 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e core off z hs hev
    simp only [splitOffset32, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨z, hev, by simp⟩
  | succ fuel ih =>
    intro e core off z hs hev
    cases e with
    | const _ | var _ | unknown | app1 _ _ | app3 _ _ _ _ =>
      simp only [splitOffset32, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      exact ⟨z, hev, by simp⟩
    | app2 f a b =>
      cases f with
      | ibin op ty =>
        cases op with
        | add =>
          simp only [splitOffset32] at hs
          by_cases hw : (ty.width == .w32) = true
          · simp only [hw, ↓reduceIte] at hs
            have hw32 : ty.width = .w32 := beq_iff_eq.mp hw
            have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
            have hdvd : (2 ^ ty.width.bits : Nat) % 4294967296 = 0 := by rw [hw32]; rfl
            have hread : ∀ x : ℤ, ty.read x % 4294967296 = x % 4294967296 := fun x => by
              simpa using itype_read_mod_eq ty 4294967296 x hdvd
            cases hca : evalConstRem P r 32 a with
            | some ca =>
              rw [hca] at hs; dsimp only at hs
              by_cases hib : isIntExpr b = true
              · simp only [hib, ↓reduceIte] at hs
                cases hsb : splitOffset32 P r fuel b with
                | mk ob cb =>
                  rw [hsb] at hs; simp only [Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  cases hva : a.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva] at hev
                  | some va =>
                    cases hvb : b.evalVal env M₀ with
                    | none => simp [SymTerm.evalVal, hva, hvb] at hev
                    | some vb =>
                      have hcaEq := evalConstRem_sound hiter hca hva; subst hcaEq
                      obtain ⟨vbz, rfl⟩ := evalVal_isIntExpr hintEnv hib hvb
                      obtain ⟨xb, hcb, hmodb⟩ := ih hsb hvb
                      simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                        IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hev
                      subst hev
                      refine ⟨xb, hcb, ?_⟩
                      rw [hbits, Int.emod_emod, Int.add_emod, hread ca, hread vbz, hmodb,
                        ← Int.add_emod, Int.add_emod xb ((ca + ob) % 4294967296), Int.emod_emod, ← Int.add_emod]
                      congr 1; ring
              · simp only [hib, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                exact ⟨z, hev, by simp⟩
            | none =>
              rw [hca] at hs; dsimp only at hs
              cases hcb : evalConstRem P r 32 b with
              | some cb =>
                rw [hcb] at hs; dsimp only at hs
                by_cases hia : isIntExpr a = true
                · simp only [hia, ↓reduceIte] at hs
                  cases hsa : splitOffset32 P r fuel a with
                  | mk oa ca =>
                    rw [hsa] at hs; simp only [Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl⟩
                    cases hva : a.evalVal env M₀ with
                    | none => simp [SymTerm.evalVal, hva] at hev
                    | some va =>
                      cases hvb : b.evalVal env M₀ with
                      | none => simp [SymTerm.evalVal, hva, hvb] at hev
                      | some vb =>
                        obtain ⟨vaz, rfl⟩ := evalVal_isIntExpr hintEnv hia hva
                        have hcbEq := evalConstRem_sound hiter hcb hvb; subst hcbEq
                        obtain ⟨xa, hcaEv, hmoda⟩ := ih hsa hva
                        simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                          Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                          IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hev
                        subst hev
                        refine ⟨xa, hcaEv, ?_⟩
                        rw [hbits, Int.emod_emod, Int.add_emod, hread vaz, hread cb, hmoda,
                          ← Int.add_emod, Int.add_emod xa ((oa + cb) % 4294967296), Int.emod_emod, ← Int.add_emod]
                        congr 1; ring
                · simp only [hia, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact ⟨z, hev, by simp⟩
              | none =>
                rw [hcb] at hs; dsimp only at hs; simp only [Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                exact ⟨z, hev, by simp⟩
          · simp only [hw, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
            exact ⟨z, hev, by simp⟩
        | _ =>
          simp only [splitOffset32, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
          exact ⟨z, hev, by simp⟩
      | shl ty =>
        cases b with
        | const s =>
          simp only [splitOffset32] at hs
          by_cases hcond : (ty.width == .w32 && isIntExpr a && decide (0 ≤ s) && decide (s.toNat ≤ 32)) = true
          · simp only [hcond, ↓reduceIte] at hs
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            obtain ⟨⟨⟨hw32, hia⟩, hs0⟩, hsle⟩ := hcond
            cases hsa : splitOffset32 P r fuel a with
            | mk oa ca =>
              rw [hsa] at hs; dsimp only at hs
              by_cases hoa : (oa == 0) = true
              · simp only [hoa, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                exact ⟨z, hev, by simp⟩
              · simp only [hoa, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                cases hva : a.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva] at hev
                | some va =>
                  obtain ⟨vaz, rfl⟩ := evalVal_isIntExpr hintEnv hia hva
                  obtain ⟨xa, hcaEv, hmoda⟩ := ih hsa hva
                  have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
                  have hmin : min s.toNat ty.width.bits = s.toNat := Nat.min_eq_left (by rw [hw32]; exact hsle)
                  simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
                    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                    Option.map_some, Option.some.injEq, Val.int.injEq] at hev
                  subst hev
                  refine ⟨(xa * (2 ^ min s.toNat ty.width.bits : Nat)) % (2 : ℤ) ^ ty.width.bits, ?_, ?_⟩
                  · simp [SymTerm.evalVal, hcaEv, Fn2.evalVal, Fn2.isData, Fn2.eval]
                  · rw [hbits, hmin, Int.emod_emod]
                    calc (vaz * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296
                        = ((vaz % 4294967296) * (((2 ^ s.toNat : Nat) : ℤ) % 4294967296)) % 4294967296 :=
                          Int.mul_emod _ _ _
                      _ = (((xa + oa) % 4294967296) * (((2 ^ s.toNat : Nat) : ℤ) % 4294967296)) % 4294967296 := by
                          rw [hmoda]
                      _ = ((xa + oa) * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296 :=
                          (Int.mul_emod _ _ _).symm
                      _ = (xa * ((2 ^ s.toNat : Nat) : ℤ) + oa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296 := by
                          congr 1; ring
                      _ = ((xa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296 +
                           (oa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296) % 4294967296 :=
                          Int.add_emod _ _ _
          · simp only [hcond, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
            exact ⟨z, hev, by simp⟩
        | _ =>
          simp only [splitOffset32, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
          exact ⟨z, hev, by simp⟩
      | _ =>
        simp only [splitOffset32, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
        exact ⟨z, hev, by simp⟩

private theorem disjointMod_add_cancel {M a₁ a₂ x d₁ d₂ : ℤ} {b₁ b₂ : Nat}
    (h1 : a₁ % M = (x + d₁) % M) (h2 : a₂ % M = (x + d₂) % M)
    (hd : DisjointMod M d₁ b₁ d₂ b₂) : DisjointMod M a₁ b₁ a₂ b₂ := by
  have hsub1 : (a₂ - a₁) % M = (d₂ - d₁) % M := by
    rw [Int.sub_emod, h1, h2, ← Int.sub_emod]
    have : x + d₂ - (x + d₁) = d₂ - d₁ := by ring
    rw [this]
  have hsub2 : (a₁ - a₂) % M = (d₁ - d₂) % M := by
    rw [Int.sub_emod, h1, h2, ← Int.sub_emod]
    have : x + d₁ - (x + d₂) = d₁ - d₂ := by ring
    rw [this]
  exact ⟨by rw [hsub1]; exact hd.1, by rw [hsub2]; exact hd.2⟩

private def isPartEqConst (k : Nat) : SymTerm → Bool
  | .app2 (.setp .eq { basic := .s, width := .w64 }) (.var .accessPart) (.const c) => c == (k : ℤ)
  | _ => false

/-- Peel an `n`-branch `selp (accessPart == k)` chain (`n = parts - k ≥ 1`). -/
def peelPartBranches : Nat → Nat → SymTerm → Option (List SymTerm)
  | _, 0, _ => none
  | _, 1, e => some [e]
  | k, n + 2, .app3 .selp cond a b =>
    if isPartEqConst k cond then
      (peelPartBranches (k + 1) (n + 1) b).map (a :: ·)
    else none
  | _, _ + 2, _ => none

private theorem peelPartBranches_evalVal {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {p : Nat}
    (hpEnv : env .accessPart = some (.int (p : ℤ))) (hpLt : p < 65536) :
    ∀ {n k : Nat} {e : SymTerm} {bs : List SymTerm},
      peelPartBranches k n e = some bs → k ≤ p → p < k + n →
      ∃ b, bs[p - k]? = some b ∧ e.evalVal env M₀ = b.evalVal env M₀
  | 0, _, _, _, h, _, _ => by cases h
  | 1, k, e, bs, h, hle, hlt => by
    simp only [peelPartBranches, Option.some.injEq] at h; subst h
    have hpk : p - k = 0 := by omega
    rw [hpk]; exact ⟨e, rfl, rfl⟩
  | n + 2, k, e, bs, h, hle, hlt => by
    cases e with
    | app3 f cond a b =>
      cases f with
      | selp =>
        simp only [peelPartBranches] at h
        split_ifs at h with hcond
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨bs', hbs', rfl⟩ := h
        cases cond with
        | app2 f2 x y =>
          cases f2 with
          | setp cmp ty =>
            cases cmp <;> try (simp [isPartEqConst] at hcond)
            rcases ty with ⟨bs_, wd_⟩
            cases bs_ <;> try (simp [isPartEqConst] at hcond)
            cases wd_ <;> try (simp [isPartEqConst] at hcond)
            cases x with
            | var v =>
              cases v <;> try (simp [isPartEqConst] at hcond)
              cases y with
              | const c =>
                simp only [isPartEqConst, beq_iff_eq] at hcond; subst hcond
                have hcEval : (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) (.var .accessPart) (.const (k : ℤ))).evalVal env M₀ =
                    some (.int (if p = k then 1 else 0)) := by
                  simp only [SymTerm.evalVal, hpEnv, Option.bind_eq_bind, Option.bind_some,
                    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read,
                    Option.map_some, Option.some.injEq, Val.int.injEq]
                  have htsP : toSigned .w64 (p : ℤ) = (p : ℤ) := by
                    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                  have htsK : toSigned .w64 (k : ℤ) = (k : ℤ) := by
                    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                  rw [htsP, htsK]; by_cases hpk : p = k <;> simp [hpk]
                by_cases hpk : p = k
                · subst hpk
                  simp only [Nat.sub_self, List.getElem?_cons_zero]
                  refine ⟨a, rfl, ?_⟩
                  rw [SymTerm.evalVal, hcEval]
                  simp only [↓reduceIte, Option.bind_eq_bind, Option.bind_some]
                · have hpk' : k + 1 ≤ p := by omega
                  have hlt' : p < k + 1 + (n + 1) := by omega
                  obtain ⟨br, hbr, hevB⟩ := peelPartBranches_evalVal hpEnv hpLt hbs' hpk' hlt'
                  have hidx : p - k = (p - (k + 1)) + 1 := by omega
                  rw [hidx, List.getElem?_cons_succ]
                  refine ⟨br, hbr, ?_⟩
                  rw [SymTerm.evalVal, hcEval]
                  simp only [hpk, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
                  exact hevB
              | _ => simp [isPartEqConst] at hcond
            | _ => simp [isPartEqConst] at hcond
          | _ => simp [isPartEqConst] at hcond
        | _ => simp [isPartEqConst] at hcond
      | _ => simp [peelPartBranches] at h
    | _ => simp [peelPartBranches] at h

/-- Generalize `splitOffset32 1 0` to collect a finite set of constant 32-bit offsets around a
shared core across `selp` arms that reduce to the same core. -/
private def evalConstSet32 : Nat → SymTerm → Option (List ℤ)
  | 0, _ => none
  | fuel + 1, .app3 .selp _ a b =>
    match evalConstSet32 fuel a, evalConstSet32 fuel b with
    | some cas, some cbs => some (cas ++ cbs)
    | _, _ => none
  | _, e => (evalConstRem 1 0 32 e).map fun c => [c]

private theorem evalConstSet32_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hiter : ∀ u, env (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1) :
    ∀ {fuel : Nat} {e : SymTerm} {cs : List ℤ} {v : Val 𝕜},
      evalConstSet32 fuel e = some cs →
      e.evalVal env M₀ = some v →
      ∃ c ∈ cs, v = .int c := by
  intro fuel
  induction fuel with
  | zero =>
    intro e cs v h _; cases h
  | succ fuel ih =>
    intro e cs v h hev
    cases e with
    | app3 f cond a b =>
      cases f with
      | selp =>
        simp only [evalConstSet32] at h
        cases ha : evalConstSet32 fuel a with
        | none => rw [ha] at h; cases h
        | some cas =>
          cases hb : evalConstSet32 fuel b with
          | none => rw [ha, hb] at h; cases h
          | some cbs =>
            rw [ha, hb] at h; injection h with h; subst h
            cases hvc : cond.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hvc] at hev
            | some vc =>
              rw [SymTerm.evalVal, hvc] at hev
              simp only [Option.bind_eq_bind, Option.bind_some] at hev
              split_ifs at hev
              · obtain ⟨c, hc, rfl⟩ := ih ha hev
                exact ⟨c, List.mem_append_left _ hc, rfl⟩
              · obtain ⟨c, hc, rfl⟩ := ih hb hev
                exact ⟨c, List.mem_append_right _ hc, rfl⟩
      | _ =>
        simp only [evalConstSet32, Option.map_eq_some_iff] at h
        obtain ⟨c, hc, rfl⟩ := h
        exact ⟨c, List.mem_singleton.mpr rfl, evalConstRem_sound hiter hc hev⟩
    | _ =>
      simp only [evalConstSet32, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact ⟨c, List.mem_singleton.mpr rfl, evalConstRem_sound hiter hc hev⟩

private def splitOffsetSet32 : Nat → SymTerm → List ℤ × SymTerm
  | 0, e => ([0], e)
  | fuel + 1, e =>
    match e with
    | .app2 (.ibin .add ty) a b =>
      if ty.width == .w32 then
        match evalConstSet32 4 a with
        | some cas =>
          if isIntExpr b then
            let (obs, cb) := splitOffsetSet32 fuel b
            (cas.flatMap (fun ca => obs.map (fun ob => (ca + ob) % 4294967296)), cb)
          else ([0], e)
        | none =>
          match evalConstSet32 4 b with
          | some cbs =>
            if isIntExpr a then
              let (oas, ca) := splitOffsetSet32 fuel a
              (oas.flatMap (fun oa => cbs.map (fun cb => (oa + cb) % 4294967296)), ca)
            else ([0], e)
          | none => ([0], e)
      else ([0], e)
    | .app2 (.shl ty) a (.const s) =>
      if ty.width == .w32 && isIntExpr a && 0 ≤ s && s.toNat ≤ 32 then
        let (oas, ca) := splitOffsetSet32 fuel a
        if oas == [0] then ([0], e)
        else (oas.map (fun oa => (oa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296), .app2 (.shl ty) ca (.const s))
      else ([0], e)
    | .app3 .selp _ a b =>
      let (oas, ca) := splitOffsetSet32 fuel a
      let (obs, cb) := splitOffsetSet32 fuel b
      if symTermEq ca cb then (oas ++ obs, ca) else ([0], e)
    | _ => ([0], e)

private theorem splitOffsetSet32_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hintEnv : ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart → ∀ u, env v = some u → ∃ z, u = .int z)
    (hiter : ∀ u, env (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1) :
    ∀ {fuel : Nat} {e core : SymTerm} {offs : List ℤ} {z : ℤ},
      splitOffsetSet32 fuel e = (offs, core) →
      e.evalVal env M₀ = some (.int z) →
      ∃ x : ℤ, core.evalVal env M₀ = some (.int x) ∧
        ∃ off ∈ offs, z % 4294967296 = (x + off) % 4294967296 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e core offs z hs hev
    simp only [splitOffsetSet32, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
  | succ fuel ih =>
    intro e core offs z hs hev
    cases e with
    | const _ | var _ | unknown | app1 _ _ =>
      simp only [splitOffsetSet32, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
    | app3 f cond a b =>
      cases f with
      | selp =>
        simp only [splitOffsetSet32] at hs
        cases hsa : splitOffsetSet32 fuel a with
        | mk oas ca =>
          cases hsb : splitOffsetSet32 fuel b with
          | mk obs cb =>
            rw [hsa, hsb] at hs; dsimp only at hs
            by_cases heq : symTermEq ca cb = true
            · simp only [heq, ↓reduceIte, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              have hcab : ca = cb := (symTermEq_iff _ _).mp heq; subst hcab
              cases hvc : cond.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hvc] at hev
              | some vc =>
                rw [SymTerm.evalVal, hvc] at hev
                simp only [Option.bind_eq_bind, Option.bind_some] at hev
                split_ifs at hev
                · obtain ⟨x, hx, o, ho, hmod⟩ := ih hsa hev
                  exact ⟨x, hx, o, List.mem_append_left _ ho, hmod⟩
                · obtain ⟨x, hx, o, ho, hmod⟩ := ih hsb hev
                  exact ⟨x, hx, o, List.mem_append_right _ ho, hmod⟩
            · simp only [heq, ↓reduceIte, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
      | _ =>
        simp only [splitOffsetSet32, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
    | app2 f a b =>
      cases f with
      | ibin op ty =>
        cases op with
        | add =>
          simp only [splitOffsetSet32] at hs
          by_cases hw : (ty.width == .w32) = true
          · simp only [hw, ↓reduceIte] at hs
            have hw32 : ty.width = .w32 := beq_iff_eq.mp hw
            have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
            have hdvd : (2 ^ ty.width.bits : Nat) % 4294967296 = 0 := by rw [hw32]; rfl
            have hread : ∀ x : ℤ, ty.read x % 4294967296 = x % 4294967296 := fun x => by
              simpa using itype_read_mod_eq ty 4294967296 x hdvd
            cases hca : evalConstSet32 4 a with
            | some cas =>
              rw [hca] at hs; dsimp only at hs
              by_cases hib : isIntExpr b = true
              · simp only [hib, ↓reduceIte] at hs
                cases hsb : splitOffsetSet32 fuel b with
                | mk obs cb =>
                  rw [hsb] at hs; simp only [Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  cases hva : a.evalVal env M₀ with
                  | none => simp [SymTerm.evalVal, hva] at hev
                  | some va =>
                    cases hvb : b.evalVal env M₀ with
                    | none => simp [SymTerm.evalVal, hva, hvb] at hev
                    | some vb =>
                      obtain ⟨ca, hcaMem, rfl⟩ := evalConstSet32_sound hiter hca hva
                      obtain ⟨vbz, rfl⟩ := evalVal_isIntExpr hintEnv hib hvb
                      obtain ⟨xb, hcb, ob, hob, hmodb⟩ := ih hsb hvb
                      simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                        IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hev
                      subst hev
                      refine ⟨xb, hcb, (ca + ob) % 4294967296,
                        List.mem_flatMap.mpr ⟨ca, hcaMem, List.mem_map.mpr ⟨ob, hob, rfl⟩⟩, ?_⟩
                      rw [hbits, Int.emod_emod, Int.add_emod, hread ca, hread vbz, hmodb,
                        ← Int.add_emod, Int.add_emod xb ((ca + ob) % 4294967296), Int.emod_emod, ← Int.add_emod]
                      congr 1; ring
              · simp only [hib, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
            | none =>
              rw [hca] at hs; dsimp only at hs
              cases hcb : evalConstSet32 4 b with
              | some cbs =>
                rw [hcb] at hs; dsimp only at hs
                by_cases hia : isIntExpr a = true
                · simp only [hia, ↓reduceIte] at hs
                  cases hsa : splitOffsetSet32 fuel a with
                  | mk oas ca =>
                    rw [hsa] at hs; simp only [Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl⟩
                    cases hva : a.evalVal env M₀ with
                    | none => simp [SymTerm.evalVal, hva] at hev
                    | some va =>
                      cases hvb : b.evalVal env M₀ with
                      | none => simp [SymTerm.evalVal, hva, hvb] at hev
                      | some vb =>
                        obtain ⟨vaz, rfl⟩ := evalVal_isIntExpr hintEnv hia hva
                        obtain ⟨cb, hcbMem, rfl⟩ := evalConstSet32_sound hiter hcb hvb
                        obtain ⟨xa, hcaEv, oa, hoa, hmoda⟩ := ih hsa hva
                        simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                          Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                          IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at hev
                        subst hev
                        refine ⟨xa, hcaEv, (oa + cb) % 4294967296,
                          List.mem_flatMap.mpr ⟨oa, hoa, List.mem_map.mpr ⟨cb, hcbMem, rfl⟩⟩, ?_⟩
                        rw [hbits, Int.emod_emod, Int.add_emod, hread vaz, hread cb, hmoda,
                          ← Int.add_emod, Int.add_emod xa ((oa + cb) % 4294967296), Int.emod_emod, ← Int.add_emod]
                        congr 1; ring
                · simp only [hia, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
              | none =>
                rw [hcb] at hs; dsimp only at hs; simp only [Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
          · simp only [hw, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
            exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
        | _ =>
          simp only [splitOffsetSet32, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
          exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
      | shl ty =>
        cases b with
        | const s =>
          simp only [splitOffsetSet32] at hs
          by_cases hcond : (ty.width == .w32 && isIntExpr a && decide (0 ≤ s) && decide (s.toNat ≤ 32)) = true
          · simp only [hcond, ↓reduceIte] at hs
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            obtain ⟨⟨⟨hw32, hia⟩, hs0⟩, hsle⟩ := hcond
            cases hsa : splitOffsetSet32 fuel a with
            | mk oas ca =>
              rw [hsa] at hs; dsimp only at hs
              by_cases hoa : (oas == [0]) = true
              · simp only [hoa, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
              · simp only [hoa, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                cases hva : a.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva] at hev
                | some va =>
                  obtain ⟨vaz, rfl⟩ := evalVal_isIntExpr hintEnv hia hva
                  obtain ⟨xa, hcaEv, oa, hoaM, hmoda⟩ := ih hsa hva
                  have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
                  have hmin : min s.toNat ty.width.bits = s.toNat := Nat.min_eq_left (by rw [hw32]; exact hsle)
                  simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
                    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                    Option.map_some, Option.some.injEq, Val.int.injEq] at hev
                  subst hev
                  refine ⟨(xa * (2 ^ min s.toNat ty.width.bits : Nat)) % (2 : ℤ) ^ ty.width.bits, ?_,
                    (oa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296, List.mem_map.mpr ⟨oa, hoaM, rfl⟩, ?_⟩
                  · simp [SymTerm.evalVal, hcaEv, Fn2.evalVal, Fn2.isData, Fn2.eval]
                  · rw [hbits, hmin, Int.emod_emod]
                    calc (vaz * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296
                        = ((vaz % 4294967296) * (((2 ^ s.toNat : Nat) : ℤ) % 4294967296)) % 4294967296 :=
                          Int.mul_emod _ _ _
                      _ = (((xa + oa) % 4294967296) * (((2 ^ s.toNat : Nat) : ℤ) % 4294967296)) % 4294967296 := by
                          rw [hmoda]
                      _ = ((xa + oa) * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296 :=
                          (Int.mul_emod _ _ _).symm
                      _ = (xa * ((2 ^ s.toNat : Nat) : ℤ) + oa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296 := by
                          congr 1; ring
                      _ = ((xa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296 +
                           (oa * ((2 ^ s.toNat : Nat) : ℤ)) % 4294967296) % 4294967296 :=
                          Int.add_emod _ _ _
          · simp only [hcond, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
            exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
        | _ =>
          simp only [splitOffsetSet32, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
          exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩
      | _ =>
        simp only [splitOffsetSet32, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
        exact ⟨z, hev, 0, List.mem_singleton.mpr rfl, by simp⟩

private def checkPairwiseDisj32Sets (bytes : Nat) : List (List ℤ) → Bool
  | [] => true
  | os :: rest =>
    rest.all (fun os' => os.all fun o => os'.all fun o' => bytesDisj32 o bytes o' bytes) &&
    checkPairwiseDisj32Sets bytes rest

private theorem checkPairwiseDisj32Sets_sound {bytes : Nat} :
    ∀ {offSets : List (List ℤ)}, checkPairwiseDisj32Sets bytes offSets = true →
      ∀ {i j : Nat} {os₁ os₂ : List ℤ} {o₁ o₂ : ℤ},
        i ≠ j → offSets[i]? = some os₁ → offSets[j]? = some os₂ →
        o₁ ∈ os₁ → o₂ ∈ os₂ →
        DisjointMod 4294967296 o₁ bytes o₂ bytes
  | [], _, i, _, _, _, _, _, _, hi, _, _, _ => by simp at hi
  | os :: rest, h, i, j, os₁, os₂, o₁, o₂, hne, hi, hj, hm₁, hm₂ => by
    simp only [checkPairwiseDisj32Sets, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        simp only [List.getElem?_cons_succ] at hj
        have h1 := List.all_eq_true.mp h.1 os₂ (List.mem_of_getElem? hj)
        have h2 := List.all_eq_true.mp h1 o₁ hm₁
        exact bytesDisj32_sound (List.all_eq_true.mp h2 o₂ hm₂)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        simp only [List.getElem?_cons_succ] at hi
        have h1 := List.all_eq_true.mp h.1 os₁ (List.mem_of_getElem? hi)
        have h2 := List.all_eq_true.mp h1 o₂ hm₂
        exact disjointMod_symm (bytesDisj32_sound (List.all_eq_true.mp h2 o₁ hm₁))
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact checkPairwiseDisj32Sets_sound h.2 (by omega) hi hj hm₁ hm₂

/-- Check that a multi-part access (`1 ≤ parts < 65536`) splits via `selp (accessPart == k)`
into branches sharing one `accessPart`-free 32-bit core whose constant offset sets are pairwise
byte-disjoint mod `2^32`. -/
def checkSelfPartDisj (a : SharedAccessSummary) : Bool :=
  decide (1 ≤ a.parts ∧ a.parts < 65536) &&
  match peelPartBranches 0 a.parts a.addr with
  | some (b0 :: brest) =>
    let (os0, c0) := splitOffsetSet32 16 b0
    noPartVar c0 &&
    let pairs := brest.map (splitOffsetSet32 16)
    pairs.all (fun (_, c) => symTermEq c c0) &&
    checkPairwiseDisj32Sets a.bytes (os0 :: pairs.map Prod.fst)
  | _ => false

theorem disjointMod_of_checkSelfPartDisj {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a : SharedAccessSummary} {t p₁ p₂ : Nat} {it : List (Nat × Nat)}
    (hchk : checkSelfPartDisj a = true)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a t p₁ it)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a t p₂ it)
    (hpNe : p₁ ≠ p₂)
    {addr₁ addr₂ : ℤ}
    (hev₁ : evalInt (accessValEnv cuts L cid t p₁ it) M₀ a.addr = some addr₁)
    (hev₂ : evalInt (accessValEnv cuts L cid t p₂ it) M₀ a.addr = some addr₂) :
    DisjointMod 4294967296 addr₁ a.bytes addr₂ a.bytes := by
  unfold checkSelfPartDisj at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨_, hpBound⟩, hchk⟩ := hchk
  cases hpeel : peelPartBranches 0 a.parts a.addr with
  | none => rw [hpeel] at hchk; cases hchk
  | some bs =>
    cases bs with
    | nil => rw [hpeel] at hchk; cases hchk
    | cons b0 brest =>
      rw [hpeel] at hchk; dsimp only at hchk
      cases hsp0 : splitOffsetSet32 16 b0 with
      | mk os0 c0 =>
        rw [hsp0] at hchk; simp only [Bool.and_eq_true] at hchk
        obtain ⟨hnoP, hallCore, hpw⟩ := hchk
        have hp₁Lt : p₁ < a.parts := hocc₁.2.1
        have hp₂Lt : p₂ < a.parts := hocc₂.2.1
        obtain ⟨b₁, hb₁, hevB₁⟩ := peelPartBranches_evalVal (env := accessValEnv cuts L cid t p₁ it)
          (M₀ := M₀) (p := p₁) rfl (by omega) hpeel (Nat.zero_le _) (by omega)
        obtain ⟨b₂, hb₂, hevB₂⟩ := peelPartBranches_evalVal (env := accessValEnv cuts L cid t p₂ it)
          (M₀ := M₀) (p := p₂) rfl (by omega) hpeel (Nat.zero_le _) (by omega)
        simp only [Nat.sub_zero] at hb₁ hb₂
        have hintEnv : ∀ p, ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart →
            ∀ u, accessValEnv cuts L cid t p it v = some u → ∃ z, u = .int z := by
          intro p v hv u hu
          rcases hv with rfl | ⟨d, rfl⟩ | rfl
          · simp only [accessValEnv, iterListEnv, cutThreadEnv] at hu; injection hu with hu; exact ⟨_, hu.symm⟩
          · simp only [accessValEnv, iterListEnv] at hu
            cases hl : it.lookup d with
            | none => rw [hl] at hu; cases hu
            | some k => rw [hl] at hu; injection hu with hu; exact ⟨_, hu.symm⟩
          · simp only [accessValEnv] at hu; injection hu with hu; exact ⟨_, hu.symm⟩
        have hiter1 : ∀ p, ∀ u, accessValEnv cuts L cid t p it (.iter 0) = some u →
            ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
          intro p u hu
          simp only [accessValEnv, iterListEnv] at hu
          cases hl : it.lookup 0 with
          | none => rw [hl] at hu; cases hu
          | some k => rw [hl] at hu; injection hu with hu; exact ⟨k, hu.symm, by omega⟩
        have getOffCore : ∀ {idx : Nat} {bi : SymTerm}, (b0 :: brest)[idx]? = some bi →
            ∃ osi, (os0 :: (brest.map (splitOffsetSet32 16)).map Prod.fst)[idx]? = some osi ∧
              splitOffsetSet32 16 bi = (osi, c0) := by
          intro idx bi hbi
          cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hbi; subst hbi
            exact ⟨os0, rfl, hsp0⟩
          | succ idx' =>
            simp only [List.getElem?_cons_succ] at hbi ⊢
            rw [List.getElem?_map, List.getElem?_map, hbi]
            simp only [Option.map_some]
            have hmem : splitOffsetSet32 16 bi ∈ brest.map (splitOffsetSet32 16) :=
              List.mem_map.mpr ⟨bi, List.mem_of_getElem? hbi, rfl⟩
            have hceq := (symTermEq_iff _ _).mp (List.all_eq_true.mp hallCore _ hmem)
            refine ⟨(splitOffsetSet32 16 bi).1, rfl, ?_⟩
            cases hsp : splitOffsetSet32 16 bi with
            | mk osi ci => rw [hsp] at hceq; dsimp only at hceq; subst hceq; rfl
        obtain ⟨os₁, hos₁, hsp₁⟩ := getOffCore hb₁
        obtain ⟨os₂, hos₂, hsp₂⟩ := getOffCore hb₂
        have hev₁' : b₁.evalVal (accessValEnv cuts L cid t p₁ it) M₀ = some (.int addr₁) := by
          unfold evalInt at hev₁; rw [hevB₁] at hev₁
          cases hv : b₁.evalVal (accessValEnv cuts L cid t p₁ it) M₀ with
          | none => rw [hv] at hev₁; cases hev₁
          | some vv => rw [hv] at hev₁; cases vv with | int z => injection hev₁ with hz; subst hz; rfl | _ => cases hev₁
        have hev₂' : b₂.evalVal (accessValEnv cuts L cid t p₂ it) M₀ = some (.int addr₂) := by
          unfold evalInt at hev₂; rw [hevB₂] at hev₂
          cases hv : b₂.evalVal (accessValEnv cuts L cid t p₂ it) M₀ with
          | none => rw [hv] at hev₂; cases hev₂
          | some vv => rw [hv] at hev₂; cases vv with | int z => injection hev₂ with hz; subst hz; rfl | _ => cases hev₂
        obtain ⟨x₁, hx₁, o₁, ho₁M, hmod₁⟩ := splitOffsetSet32_sound (hintEnv p₁) (hiter1 p₁) hsp₁ hev₁'
        obtain ⟨x₂, hx₂, o₂, ho₂M, hmod₂⟩ := splitOffsetSet32_sound (hintEnv p₂) (hiter1 p₂) hsp₂ hev₂'
        have hcoreEq : c0.evalVal (accessValEnv cuts L cid t p₁ it) M₀ = c0.evalVal (accessValEnv cuts L cid t p₂ it) M₀ :=
          evalVal_noPartVar (fun v hv => by cases v with | accessPart => exact absurd rfl hv | _ => rfl) hnoP
        rw [hx₁, hx₂] at hcoreEq
        injection hcoreEq with hvalEq; injection hvalEq with hxEq; subst hxEq
        exact disjointMod_add_cancel hmod₁ hmod₂ (checkPairwiseDisj32Sets_sound hpw hpNe hos₁ hos₂ ho₁M ho₂M)

/-- Same-thread `(iter 0 % P)` byte-disjointness checker for two modular classes `(r₁, r₂)`.
First tries `O(1)` 32-bit modular translation cancellation (`splitOffset32`); falls back to
exact per-thread evaluation. -/
def checkPureTidRemDisj (ntid P : Nat) (a₁ a₂ : SharedAccessSummary) (r₁ r₂ : Nat) : Bool :=
  let (o₁, c₁) := splitOffset32 P r₁ 16 a₁.addr
  let (o₂, c₂) := splitOffset32 P r₂ 16 a₂.addr
  (symTermEq c₁ c₂ && noIterOrPartVar c₁ && bytesDisj32 o₁ a₁.bytes o₂ a₂.bytes) ||
  (activeTids ntid a₁.guard).all fun t =>
    if !pureTidAllowed a₂.guard t then true
    else match evalPureTidRemGo 64 P t r₁ a₁.addr, evalPureTidRemGo 64 P t r₂ a₂.addr with
      | some z₁, some z₂ => bytesDisj32 z₁ a₁.bytes z₂ a₂.bytes
      | _, _ => false

theorem disj_of_checkPureTidRemDisj {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t p₁ p₂ P r₁ r₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t p₂ it₂)
    (hit₁ : ∀ u, accessValEnv cuts L cid t p₁ it₁ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % P = r₁ % P)
    (hit₂ : ∀ u, accessValEnv cuts L cid t p₂ it₂ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % P = r₂ % P)
    (hchk : checkPureTidRemDisj S.ntid P a₁ a₂ r₁ r₂ = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  intro addr₁ addr₂ hev₁ hev₂
  have hv₁ : a₁.addr.evalVal (accessValEnv cuts L cid t p₁ it₁) M₀ = some (.int addr₁) := by
    unfold evalInt at hev₁
    cases hv : a₁.addr.evalVal (accessValEnv cuts L cid t p₁ it₁) M₀ with
    | none => rw [hv] at hev₁; cases hev₁
    | some v => rw [hv] at hev₁; cases v with | int z => simp at hev₁; subst hev₁; rfl | _ => cases hev₁
  have hv₂ : a₂.addr.evalVal (accessValEnv cuts L cid t p₂ it₂) M₀ = some (.int addr₂) := by
    unfold evalInt at hev₂
    cases hv : a₂.addr.evalVal (accessValEnv cuts L cid t p₂ it₂) M₀ with
    | none => rw [hv] at hev₂; cases hev₂
    | some v => rw [hv] at hev₂; cases v with | int z => simp at hev₂; subst hev₂; rfl | _ => cases hev₂
  unfold checkPureTidRemDisj at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hceq, hno⟩, hdisj⟩ | hall
  · cases hs₁ : splitOffset32 P r₁ 16 a₁.addr with
    | mk o₁ c₁ =>
      cases hs₂ : splitOffset32 P r₂ 16 a₂.addr with
      | mk o₂ c₂ =>
        rw [hs₁] at hceq hno hdisj
        rw [hs₂] at hceq hdisj
        dsimp only at hceq hno hdisj
        have hcEq : c₁ = c₂ := (symTermEq_iff _ _).mp hceq
        subst hcEq
        obtain ⟨x₁, hx₁, hm₁⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t p₁ it₁) hit₁ hs₁ hv₁
        obtain ⟨x₂, hx₂, hm₂⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t p₂ it₂) hit₂ hs₂ hv₂
        have henv : ∀ v, (∀ d, v ≠ .iter d) → v ≠ .accessPart →
            accessValEnv cuts L cid t p₁ it₁ v = accessValEnv cuts L cid t p₂ it₂ v := by
          intro v hni hnp
          cases v with
          | iter d => exact absurd rfl (hni d)
          | accessPart => exact absurd rfl hnp
          | _ => rfl
        have hxe : c₁.evalVal (accessValEnv cuts L cid t p₁ it₁) M₀ =
            c₁.evalVal (accessValEnv cuts L cid t p₂ it₂) M₀ := evalVal_noIterOrPartVar henv hno
        rw [hx₁, hx₂] at hxe
        injection hxe with hxe1; injection hxe1 with hxeq; subst hxeq
        exact disjointMod_add_cancel hm₁ hm₂ (bytesDisj32_sound hdisj)
  · have hm₁ := mem_activeTids_of_active hocc₁
    have ha₂ : pureTidAllowed a₂.guard t = true := (List.mem_filter.mp (mem_activeTids_of_active hocc₂)).2
    have h1 := List.all_eq_true.mp hall t hm₁
    simp only [ha₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    cases hp₁ : evalPureTidRemGo 64 P t r₁ a₁.addr with
    | none => rw [hp₁] at h1; cases h1
    | some z₁ =>
      cases hp₂ : evalPureTidRemGo 64 P t r₂ a₂.addr with
      | none => rw [hp₁, hp₂] at h1; cases h1
      | some z₂ =>
        rw [hp₁, hp₂] at h1
        have ez1 := evalPureTidRemGo_sound rfl hit₁ hp₁ hv₁
        have ez2 := evalPureTidRemGo_sound rfl hit₂ hp₂ hv₂
        injection ez1 with e1; injection ez2 with e2; subst e1; subst e2
        exact bytesDisj32_sound h1

/-- Helper: extract `(k, iters = [(0, k)], k < nTrips)` from `ValidIters` when `a.iters = [(0, trips)]`
and `noIterVar trips = true`. -/
private theorem validIters_depth0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {trips : SymTerm} {iters : List (Nat × Nat)}
    (hvi : DrfSummary.ValidIters env M₀ [(0, trips)] iters) (hno : noIterVar trips = true) :
    ∃ k : Nat, iters = [(0, k)] ∧ k < ((evalInt env M₀ trips).getD (0 : ℤ)).toNat := by
  have hm := hvi.1
  cases iters with
  | nil => simp at hm
  | cons p r =>
    cases r with
    | cons _ _ => simp at hm
    | nil =>
      rcases p with ⟨d, k⟩
      simp at hm; subst hm
      obtain ⟨n, hn, hklt⟩ := hvi.2 0 trips k (List.mem_cons_self ..) (List.mem_cons_self ..)
      have hn0 : evalInt env M₀ trips = some n := by
        rw [← evalInt_noIterVar M₀ [(0, k)] hno]; exact hn
      refine ⟨k, rfl, ?_⟩
      rw [hn0]; simp only [Option.getD_some]; omega

/-- Helper: `evalInt (iterListEnv env [(0, k)]) M₀ (.app2 (.zcmp .eq) (.var (.iter 0)) (.const k)) = some 1`. -/
private theorem evalInt_iter0_eq_const (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (k : Nat) :
    evalInt (iterListEnv env [(0, k)]) M₀ (.app2 (.zcmp .eq) (.var (.iter 0)) (.const (Int.ofNat k))) = some 1 := by
  simp [evalInt, SymTerm.evalVal, iterListEnv, Fn2.evalVal, Cmp.eval]

/-- Helper: `evalInt (iterListEnv env [(0, k)]) M₀ (.app2 (.zcmp .le) (.const d) (.var (.iter 0))) = some 1` for `d ≤ k`. -/
private theorem evalInt_const_le_iter0 (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {d k : Nat} (h : d ≤ k) :
    evalInt (iterListEnv env [(0, k)]) M₀ (.app2 (.zcmp .le) (.const (Int.ofNat d)) (.var (.iter 0))) = some 1 := by
  simp [evalInt, SymTerm.evalVal, iterListEnv, Fn2.evalVal, Cmp.eval, h]

/-- Helper: combine two `evalInt ... = some 1` proofs into `pbin .and`. -/
private theorem evalInt_mk_and {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M₀ a = some 1) (hb : evalInt env M₀ b = some 1) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some 1 := by
  unfold evalInt at ha hb ⊢
  cases hva : a.evalVal env M₀ with
  | none => rw [hva] at ha; cases ha
  | some va =>
    rw [hva] at ha; cases va with
    | int za =>
      simp only [Option.some.injEq] at ha; subst ha
      cases hvb : b.evalVal env M₀ with
      | none => rw [hvb] at hb; cases hb
      | some vb =>
        rw [hvb] at hb; cases vb with
        | int zb =>
          simp only [Option.some.injEq] at hb; subst hb
          simp [SymTerm.evalVal, hva, hvb, Fn2.evalVal, Fn2.isData, Fn2.eval]
        | num _ _ | pair _ _ => cases hb
    | num _ _ | pair _ _ => cases ha

/-- Same-thread 1-hop `cp.async`: top-level `cpIssue` → top-level `cpWait` strictly before `a₂`. -/
def checkCpTopWaitRule (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) : Bool :=
  a₁.engine && a₁.iters.isEmpty && (a₁.group == a₂.group) && (a₁.async || !a₂.async) &&
  match a₁.syncPath, a₂.syncPath, S.sync.groups[a₁.group]? with
  | [pIss], p₂ :: _, some grp =>
    grp.items.any fun item =>
      match item with
      | .op _ p' gIss (.cpIssue sl sl') _ =>
        p' == pIss && symTermEq sl sl' && noIterOrPartVar gIss && guardImplies a₁.guard gIss &&
        grp.items.any fun witem =>
          match witem with
          | .op _ pWt gWt (.cpWait gr) _ =>
            decide (pWt < p₂) && symTermEq gr sl && noIterOrPartVar gWt && guardImplies a₁.guard gWt
          | _ => false
      | _ => false
  | _, _, _ => false

theorem syncBefore_of_checkCpTopWaitRule {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t p₁ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (ha₁ : a₁ ∈ S.sharedAccesses)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t p₁ it₁)
    (hchk : checkCpTopWaitRule S a₁ a₂ = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t it₁ a₂ t it₂ := by
  obtain ⟨ht, grp, hg, hfind⟩ := find?_group_of_active hpart ha₁ hocc₁
  unfold checkCpTopWaitRule at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, hg] at hchk
  obtain ⟨⟨⟨⟨he₁, hitEmpty⟩, _⟩, hproxy⟩, hchk⟩ := hchk
  have hit₁ : it₁ = [] := by
    have hm := hocc₁.2.2.1.1; rw [hitEmpty] at hm; cases it₁ with | nil => rfl | cons _ _ => cases hm
  cases hsp₁ : a₁.syncPath with
  | nil => rw [hsp₁] at hchk; cases hchk
  | cons pIss r₁ =>
    cases r₁ with
    | cons _ _ => rw [hsp₁] at hchk; cases hchk
    | nil =>
      cases hsp₂ : a₂.syncPath with
      | nil => rw [hsp₁, hsp₂] at hchk; cases hchk
      | cons p2 r₂ =>
        rw [hsp₁, hsp₂] at hchk; dsimp only at hchk
        obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hchk
        cases item with
        | loop _ _ _ _ _ _ _ => cases hitemOk
        | op siteIss p' gIss opIss numIss =>
          cases opIss with
          | cpIssue sl sl' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
            obtain ⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, himpIss⟩, hwtAny⟩ := hitemOk
            subst hpEq; have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
            obtain ⟨witem, hwMem, hwOk⟩ := List.any_eq_true.mp hwtAny
            cases witem with
            | loop _ _ _ _ _ _ _ => cases hwOk
            | op _ pWt gWt opWt _ =>
              cases opWt with
              | cpWait gr =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hwOk
                obtain ⟨⟨⟨hplt, hgrEq⟩, hnoWt⟩, himpWt⟩ := hwOk
                have hgrE : gr = sl := (symTermEq_iff _ _).mp hgrEq; subst hgrE
                have ha1 : evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ a₁.guard = some 1 := by
                  unfold evalInt; rw [hocc₁.2.2.2]
                have hgIss : evalInt (cutThreadEnv cuts L cid t) M₀ gIss = some 1 := by
                  rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoIss]
                  exact evalInt_guardImplies himpIss ha1
                have hgWt : evalInt (cutThreadEnv cuts L cid t) M₀ gWt = some 1 := by
                  rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoWt]
                  exact evalInt_guardImplies himpWt ha1
                have hcpMem := evalItemsTagged_mem_top_cpIssue (t := t) hitemMem hgIss
                have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
                obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht hfind hcpMem
                have hwRaw := evalItemsTagged_mem_top_cpWait (t := t) hwMem hgWt
                obtain ⟨idxW, hidxW⟩ := numberRawActsTagged_mem_nonSym hwRaw
                have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                exact DrfSummary.syncBefore_of_tagged_one_hop
                  htidC (idx₁ := 1) rfl rfl ⟨rfl, by simp [he₁, hsp₁, hit₁]⟩
                  hcta hidxW (Or.inl ⟨0, rfl⟩)
                  ⟨rfl, rfl, by simp [ProgramPosLt, programPosCmp, hsp₂, hplt]⟩
                  (le_refl 0) hE (Or.inl rfl)
                  (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
              | _ => cases hwOk
          | _ => cases hitemOk

/-- Same-thread 1-hop `cp.async`: top-level `cpIssue` → depth-0 loop `iter = kWt` `cpWait` (with
ring-buffer disjointness for `k₂ < kWt` or `k₂ = kWt ∧ p₂ ≤ pWt`). -/
def checkCpTopToLoopRule (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) (kWt P : Nat) : Bool :=
  a₁.engine && a₁.iters.isEmpty && (a₁.group == a₂.group) && (a₁.async || !a₂.async) && decide (0 < P) &&
  match a₁.syncPath, a₂.syncPath, a₂.iters, S.sync.groups[a₁.group]? with
  | [pIss], [lp, p₂], [(0, trips₂)], some grp =>
    noIterVar trips₂ &&
    grp.items.any fun item =>
      match item with
      | .op _ p' gIss (.cpIssue sl sl') _ =>
        p' == pIss && symTermEq sl sl' && noIterOrPartVar gIss && guardImplies a₁.guard gIss && noIterVar sl &&
        grp.items.any fun litem =>
          match litem with
          | .loop 0 _ lp' lg₂ trips₂' _ body =>
            lp' == lp && symTermEq trips₂' trips₂ && noIterOrPartVar lg₂ && guardImplies a₂.guard lg₂ &&
            body.any fun witem =>
              match witem with
              | .op _ pWt gWt (.cpWait gr) _ =>
                symTermEq gr sl &&
                guardImplies (.app2 (.pbin .and) gIss (.app2 (.zcmp .eq) (.var (.iter 0)) (.const (Int.ofNat kWt)))) gWt &&
                (List.range (kWt + 1)).all fun k₂ =>
                  if decide (k₂ < kWt) || decide (p₂ ≤ pWt) then
                    checkPureTidRemDisj S.ntid P a₁ a₂ 0 (k₂ % P)
                  else true
              | _ => false
          | _ => false
      | _ => false
  | _, _, _, _ => false

theorem safe_of_checkCpTopToLoopRule {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t p₁ p₂ kWt P : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (ha₁ : a₁ ∈ S.sharedAccesses)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t p₂ it₂)
    (hchk : checkCpTopToLoopRule S a₁ a₂ kWt P = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t it₁ a₂ t it₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  obtain ⟨ht, grp, hg, hfind⟩ := find?_group_of_active hpart ha₁ hocc₁
  unfold checkCpTopToLoopRule at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq, hg] at hchk
  obtain ⟨⟨⟨⟨⟨he₁, hitEmpty⟩, _⟩, hproxy⟩, hPpos⟩, hchk⟩ := hchk
  have hit₁ : it₁ = [] := by
    have hm := hocc₁.2.2.1.1; rw [hitEmpty] at hm; cases it₁ with | nil => rfl | cons _ _ => cases hm
  cases hsp₁ : a₁.syncPath with
  | nil => rw [hsp₁] at hchk; cases hchk
  | cons pIss r₁ =>
    cases r₁ with
    | cons _ _ => rw [hsp₁] at hchk; cases hchk
    | nil =>
      cases hsp₂ : a₂.syncPath with
      | nil => rw [hsp₁, hsp₂] at hchk; cases hchk
      | cons lp r₂ =>
        cases r₂ with
        | nil => rw [hsp₁, hsp₂] at hchk; cases hchk
        | cons p2 r2' =>
          cases r2' with
          | cons _ _ => rw [hsp₁, hsp₂] at hchk; cases hchk
          | nil =>
            cases hitS₂ : a₂.iters with
            | nil => rw [hsp₁, hsp₂, hitS₂] at hchk; simp at hchk
            | cons dtr rtr =>
              cases rtr with
              | cons _ _ => rw [hsp₁, hsp₂, hitS₂] at hchk; simp at hchk
              | nil =>
                rcases dtr with ⟨d₂, trips₂⟩
                cases d₂ with
                | succ _ => rw [hsp₁, hsp₂, hitS₂] at hchk; simp at hchk
                | zero =>
                  rw [hsp₁, hsp₂, hitS₂] at hchk
                  simp only [Bool.and_eq_true] at hchk
                  obtain ⟨hnoTr₂, hissAny⟩ := hchk
                  obtain ⟨k₂, rfl, hk₂Lt⟩ := validIters_depth0 (hitS₂ ▸ hocc₂.2.2.1) hnoTr₂
                  obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
                  cases item with
                  | loop _ _ _ _ _ _ _ => cases hitemOk
                  | op siteIss p' gIss opIss numIss =>
                    cases opIss with
                    | cpIssue sl sl' =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
                      obtain ⟨⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, himpIss⟩, hnoSl⟩, hlAny⟩ := hitemOk
                      subst hpEq; have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
                      obtain ⟨litem, hlMem, hlOk⟩ := List.any_eq_true.mp hlAny
                      cases litem with
                      | op _ _ _ _ _ => cases hlOk
                      | loop dL lsite lp' lg₂ trips₂' th body =>
                        cases dL with
                        | succ _ => cases hlOk
                        | zero =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hlOk
                          obtain ⟨⟨⟨⟨hlpEq, htrEq⟩, hnoLg⟩, himpLg⟩, hwAny⟩ := hlOk
                          subst lp'; have htrE : trips₂' = trips₂ := (symTermEq_iff _ _).mp htrEq; subst trips₂'
                          obtain ⟨witem, hwMem, hwOk⟩ := List.any_eq_true.mp hwAny
                          cases witem with
                          | loop _ _ _ _ _ _ _ => cases hwOk
                          | op _ pWt gWt opWt _ =>
                            cases opWt with
                            | cpWait gr =>
                              simp only [Bool.and_eq_true] at hwOk
                              obtain ⟨⟨hgrEq, himpWt⟩, hdisjAll⟩ := hwOk
                              have hgrE : gr = sl := (symTermEq_iff _ _).mp hgrEq; subst hgrE
                              by_cases hord : kWt < k₂ ∨ (kWt = k₂ ∧ pWt < p2)
                              · left
                                have hkWtLt : kWt < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₂).getD (0 : ℤ)).toNat := by omega
                                have ha1 : evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ a₁.guard = some 1 := by
                                  unfold evalInt; rw [hocc₁.2.2.2]
                                have ha2 : evalInt (accessValEnv cuts L cid t p₂ [(0, k₂)]) M₀ a₂.guard = some 1 := by
                                  unfold evalInt; rw [hocc₂.2.2.2]
                                have hgIss : evalInt (cutThreadEnv cuts L cid t) M₀ gIss = some 1 := by
                                  rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := it₁) hnoIss]
                                  exact evalInt_guardImplies himpIss ha1
                                have hlg₂ : evalInt (cutThreadEnv cuts L cid t) M₀ lg₂ = some 1 := by
                                  rw [← evalInt_access_to_thread_noIterOrPart (p := p₂) (it := [(0, k₂)]) hnoLg]
                                  exact evalInt_guardImplies himpLg ha2
                                have hgIssIt : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀ gIss = some 1 := by
                                  rw [evalInt_noIterVar M₀ [(0, kWt)] (by
                                    have hgo : ∀ e, noIterOrPartVar e = true → noIterVar e = true := by
                                      intro e; induction e with
                                      | const _ | unknown => intro _; rfl
                                      | var v => cases v <;> intro h <;> first | rfl | cases h
                                      | app1 _ a iha => intro h; exact iha h
                                      | app2 _ a b iha ihb =>
                                        intro h; simp only [noIterOrPartVar, noIterVar, Bool.and_eq_true] at h ⊢
                                        exact ⟨iha h.1, ihb h.2⟩
                                      | app3 f a b c iha ihb ihc =>
                                        intro h; simp only [noIterOrPartVar, noIterVar, Bool.and_eq_true] at h ⊢
                                        exact ⟨⟨⟨h.1.1.1, iha h.1.1.2⟩, ihb h.1.2⟩, ihc h.2⟩
                                    exact hgo gIss hnoIss)]
                                  exact hgIss
                                have hgWt : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀ gWt = some 1 :=
                                  evalInt_guardImplies himpWt (evalInt_mk_and hgIssIt (evalInt_iter0_eq_const _ _ kWt))
                                have hcpMem := evalItemsTagged_mem_top_cpIssue (t := t) hitemMem hgIss
                                have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
                                obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht hfind hcpMem
                                have hwRaw := evalItemsTagged_mem_loop_cpWait (t := t) hlMem hwMem hlg₂ hkWtLt hgWt
                                rw [evalInt_noIterVar M₀ [(0, kWt)] hnoSl] at hwRaw
                                obtain ⟨idxW, hidxW⟩ := numberRawActsTagged_mem_nonSym hwRaw
                                have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                                have hpos₂ : ProgramPosLt [lp, pWt] [(0, kWt)] a₂.syncPath [(0, k₂)] := by
                                  rw [hsp₂]; rcases hord with hlt | ⟨rfl, hplt⟩
                                  · simp [ProgramPosLt, programPosCmp, hlt]
                                  · simp [ProgramPosLt, programPosCmp, hplt]
                                exact DrfSummary.syncBefore_of_tagged_one_hop
                                  htidC (idx₁ := 1) rfl rfl ⟨rfl, by simp [he₁, hsp₁, hit₁]⟩
                                  hcta hidxW (Or.inl ⟨0, rfl⟩) ⟨rfl, rfl, hpos₂⟩
                                  (le_refl 0) hE (Or.inl rfl)
                                  (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
                              · right
                                have hk₂Le : k₂ < kWt + 1 := by omega
                                have hcond : (decide (k₂ < kWt) || decide (p2 ≤ pWt)) = true := by
                                  simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                                have hdOk := List.all_eq_true.mp hdisjAll k₂ (List.mem_range.mpr hk₂Le)
                                simp only [hcond, ↓reduceIte] at hdOk
                                exact disj_of_checkPureTidRemDisj hocc₁ hocc₂
                                  (fun u hu => by rw [hit₁] at hu; simp [accessValEnv] at hu)
                                  (fun u hu => by simp [accessValEnv] at hu; exact ⟨k₂, hu.symm, by simp⟩)
                                  hdOk
                            | _ => cases hwOk
                    | _ => cases hitemOk

/-- Same-thread 1-hop `cp.async`: depth-0 loop `cpIssue` (iter `k₁`) → same loop `cpWait` (iter `k₁ + d`),
with synchronous program order for `k₂ < k₁` and ring-buffer disjointness for `0 ≤ k₂ - k₁ ≤ d`. -/
def checkCpSameLoopRule (S : DrfSummary) (sameIdx : Bool) (a₁ a₂ : SharedAccessSummary) (d P : Nat) : Bool :=
  a₁.engine && (sameIdx || !a₂.engine) && (a₁.group == a₂.group) && (a₁.async == a₂.async) &&
  (a₁.parts == 1) && (a₂.parts == 1) && decide (0 < P) &&
  match a₁.syncPath, a₂.syncPath, a₁.iters, a₂.iters, S.sync.groups[a₁.group]? with
  | [lp, pIss], [lp', p₂], [(0, trips)], [(0, trips')], some grp =>
    lp == lp' && symTermEq trips trips' && noIterVar trips &&
    let maxCp := inferMaxCpItems grp.items
    grp.items.any fun litem =>
      match litem with
      | .loop 0 _ lp'' lg trips'' _ body =>
        lp'' == lp && symTermEq trips'' trips && noIterOrPartVar lg && guardImplies a₁.guard lg &&
        body.any fun item =>
          match item with
          | .op _ p' gIss (.cpIssue sl sl') _ =>
            p' == pIss && symTermEq sl sl' && noPartVar gIss && guardImplies a₁.guard gIss &&
            body.any fun witem =>
              match witem with
              | .op _ pWt gWt (.cpWait gr) _ =>
                let waitOk :=
                  if d == 0 then
                    symTermEq gr sl && guardImplies gIss gWt
                  else
                    match matchCpSlotIter0 maxCp sl, matchCpSlotIter0Sub maxCp gr with
                    | some c₁, some (c₂, d') =>
                      c₁ == c₂ && d' == d && shiftIter0Safe gIss &&
                      guardImplies (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (Int.ofNat d)) (.var (.iter 0)))
                        (shiftIter0Term (-Int.ofNat d) gIss)) gWt
                    | _, _ => false
                waitOk &&
                (List.range (d + 1)).all fun delta =>
                  let coveredByProg :=
                    (delta == 0 && (sameIdx || (!a₂.engine && (decide (p₂ < pIss) || (p₂ == pIss && decide (a₂.syncOrder < a₁.syncOrder))))))
                  let coveredByWait := (delta == d && decide (pWt < p₂))
                  if coveredByProg || coveredByWait then true
                  else (List.range P).all fun r₁ =>
                    checkPureTidRemDisj S.ntid P a₁ a₂ r₁ ((r₁ + delta) % P)
              | _ => false
          | _ => false
      | _ => false
  | _, _, _, _, _ => false

theorem safe_of_checkCpSameLoopRule {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {t p₁ p₂ d P : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (hsame : i = j → a₁ = a₂)
    (ha₁ : a₁ ∈ S.sharedAccesses)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t p₂ it₂)
    (hne : (i, t, p₁, it₁) ≠ (j, t, p₂, it₂))
    (hchk : checkCpSameLoopRule S (i == j) a₁ a₂ d P = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t it₁ a₂ t it₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  obtain ⟨ht, grp, hg, hfind⟩ := find?_group_of_active hpart ha₁ hocc₁
  unfold checkCpSameLoopRule at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, hg] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨he₁, hsameOrSync⟩, hgrpEq⟩, hproxy⟩, hp₁Eq⟩, hp₂Eq⟩, hPpos⟩, hchk⟩ := hchk
  have hp10 : p₁ = 0 := by have := hocc₁.2.1; omega
  have hp20 : p₂ = 0 := by have := hocc₂.2.1; omega
  subst hp10; subst hp20
  cases hsp₁ : a₁.syncPath with
  | nil => rw [hsp₁] at hchk; cases hchk
  | cons lp r₁ =>
    cases r₁ with
    | nil => rw [hsp₁] at hchk; cases hchk
    | cons pIss r₁' =>
      cases r₁' with
      | cons _ _ => rw [hsp₁] at hchk; cases hchk
      | nil =>
        cases hsp₂ : a₂.syncPath with
        | nil => rw [hsp₁, hsp₂] at hchk; cases hchk
        | cons lp' r₂ =>
          cases r₂ with
          | nil => rw [hsp₁, hsp₂] at hchk; cases hchk
          | cons p2 r₂' =>
            cases r₂' with
            | cons _ _ => rw [hsp₁, hsp₂] at hchk; cases hchk
            | nil =>
              cases hitS₁ : a₁.iters with
              | nil => rw [hsp₁, hsp₂, hitS₁] at hchk; simp at hchk
              | cons dtr₁ rtr₁ =>
                cases rtr₁ with
                | cons _ _ => rw [hsp₁, hsp₂, hitS₁] at hchk; simp at hchk
                | nil =>
                  rcases dtr₁ with ⟨d₁, trips⟩
                  cases d₁ with
                  | succ _ => rw [hsp₁, hsp₂, hitS₁] at hchk; simp at hchk
                  | zero =>
                    cases hitS₂ : a₂.iters with
                    | nil => rw [hsp₁, hsp₂, hitS₁, hitS₂] at hchk; simp at hchk
                    | cons dtr₂ rtr₂ =>
                      cases rtr₂ with
                      | cons _ _ => rw [hsp₁, hsp₂, hitS₁, hitS₂] at hchk; simp at hchk
                      | nil =>
                        rcases dtr₂ with ⟨d₂, trips'⟩
                        cases d₂ with
                        | succ _ => rw [hsp₁, hsp₂, hitS₁, hitS₂] at hchk; simp at hchk
                        | zero =>
                          rw [hsp₁, hsp₂, hitS₁, hitS₂] at hchk
                          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                          obtain ⟨⟨⟨hlpEq, htrEq⟩, hnoTr⟩, hlAny⟩ := hchk
                          subst hlpEq; have htrE : trips = trips' := (symTermEq_iff _ _).mp htrEq; subst htrE
                          obtain ⟨k₁, rfl, hk₁Lt⟩ := validIters_depth0 (hitS₁ ▸ hocc₁.2.2.1) hnoTr
                          obtain ⟨k₂, rfl, hk₂Lt⟩ := validIters_depth0 (hitS₂ ▸ hocc₂.2.2.1) hnoTr
                          obtain ⟨litem, hlMem, hlOk⟩ := List.any_eq_true.mp hlAny
                          cases litem with
                          | op _ _ _ _ _ => cases hlOk
                          | loop dL lsite lp'' lg trips'' th body =>
                            cases dL with
                            | succ _ => cases hlOk
                            | zero =>
                              simp only [Bool.and_eq_true, beq_iff_eq] at hlOk
                              obtain ⟨⟨⟨⟨hlp2Eq, htr2Eq⟩, hnoLg⟩, himpLg⟩, hissAny⟩ := hlOk
                              subst lp''; have htr2E : trips'' = trips := (symTermEq_iff _ _).mp htr2Eq; subst trips''
                              obtain ⟨item, hissMem, hissOk⟩ := List.any_eq_true.mp hissAny
                              cases item with
                              | loop _ _ _ _ _ _ _ => cases hissOk
                              | op siteIss p' gIss opIss numIss =>
                                cases opIss with
                                | cpIssue sl sl' =>
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hissOk
                                  obtain ⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, himpIss⟩, hwAny⟩ := hissOk
                                  subst p'; have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
                                  obtain ⟨witem, hwMem, hwOk⟩ := List.any_eq_true.mp hwAny
                                  cases witem with
                                  | loop _ _ _ _ _ _ _ => cases hwOk
                                  | op _ pWt gWt opWt _ =>
                                    cases opWt with
                                    | cpWait gr =>
                                      simp only [Bool.and_eq_true] at hwOk
                                      obtain ⟨hwaitOk, hdisjAll⟩ := hwOk
                                      -- Helper: prove `SyncBefore a₁ a₂` whenever `k₁ + d < k₂ ∨ (k₁ + d = k₂ ∧ pWt < p2)`
                                      have hstepWait : ∀ (ka kb : Nat) (hka : S.ActiveSharedOcc L cid M₀ cuts a₁ t 0 [(0, ka)])
                                          (hkaLt : ka < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips).getD (0 : ℤ)).toNat)
                                          (hkbLt : kb < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips).getD (0 : ℤ)).toNat)
                                          (hord : ka + d < kb ∨ (ka + d = kb ∧ pWt < p2)),
                                          S.SyncBefore L cid M₀ cuts a₁ t [(0, ka)] a₂ t [(0, kb)] := by
                                        intro ka kb hka hkaLt hkbLt hord
                                        have ha1 : evalInt (accessValEnv cuts L cid t 0 [(0, ka)]) M₀ a₁.guard = some 1 := by
                                          unfold evalInt; rw [hka.2.2.2]
                                        have hlg : evalInt (cutThreadEnv cuts L cid t) M₀ lg = some 1 := by
                                          rw [← evalInt_access_to_thread_noIterOrPart (p := 0) (it := [(0, ka)]) hnoLg]
                                          exact evalInt_guardImplies himpLg ha1
                                        have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, ka)]) M₀ gIss = some 1 := by
                                          rw [← evalInt_accessValEnv_noPartVar (p := 0) (iters := [(0, ka)]) hnoIss]
                                          exact evalInt_guardImplies himpIss ha1
                                        have hcpMem := evalItemsTagged_mem_loop_cpIssue (t := t) hlMem hissMem hlg hkaLt hgIss
                                        have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
                                        obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht hfind hcpMem
                                        have hkdLt : ka + d < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips).getD (0 : ℤ)).toNat := by omega
                                        have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                                        have hpos₂ : ProgramPosLt [lp, pWt] [(0, ka + d)] a₂.syncPath [(0, kb)] := by
                                          rw [hsp₂]; rcases hord with hlt | ⟨heq, hplt⟩
                                          · simp [ProgramPosLt, programPosCmp, hlt]
                                          · simp [ProgramPosLt, programPosCmp, heq, hplt]
                                        by_cases hd0 : d = 0
                                        · subst hd0
                                          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hwaitOk
                                          have hgrE : gr = sl := (symTermEq_iff _ _).mp hwaitOk.1; subst hgrE
                                          have hgWt := evalInt_guardImplies hwaitOk.2 hgIss
                                          have hwRaw := evalItemsTagged_mem_loop_cpWait (t := t) hlMem hwMem hlg hkaLt hgWt
                                          obtain ⟨idxW, hidxW⟩ := numberRawActsTagged_mem_nonSym hwRaw
                                          exact DrfSummary.syncBefore_of_tagged_one_hop
                                            htidC (idx₁ := 1) rfl rfl ⟨rfl, by simp [he₁, hsp₁]⟩
                                            hcta hidxW (Or.inl ⟨0, rfl⟩) ⟨rfl, rfl, by simpa using hpos₂⟩
                                            (le_refl 0) hE (Or.inl rfl)
                                            (fun h₁ h₂ => by rw [hproxy] at h₁; simp [h₂] at h₁)
                                        · simp only [hd0, ↓reduceIte] at hwaitOk
                                          cases hm1 : matchCpSlotIter0 (inferMaxCpItems grp.items) sl with
                                          | none => rw [hm1] at hwaitOk; cases hwaitOk
                                          | some c₁ =>
                                            cases hm2 : matchCpSlotIter0Sub (inferMaxCpItems grp.items) gr with
                                            | none => rw [hm1, hm2] at hwaitOk; cases hwaitOk
                                            | some cd2 =>
                                              rcases cd2 with ⟨c₂, d'⟩
                                              rw [hm1, hm2] at hwaitOk
                                              simp only [Bool.and_eq_true, beq_iff_eq] at hwaitOk
                                              obtain ⟨⟨⟨hcEq, hdEq⟩, hsafe⟩, himpWt⟩ := hwaitOk
                                              subst hcEq; subst d'
                                              have hshift : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, ka + d)]) M₀
                                                  (shiftIter0Term (-Int.ofNat d) gIss) = some 1 := by
                                                rw [evalInt_shiftIter0Term _ _ [] (by omega) hsafe, Nat.add_sub_cancel]; exact hgIss
                                              have hgWt := evalInt_guardImplies himpWt
                                                (evalInt_mk_and (evalInt_const_le_iter0 _ _ (by omega : d ≤ ka + d)) hshift)
                                              have hwRaw := evalItemsTagged_mem_loop_cpWait (t := t) hlMem hwMem hlg hkdLt hgWt
                                              have hslVal := (evalInt_matchCpSlotIter0 (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                                                (t := t) (k := ka) (iters := []) hm1).2
                                              have hgrVal := (evalInt_matchCpSlotIter0Sub (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                                                (t := t) (k := ka + d) (iters := []) hm2 (by omega)).2.2
                                              rw [Nat.add_sub_cancel] at hgrVal
                                              rw [hgrVal, ← hslVal] at hwRaw
                                              obtain ⟨idxW, hidxW⟩ := numberRawActsTagged_mem_nonSym hwRaw
                                              exact DrfSummary.syncBefore_of_tagged_one_hop
                                                htidC (idx₁ := 1) rfl rfl ⟨rfl, by simp [he₁, hsp₁]⟩
                                                hcta hidxW (Or.inl ⟨0, rfl⟩) ⟨rfl, rfl, hpos₂⟩
                                                (le_refl 0) hE (Or.inl rfl)
                                                (fun h₁ h₂ => by rw [hproxy] at h₁; simp [h₂] at h₁)
                                      -- Helper: prove `DisjointMod` for `0 ≤ kb - ka ≤ d`
                                      have hstepDisj : ∀ (ka kb : Nat) (hka : S.ActiveSharedOcc L cid M₀ cuts a₁ t 0 [(0, ka)])
                                          (hkb : S.ActiveSharedOcc L cid M₀ cuts a₂ t 0 [(0, kb)])
                                          (hle : ka ≤ kb) (hdle : kb - ka ≤ d)
                                          (hnotProg : ¬(kb - ka = 0 ∧ (i = j ∨ (a₂.engine = false ∧ (p2 < pIss ∨ (p2 = pIss ∧ a₂.syncOrder < a₁.syncOrder))))))
                                          (hnotWait : ¬(kb - ka = d ∧ pWt < p2)),
                                          ∀ addr₁ addr₂,
                                            evalInt (accessValEnv cuts L cid t 0 [(0, ka)]) M₀ a₁.addr = some addr₁ →
                                            evalInt (accessValEnv cuts L cid t 0 [(0, kb)]) M₀ a₂.addr = some addr₂ →
                                            DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
                                        intro ka kb hka hkb hle hdle hnotProg hnotWait
                                        have hdOk := List.all_eq_true.mp hdisjAll (kb - ka) (List.mem_range.mpr (by omega))
                                        have hcovF : ¬((kb - ka = 0 ∧ (i = j ∨ a₂.engine = false ∧ (p2 < pIss ∨ p2 = pIss ∧ a₂.syncOrder < a₁.syncOrder))) ∨
                                            (kb - ka = d ∧ pWt < p2)) := by
                                          rintro (h1 | h2)
                                          · exact hnotProg h1
                                          · exact hnotWait h2
                                        simp only [hcovF, ↓reduceIte] at hdOk
                                        have hrOk := List.all_eq_true.mp hdOk (ka % P) (List.mem_range.mpr (Nat.mod_lt ka hPpos))
                                        have hmodEq : kb % P = (ka % P + (kb - ka)) % P := by
                                          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le hle]
                                        exact disj_of_checkPureTidRemDisj hka hkb
                                          (fun u hu => by simp [accessValEnv] at hu; exact ⟨ka, hu.symm, by simp⟩)
                                          (fun u hu => by simp [accessValEnv] at hu; exact ⟨kb, hu.symm, by rw [hmodEq, Nat.mod_mod]⟩)
                                          hrOk
                                      -- Main case split: `k₁ ≤ k₂` vs `k₂ < k₁`
                                      by_cases hle12 : k₁ ≤ k₂
                                      · by_cases hwait : k₁ + d < k₂ ∨ (k₁ + d = k₂ ∧ pWt < p2)
                                        · exact Or.inl (Or.inl (hstepWait k₁ k₂ hocc₁ hk₁Lt hk₂Lt hwait))
                                        · by_cases hprog0 : k₂ - k₁ = 0 ∧ (i = j ∨ (a₂.engine = false ∧ (p2 < pIss ∨ (p2 = pIss ∧ a₂.syncOrder < a₁.syncOrder))))
                                          · rcases hprog0.2 with rfl | ⟨he₂, hpo⟩
                                            · have : k₁ = k₂ := by omega
                                              subst this; exact absurd rfl hne
                                            · have : k₁ = k₂ := by omega
                                              subst this
                                              left; right
                                              refine DrfSummary.syncBefore_of_progOrder he₂ hgrpEq.symm rfl ?_
                                                (fun h₂ h₁ => by rw [hproxy] at h₁; simp [h₂] at h₁)
                                              rcases hpo with hplt | ⟨rfl, holt⟩
                                              · exact Or.inl (by simp [ProgramPosLt, programPosCmp, hsp₁, hsp₂, hplt])
                                              · exact Or.inr ⟨by simp [programPosCmp, hsp₁, hsp₂], holt⟩
                                          · exact Or.inr (hstepDisj k₁ k₂ hocc₁ hocc₂ hle12 (by omega) hprog0 (by omega))
                                      · rcases hsameOrSync with rfl | he₂
                                        · have haEq := hsame rfl; subst haEq
                                          have hp2eq : p2 = pIss := by
                                            rw [hsp₂] at hsp₁; simp only [List.cons.injEq, and_true, true_and] at hsp₁; exact hsp₁
                                          subst hp2eq
                                          -- Symmetry: swap `k₁` and `k₂` (`k₂ < k₁`)!
                                          by_cases hwait : k₂ + d < k₁ ∨ (k₂ + d = k₁ ∧ pWt < p2)
                                          · exact Or.inl (Or.inr (hstepWait k₂ k₁ hocc₂ hk₂Lt hk₁Lt hwait))
                                          · right
                                            intro addr₁ addr₂ hev₁ hev₂
                                            have hsw := hstepDisj k₂ k₁ hocc₂ hocc₁ (by omega) (by omega) (by omega) (by omega) addr₂ addr₁ hev₂ hev₁
                                            exact disjointMod_symm hsw
                                        · left; right
                                          exact DrfSummary.syncBefore_of_progOrder he₂ hgrpEq.symm rfl
                                            (Or.inl (by simp [ProgramPosLt, programPosCmp, hsp₁, hsp₂, show k₂ < k₁ by omega]))
                                            (fun h₂ h₁ => by rw [hproxy] at h₁; simp [h₂] at h₁)
                                    | _ => cases hwOk
                                | _ => cases hissOk

/-- Same-thread 1-hop `cp.async`: depth-0 loop `cpIssue` with same-iteration `d = 0` `cpWait`
strictly before a subsequent access `a₂` (`lp₁ < a₂.syncPath[0]`). -/
def checkCpLoopSelfToAfterRule (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) : Bool :=
  a₁.engine && (a₁.group == a₂.group) && (a₁.async || !a₂.async) &&
  match a₁.syncPath, a₁.iters, a₂.syncPath, S.sync.groups[a₁.group]? with
  | [lp₁, pIss], [(0, trips₁)], p₂ :: _, some grp =>
    decide (lp₁ < p₂) && noIterVar trips₁ &&
    grp.items.any fun litem =>
      match litem with
      | .loop 0 _ lp' lg₁ trips₁' _ body =>
        lp' == lp₁ && symTermEq trips₁' trips₁ && noIterOrPartVar lg₁ && guardImplies a₁.guard lg₁ &&
        body.any fun item =>
          match item with
          | .op _ p' gIss (.cpIssue sl sl') _ =>
            p' == pIss && symTermEq sl sl' && noPartVar gIss && guardImplies a₁.guard gIss &&
            body.any fun witem =>
              match witem with
              | .op _ _ gWt (.cpWait gr) _ => symTermEq gr sl && guardImplies gIss gWt
              | _ => false
          | _ => false
      | _ => false
  | _, _, _, _ => false

theorem syncBefore_of_checkCpLoopSelfToAfterRule {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t p₁ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (ha₁ : a₁ ∈ S.sharedAccesses)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t p₁ it₁)
    (hchk : checkCpLoopSelfToAfterRule S a₁ a₂ = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t it₁ a₂ t it₂ := by
  obtain ⟨ht, grp, hg, hfind⟩ := find?_group_of_active hpart ha₁ hocc₁
  unfold checkCpLoopSelfToAfterRule at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, hg] at hchk
  obtain ⟨⟨⟨he₁, _⟩, hproxy⟩, hchk⟩ := hchk
  cases hsp₁ : a₁.syncPath with
  | nil => rw [hsp₁] at hchk; cases hchk
  | cons lp₁ r₁ =>
    cases r₁ with
    | nil => rw [hsp₁] at hchk; cases hchk
    | cons pIss r₁' =>
      cases r₁' with
      | cons _ _ => rw [hsp₁] at hchk; cases hchk
      | nil =>
        cases hitS₁ : a₁.iters with
        | nil => rw [hsp₁, hitS₁] at hchk; simp at hchk
        | cons dtr rtr =>
          cases rtr with
          | cons _ _ => rw [hsp₁, hitS₁] at hchk; simp at hchk
          | nil =>
            rcases dtr with ⟨d₁, trips₁⟩
            cases d₁ with
            | succ _ => rw [hsp₁, hitS₁] at hchk; simp at hchk
            | zero =>
              cases hsp₂ : a₂.syncPath with
              | nil => rw [hsp₁, hitS₁, hsp₂] at hchk; simp at hchk
              | cons p2 r2 =>
                rw [hsp₁, hitS₁, hsp₂] at hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
                obtain ⟨⟨hplt, hnoTr₁⟩, hlAny⟩ := hchk
                obtain ⟨k₁, rfl, hk₁Lt⟩ := validIters_depth0 (hitS₁ ▸ hocc₁.2.2.1) hnoTr₁
                obtain ⟨litem, hlMem, hlOk⟩ := List.any_eq_true.mp hlAny
                cases litem with
                | op _ _ _ _ _ => cases hlOk
                | loop dL lsite lp' lg₁ trips₁' th body =>
                  cases dL with
                  | succ _ => cases hlOk
                  | zero =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hlOk
                    obtain ⟨⟨⟨⟨hlpEq, htrEq⟩, hnoLg⟩, himpLg⟩, hissAny⟩ := hlOk
                    subst hlpEq; have htrE : trips₁' = trips₁ := (symTermEq_iff _ _).mp htrEq; subst htrE
                    obtain ⟨item, hissMem, hissOk⟩ := List.any_eq_true.mp hissAny
                    cases item with
                    | loop _ _ _ _ _ _ _ => cases hissOk
                    | op siteIss p' gIss opIss numIss =>
                      cases opIss with
                      | cpIssue sl sl' =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hissOk
                        obtain ⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, himpIss⟩, hwAny⟩ := hissOk
                        subst hpEq; have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
                        obtain ⟨witem, hwMem, hwOk⟩ := List.any_eq_true.mp hwAny
                        cases witem with
                        | loop _ _ _ _ _ _ _ => cases hwOk
                        | op _ pWt gWt opWt _ =>
                          cases opWt with
                          | cpWait gr =>
                            simp only [Bool.and_eq_true] at hwOk
                            have hgrE : gr = sl := (symTermEq_iff _ _).mp hwOk.1; subst hgrE
                            have ha1 : evalInt (accessValEnv cuts L cid t p₁ [(0, k₁)]) M₀ a₁.guard = some 1 := by
                              unfold evalInt; rw [hocc₁.2.2.2]
                            have hlg₁ : evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 := by
                              rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := [(0, k₁)]) hnoLg]
                              exact evalInt_guardImplies himpLg ha1
                            have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ gIss = some 1 := by
                              rw [← evalInt_accessValEnv_noPartVar (p := p₁) (iters := [(0, k₁)]) hnoIss]
                              exact evalInt_guardImplies himpIss ha1
                            have hgWt := evalInt_guardImplies hwOk.2 hgIss
                            have hcpMem := evalItemsTagged_mem_loop_cpIssue (t := t) hlMem hissMem hlg₁ hk₁Lt hgIss
                            have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
                            obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht hfind hcpMem
                            have hwRaw := evalItemsTagged_mem_loop_cpWait (t := t) hlMem hwMem hlg₁ hk₁Lt hgWt
                            obtain ⟨idxW, hidxW⟩ := numberRawActsTagged_mem_nonSym hwRaw
                            have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                            exact DrfSummary.syncBefore_of_tagged_one_hop
                              htidC (idx₁ := 1) rfl rfl ⟨rfl, by simp [he₁, hsp₁]⟩
                              hcta hidxW (Or.inl ⟨0, rfl⟩)
                              ⟨rfl, rfl, by simp [ProgramPosLt, programPosCmp, hsp₂, hplt]⟩
                              (le_refl 0) hE (Or.inl rfl)
                              (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
                          | _ => cases hwOk
                      | _ => cases hissOk

/-- Same-thread 1-hop `cp.async` across consecutive depth-0 loops (`lp₁ < lp₂`):
for `k₁ + 1 < nTrips₁`, uses the `d = 1` `cpWait` inside `lp₁`; for `k₁ = nTrips₁ - 1` (last iter),
uses the epilogue `cpWait` at `iter = kWt` inside `lp₂` (plus ring-buffer disjointness for `k₂ ≤ kWt`). -/
def checkCpPrevLoopToNextLoopRule (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) (kWt P : Nat) : Bool :=
  a₁.engine && (a₁.group == a₂.group) && (a₁.async || !a₂.async) && decide (0 < P) &&
  match a₁.syncPath, a₁.iters, a₂.syncPath, a₂.iters, S.sync.groups[a₁.group]? with
  | [lp₁, pIss], [(0, trips₁)], [lp₂, p₂], [(0, trips₂)], some grp =>
    decide (lp₁ < lp₂) && noIterVar trips₁ && noIterVar trips₂ &&
    let maxCp := inferMaxCpItems grp.items
    let kLast : SymTerm := .app2 (.zbin .sub .int) trips₁ (.const 1)
    grp.items.any fun l1 =>
      match l1 with
      | .loop 0 _ lp₁' lg₁ trips₁' _ body₁ =>
        lp₁' == lp₁ && symTermEq trips₁' trips₁ && noIterOrPartVar lg₁ && guardImplies a₁.guard lg₁ &&
        body₁.any fun item =>
          match item with
          | .op _ p' gIss (.cpIssue sl sl') _ =>
            p' == pIss && symTermEq sl sl' && noPartVar gIss && guardImplies a₁.guard gIss &&
            shiftIter0Safe gIss &&
            match matchCpSlotIter0 maxCp sl with
            | none => false
            | some cpIdx =>
              body₁.any (fun w1 =>
                match w1 with
                | .op _ _ gWt₁ (.cpWait gr₁) _ =>
                  match matchCpSlotIter0Sub maxCp gr₁ with
                  | some (c₂, 1) =>
                    c₂ == cpIdx &&
                    guardImplies (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const 1) (.var (.iter 0)))
                      (shiftIter0Term (-1) gIss)) gWt₁
                  | _ => false
                | _ => false) &&
              grp.items.any fun l2 =>
                match l2 with
                | .loop 0 _ lp₂' lg₂ trips₂' _ body₂ =>
                  lp₂' == lp₂ && symTermEq trips₂' trips₂ && noIterOrPartVar lg₂ && guardImplies a₂.guard lg₂ &&
                  body₂.any fun w2 =>
                    match w2 with
                    | .op _ pWt₂ gWt₂ (.cpWait gr₂) _ =>
                      match matchCpSlotTerm maxCp gr₂ with
                      | some (c₃, kt) =>
                        c₃ == cpIdx && symTermEq kt kLast &&
                        guardImplies
                          (.app2 (.pbin .and)
                            (.app2 (.pbin .and) lg₁ (.app2 (.zcmp .lt) (.const 0) trips₁))
                            (.app2 (.pbin .and) (substIter0Term kLast gIss)
                              (.app2 (.zcmp .eq) (.var (.iter 0)) (.const (Int.ofNat kWt))))) gWt₂ &&
                        (List.range (kWt + 1)).all fun k₂ =>
                          if decide (k₂ < kWt) || decide (p₂ ≤ pWt₂) then
                            (List.range P).all fun r₁ =>
                              checkPureTidRemDisj S.ntid P a₁ a₂ r₁ (k₂ % P)
                          else true
                      | none => false
                    | _ => false
                | _ => false
          | _ => false
      | _ => false
  | _, _, _, _, _ => false

theorem safe_of_checkCpPrevLoopToNextLoopRule {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t p₁ p₂ kWt P : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hpart : checkGroupPartition S = true)
    (ha₁ : a₁ ∈ S.sharedAccesses)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t p₂ it₂)
    (hchk : checkCpPrevLoopToNextLoopRule S a₁ a₂ kWt P = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hN : (S.sync.syncModel L cid M₀ cuts).Enough (S.sync.syncPlan L cid M₀ cuts))
    (hG1 : (S.sync.syncModel L cid M₀ cuts).NoEarlyArrival (S.sync.syncPlan L cid M₀ cuts)) :
    S.SyncBefore L cid M₀ cuts a₁ t it₁ a₂ t it₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  obtain ⟨ht, grp, hg, hfind⟩ := find?_group_of_active hpart ha₁ hocc₁
  unfold checkCpPrevLoopToNextLoopRule at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hg] at hchk
  obtain ⟨⟨⟨⟨he₁, _⟩, hproxy⟩, hPpos⟩, hchk⟩ := hchk
  cases hsp₁ : a₁.syncPath with
  | nil => rw [hsp₁] at hchk; cases hchk
  | cons lp₁ r₁ =>
    cases r₁ with
    | nil => rw [hsp₁] at hchk; cases hchk
    | cons pIss r₁' =>
      cases r₁' with
      | cons _ _ => rw [hsp₁] at hchk; cases hchk
      | nil =>
        cases hitS₁ : a₁.iters with
        | nil => rw [hsp₁, hitS₁] at hchk; simp at hchk
        | cons dtr₁ rtr₁ =>
          cases rtr₁ with
          | cons _ _ => rw [hsp₁, hitS₁] at hchk; simp at hchk
          | nil =>
            rcases dtr₁ with ⟨d₁, trips₁⟩
            cases d₁ with
            | succ _ => rw [hsp₁, hitS₁] at hchk; simp at hchk
            | zero =>
              cases hsp₂ : a₂.syncPath with
              | nil => rw [hsp₁, hitS₁, hsp₂] at hchk; simp at hchk
              | cons lp₂ r₂ =>
                cases r₂ with
                | nil => rw [hsp₁, hitS₁, hsp₂] at hchk; simp at hchk
                | cons p2 r2' =>
                  cases r2' with
                  | cons _ _ => rw [hsp₁, hitS₁, hsp₂] at hchk; simp at hchk
                  | nil =>
                    cases hitS₂ : a₂.iters with
                    | nil => rw [hsp₁, hitS₁, hsp₂, hitS₂] at hchk; simp at hchk
                    | cons dtr₂ rtr₂ =>
                      cases rtr₂ with
                      | cons _ _ => rw [hsp₁, hitS₁, hsp₂, hitS₂] at hchk; simp at hchk
                      | nil =>
                        rcases dtr₂ with ⟨d₂, trips₂⟩
                        cases d₂ with
                        | succ _ => rw [hsp₁, hitS₁, hsp₂, hitS₂] at hchk; simp at hchk
                        | zero =>
                          rw [hsp₁, hitS₁, hsp₂, hitS₂] at hchk
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
                          obtain ⟨⟨⟨hlpLt, hnoTr₁⟩, hnoTr₂⟩, hl1Any⟩ := hchk
                          obtain ⟨k₁, rfl, hk₁Lt⟩ := validIters_depth0 (hitS₁ ▸ hocc₁.2.2.1) hnoTr₁
                          obtain ⟨k₂, rfl, hk₂Lt⟩ := validIters_depth0 (hitS₂ ▸ hocc₂.2.2.1) hnoTr₂
                          obtain ⟨l1, hl1Mem, hl1Ok⟩ := List.any_eq_true.mp hl1Any
                          cases l1 with
                          | op _ _ _ _ _ => cases hl1Ok
                          | loop dL1 lsite1 lp₁' lg₁ trips₁' th1 body₁ =>
                            cases dL1 with
                            | succ _ => cases hl1Ok
                            | zero =>
                              simp only [Bool.and_eq_true, beq_iff_eq] at hl1Ok
                              obtain ⟨⟨⟨⟨hlp1Eq, htr1Eq⟩, hnoLg1⟩, himpLg1⟩, hissAny⟩ := hl1Ok
                              subst lp₁'; have htr1E : trips₁' = trips₁ := (symTermEq_iff _ _).mp htr1Eq; subst trips₁'
                              obtain ⟨item, hissMem, hissOk⟩ := List.any_eq_true.mp hissAny
                              cases item with
                              | loop _ _ _ _ _ _ _ => cases hissOk
                              | op siteIss p' gIss opIss numIss =>
                                cases opIss with
                                | cpIssue sl sl' =>
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hissOk
                                  obtain ⟨⟨⟨⟨⟨hpEq, hslEq⟩, hnoIss⟩, himpIss⟩, hsafe⟩, hmSl⟩ := hissOk
                                  subst hpEq; have hslE : sl = sl' := (symTermEq_iff _ _).mp hslEq; subst hslE
                                  cases hcpSl : matchCpSlotIter0 (inferMaxCpItems grp.items) sl with
                                  | none => rw [hcpSl] at hmSl; cases hmSl
                                  | some cpIdx =>
                                    rw [hcpSl] at hmSl; simp only [Bool.and_eq_true] at hmSl
                                    obtain ⟨hw1Any, hl2Any⟩ := hmSl
                                    have ha1 : evalInt (accessValEnv cuts L cid t p₁ [(0, k₁)]) M₀ a₁.guard = some 1 := by
                                      unfold evalInt; rw [hocc₁.2.2.2]
                                    have hlg₁ : evalInt (cutThreadEnv cuts L cid t) M₀ lg₁ = some 1 := by
                                      rw [← evalInt_access_to_thread_noIterOrPart (p := p₁) (it := [(0, k₁)]) hnoLg1]
                                      exact evalInt_guardImplies himpLg1 ha1
                                    have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ gIss = some 1 := by
                                      rw [← evalInt_accessValEnv_noPartVar (p := p₁) (iters := [(0, k₁)]) hnoIss]
                                      exact evalInt_guardImplies himpIss ha1
                                    have hcpMem := evalItemsTagged_mem_loop_cpIssue (t := t) hl1Mem hissMem hlg₁ hk₁Lt hgIss
                                    have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
                                    obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht hfind hcpMem
                                    have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                                    have hslVal := (evalInt_matchCpSlotIter0 (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                                      (t := t) (k := k₁) (iters := []) hcpSl).2
                                    -- Case 1: `k₁ + 1 < nTrips₁` -> waited in `lp₁` at iter `k₁ + 1`
                                    by_cases hnotLast : k₁ + 1 < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₁).getD (0 : ℤ)).toNat
                                    · left
                                      obtain ⟨w1, hw1Mem, hw1Ok⟩ := List.any_eq_true.mp hw1Any
                                      cases w1 with
                                      | loop _ _ _ _ _ _ _ => cases hw1Ok
                                      | op _ pWt1 gWt₁ opW1 _ =>
                                        cases opW1 with
                                        | cpWait gr₁ =>
                                          dsimp only at hw1Ok
                                          cases hmGr1 : matchCpSlotIter0Sub (inferMaxCpItems grp.items) gr₁ with
                                          | none => rw [hmGr1] at hw1Ok; cases hw1Ok
                                          | some cd =>
                                            rcases cd with ⟨c₂, d'⟩
                                            cases d' with
                                            | zero => rw [hmGr1] at hw1Ok; cases hw1Ok
                                            | succ d'' =>
                                              cases d'' with
                                              | succ _ => rw [hmGr1] at hw1Ok; cases hw1Ok
                                              | zero =>
                                                rw [hmGr1] at hw1Ok; simp only [Bool.and_eq_true, beq_iff_eq] at hw1Ok
                                                obtain ⟨hc2Eq, himpW1⟩ := hw1Ok; subst hc2Eq
                                                have hsh : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁ + 1)]) M₀
                                                    (shiftIter0Term (-1) gIss) = some 1 := by
                                                  have := evalInt_shiftIter0Term (cutThreadEnv cuts L cid t) M₀ [] (k := k₁ + 1) (d := 1) (by omega) hsafe
                                                  rw [Nat.add_sub_cancel] at this; exact this.trans hgIss
                                                have hgW1 := evalInt_guardImplies himpW1
                                                  (evalInt_mk_and (evalInt_const_le_iter0 _ _ (by omega : 1 ≤ k₁ + 1)) hsh)
                                                have hwRaw := evalItemsTagged_mem_loop_cpWait (t := t) hl1Mem hw1Mem hlg₁ hnotLast hgW1
                                                have hgrVal := (evalInt_matchCpSlotIter0Sub (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                                                  (t := t) (k := k₁ + 1) (iters := []) hmGr1 (by omega)).2.2
                                                rw [Nat.add_sub_cancel] at hgrVal
                                                rw [hgrVal, ← hslVal] at hwRaw
                                                obtain ⟨idxW, hidxW⟩ := numberRawActsTagged_mem_nonSym hwRaw
                                                exact DrfSummary.syncBefore_of_tagged_one_hop
                                                  htidC (idx₁ := 1) rfl rfl ⟨rfl, by simp [he₁, hsp₁]⟩
                                                  hcta hidxW (Or.inl ⟨0, rfl⟩)
                                                  ⟨rfl, rfl, by simp [ProgramPosLt, programPosCmp, hsp₂, hlpLt]⟩
                                                  (le_refl 0) hE (Or.inl rfl)
                                                  (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
                                        | _ => cases hw1Ok
                                    · -- Case 2: `k₁ + 1 = nTrips₁` -> waited in `lp₂` at iter `kWt` (or disjoint for `k₂ ≤ kWt`)
                                      obtain ⟨l2, hl2Mem, hl2Ok⟩ := List.any_eq_true.mp hl2Any
                                      cases l2 with
                                      | op _ _ _ _ _ => cases hl2Ok
                                      | loop dL2 lsite2 lp₂' lg₂ trips₂' th2 body₂ =>
                                        cases dL2 with
                                        | succ _ => cases hl2Ok
                                        | zero =>
                                          simp only [Bool.and_eq_true, beq_iff_eq] at hl2Ok
                                          obtain ⟨⟨⟨⟨hlp2Eq, htr2Eq⟩, hnoLg2⟩, himpLg2⟩, hw2Any⟩ := hl2Ok
                                          subst lp₂'; have htr2E : trips₂' = trips₂ := (symTermEq_iff _ _).mp htr2Eq; subst trips₂'
                                          obtain ⟨w2, hw2Mem, hw2Ok⟩ := List.any_eq_true.mp hw2Any
                                          cases w2 with
                                          | loop _ _ _ _ _ _ _ => cases hw2Ok
                                          | op _ pWt₂ gWt₂ opW2 _ =>
                                            cases opW2 with
                                            | cpWait gr₂ =>
                                              dsimp only at hw2Ok
                                              cases hmGr2 : matchCpSlotTerm (inferMaxCpItems grp.items) gr₂ with
                                              | none => rw [hmGr2] at hw2Ok; cases hw2Ok
                                              | some ckt =>
                                                rcases ckt with ⟨c₃, kt⟩
                                                rw [hmGr2] at hw2Ok
                                                simp only [Bool.and_eq_true, beq_iff_eq] at hw2Ok
                                                obtain ⟨⟨⟨hc3Eq, hktEq⟩, himpW2⟩, hdisjAll⟩ := hw2Ok
                                                subst hc3Eq
                                                have hktE : kt = .app2 (.zbin .sub .int) trips₁ (.const 1) := (symTermEq_iff _ _).mp hktEq
                                                by_cases hord : kWt < k₂ ∨ (kWt = k₂ ∧ pWt₂ < p2)
                                                · left
                                                  have hkWtLt : kWt < ((evalInt (cutThreadEnv cuts L cid t) M₀ trips₂).getD (0 : ℤ)).toNat := by omega
                                                  have ha2 : evalInt (accessValEnv cuts L cid t p₂ [(0, k₂)]) M₀ a₂.guard = some 1 := by
                                                    unfold evalInt; rw [hocc₂.2.2.2]
                                                  have hlg₂ : evalInt (cutThreadEnv cuts L cid t) M₀ lg₂ = some 1 := by
                                                    rw [← evalInt_access_to_thread_noIterOrPart (p := p₂) (it := [(0, k₂)]) hnoLg2]
                                                    exact evalInt_guardImplies himpLg2 ha2
                                                  -- Prove `trips₁` evaluates to `(k₁ + 1 : ℤ)` and `kt` evaluates to `(k₁ : ℤ)`!
                                                  obtain ⟨nTr, hnTrEv, hk1LtN⟩ := hocc₁.2.2.1.2 0 trips₁ k₁
                                                    (by rw [hitS₁]; exact List.mem_cons_self ..) (List.mem_cons_self ..)
                                                  have hnTr0 : evalInt (cutThreadEnv cuts L cid t) M₀ trips₁ = some nTr := by
                                                    rw [← evalInt_noIterVar M₀ [(0, k₁)] hnoTr₁]; exact hnTrEv
                                                  have hnTrEq : nTr = (k₁ : ℤ) + 1 := by
                                                    rw [hnTr0] at hk₁Lt hnotLast; simp only [Option.getD_some] at hk₁Lt hnotLast; omega
                                                  have hnTrIt : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀ trips₁ = some nTr := by
                                                    rw [evalInt_noIterVar M₀ [(0, kWt)] hnoTr₁]; exact hnTr0
                                                  have hposTr : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀
                                                      (.app2 (.zcmp .lt) (.const 0) trips₁) = some 1 := by
                                                    unfold evalInt at hnTrIt ⊢
                                                    cases hv : trips₁.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀ with
                                                    | none => rw [hv] at hnTrIt; cases hnTrIt
                                                    | some v =>
                                                      rw [hv] at hnTrIt; cases v with
                                                      | int z =>
                                                        simp only [Option.some.injEq] at hnTrIt; subst z
                                                        simp [SymTerm.evalVal, hv, Fn2.evalVal, Cmp.eval, show (0 : ℤ) < nTr by omega]
                                                      | num _ _ | pair _ _ => cases hnTrIt
                                                  have hktVal : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀ kt = some (k₁ : ℤ) := by
                                                    rw [hktE]
                                                    unfold evalInt at hnTrIt ⊢
                                                    cases hv : trips₁.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀ with
                                                    | none => rw [hv] at hnTrIt; cases hnTrIt
                                                    | some v =>
                                                      rw [hv] at hnTrIt; cases v with
                                                      | int z =>
                                                        simp only [Option.some.injEq] at hnTrIt; subst z
                                                        simp only [SymTerm.evalVal, hv, Option.bind_eq_bind, Option.bind_some,
                                                          Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
                                                          Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq]
                                                        omega
                                                      | num _ _ | pair _ _ => cases hnTrIt
                                                  have hlg₁It : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀ lg₁ = some 1 := by
                                                    have hnoLg1' : noIterVar lg₁ = true := by
                                                      have hgo : ∀ e, noIterOrPartVar e = true → noIterVar e = true := by
                                                        intro e; induction e with
                                                        | const _ | unknown => intro _; rfl
                                                        | var v => cases v <;> intro h <;> first | rfl | cases h
                                                        | app1 _ a iha => intro h; exact iha h
                                                        | app2 _ a b iha ihb =>
                                                          intro h; simp only [noIterOrPartVar, noIterVar, Bool.and_eq_true] at h ⊢
                                                          exact ⟨iha h.1, ihb h.2⟩
                                                        | app3 f a b c iha ihb ihc =>
                                                          intro h; simp only [noIterOrPartVar, noIterVar, Bool.and_eq_true] at h ⊢
                                                          exact ⟨⟨⟨h.1.1.1, iha h.1.1.2⟩, ihb h.1.2⟩, ihc h.2⟩
                                                      exact hgo lg₁ hnoLg1
                                                    rw [evalInt_noIterVar M₀ [(0, kWt)] hnoLg1']; exact hlg₁
                                                  have hsubIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, kWt)]) M₀
                                                      (substIter0Term (.app2 (.zbin .sub .int) trips₁ (.const 1)) gIss) = some 1 := by
                                                    rw [← hktE, evalInt_substIter0Term _ _ [(0, kWt)] hktVal hsafe]
                                                    have hsameEnv : iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁), (0, kWt)] =
                                                        iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)] := by
                                                      funext v; cases v with | iter d => cases d <;> rfl | _ => rfl
                                                    rw [hsameEnv]; exact hgIss
                                                  have hgW2 := evalInt_guardImplies himpW2
                                                    (evalInt_mk_and (evalInt_mk_and hlg₁It hposTr)
                                                      (evalInt_mk_and hsubIss (evalInt_iter0_eq_const _ _ kWt)))
                                                  have hwRaw := evalItemsTagged_mem_loop_cpWait (t := t) hl2Mem hw2Mem hlg₂ hkWtLt hgW2
                                                  have hgr2Val := (evalInt_matchCpSlotTerm (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀)
                                                    (t := t) (iters := [(0, kWt)]) hmGr2 hktVal).2
                                                  rw [hgr2Val, ← hslVal] at hwRaw
                                                  obtain ⟨idxW, hidxW⟩ := numberRawActsTagged_mem_nonSym hwRaw
                                                  have hpos₂ : ProgramPosLt [lp₂, pWt₂] [(0, kWt)] a₂.syncPath [(0, k₂)] := by
                                                    rw [hsp₂]; rcases hord with hlt | ⟨rfl, hplt⟩
                                                    · simp [ProgramPosLt, programPosCmp, hlt]
                                                    · simp [ProgramPosLt, programPosCmp, hplt]
                                                  exact DrfSummary.syncBefore_of_tagged_one_hop
                                                    htidC (idx₁ := 1) rfl rfl ⟨rfl, by simp [he₁, hsp₁]⟩
                                                    hcta hidxW (Or.inl ⟨0, rfl⟩) ⟨rfl, rfl, hpos₂⟩
                                                    (le_refl 0) hE (Or.inl rfl)
                                                    (fun h₁ h₂ => by simp [h₁, h₂] at hproxy)
                                                · right
                                                  have hk₂Le : k₂ < kWt + 1 := by omega
                                                  have hcond : (decide (k₂ < kWt) || decide (p2 ≤ pWt₂)) = true := by
                                                    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                                                  have hdOk := List.all_eq_true.mp hdisjAll k₂ (List.mem_range.mpr hk₂Le)
                                                  simp only [hcond, ↓reduceIte] at hdOk
                                                  have hr1Ok := List.all_eq_true.mp hdOk (k₁ % P) (List.mem_range.mpr (Nat.mod_lt k₁ hPpos))
                                                  exact disj_of_checkPureTidRemDisj hocc₁ hocc₂
                                                    (fun u hu => by simp [accessValEnv] at hu; exact ⟨k₁, hu.symm, by simp⟩)
                                                    (fun u hu => by simp [accessValEnv] at hu; exact ⟨k₂, hu.symm, by simp⟩)
                                                    hr1Ok
                                            | _ => cases hw2Ok
                                | _ => cases hissOk

/-! ### 4C. Cached Precomputation, `O(n log n)` Sweep Disjointness, and Master Theorem -/

/-- Cached top-level `bar.sync 0` rule taking precomputed per-group skeletons. -/
def checkTopBar0RuleWithSkels (skels : List (Option (List (Nat × SymTerm))))
    (a₁ a₂ : SharedAccessSummary) (barIdx : Nat) : Bool :=
  !a₁.engine && (a₁.async || !a₂.async) &&
  match skels[a₁.group]?, skels[a₂.group]? with
  | some (some sk₁), some (some sk₂) =>
    match sk₁[barIdx]?, sk₂[barIdx]? with
    | some (bp₁, gb₁), some (bp₂, gb₂) =>
      symTermEq gb₁ gb₂ &&
      isUniformTerm gb₁ &&
      guardPrefixEq barIdx sk₁ sk₂ &&
      (guardImplies a₁.guard gb₁ || guardImplies a₂.guard gb₁) &&
      checkSyncPathLeBar a₁.syncPath bp₁ &&
      checkBarLtSyncPath bp₂ a₂.syncPath
    | _, _ => false
  | _, _ => false

private theorem checkTopBar0RuleWithSkels_eq (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) (barIdx : Nat) :
    checkTopBar0RuleWithSkels (S.sync.groups.map (fun g => topBar0SkelPlaced S.sync.ntid g.items)) a₁ a₂ barIdx =
      checkTopBar0Rule S a₁ a₂ barIdx := by
  unfold checkTopBar0RuleWithSkels checkTopBar0Rule
  simp only [List.getElem?_map]
  cases S.sync.groups[a₁.group]? with
  | none => simp only [Option.map_none]
  | some g₁ =>
    cases S.sync.groups[a₂.group]? with
    | none => simp only [Option.map_some, Option.map_none]; cases topBar0SkelPlaced S.sync.ntid g₁.items <;> rfl
    | some g₂ =>
      simp only [Option.map_some]
      cases topBar0SkelPlaced S.sync.ntid g₁.items <;> cases topBar0SkelPlaced S.sync.ntid g₂.items <;> rfl

/-- Cached 2-hop `cp.async` → `bar.sync 0` rule taking precomputed per-group skeletons. -/
def checkCpTopBar0RuleWithSkels (skels : List (Option (List (Nat × SymTerm))))
    (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) (barIdx : Nat) : Bool :=
  a₁.engine && a₁.iters.isEmpty && (a₁.async || !a₂.async) &&
  match a₁.syncPath, S.sync.groups[a₁.group]?, skels[a₁.group]?, skels[a₂.group]? with
  | [pIss], some grp₁, some (some sk₁), some (some sk₂) =>
    match sk₁[barIdx]?, sk₂[barIdx]? with
    | some (_, gb₁), some (bp₂, gb₂) =>
      symTermEq gb₁ gb₂ &&
      isUniformTerm gb₁ &&
      guardPrefixEq barIdx sk₁ sk₂ &&
      (guardImplies a₁.guard gb₁ || guardImplies a₂.guard gb₁) &&
      checkBarLtSyncPath bp₂ a₂.syncPath &&
      grp₁.items.any (fun item =>
        match item with
        | .op _ p' gIss (.cpIssue sl sl') _ =>
          p' == pIss && symTermEq sl sl' && noIterOrPartVar gIss && guardImplies a₁.guard gIss &&
          grp₁.items.any (fun witem =>
            match witem with
            | .op _ pWt gWt (.cpWait gr) _ =>
              symTermEq gr sl && noIterOrPartVar gWt && guardImplies a₁.guard gWt &&
              hasTopCpWaitBeforeBar0 pWt gWt sl barIdx grp₁.items
            | _ => false)
        | _ => false)
    | _, _ => false
  | _, _, _, _ => false

private theorem checkCpTopBar0RuleWithSkels_eq (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) (barIdx : Nat) :
    checkCpTopBar0RuleWithSkels (S.sync.groups.map (fun g => topBar0SkelPlaced S.sync.ntid g.items)) S a₁ a₂ barIdx =
      checkCpTopBar0Rule S a₁ a₂ barIdx := by
  unfold checkCpTopBar0RuleWithSkels checkCpTopBar0Rule
  simp only [List.getElem?_map]
  cases a₁.syncPath with
  | nil => rfl
  | cons p r =>
    cases r with
    | cons _ _ => rfl
    | nil =>
      cases S.sync.groups[a₁.group]? with
      | none => rfl
      | some g₁ =>
        cases S.sync.groups[a₂.group]? with
        | none => simp only [Option.map_some, Option.map_none]; cases topBar0SkelPlaced S.sync.ntid g₁.items <;> rfl
        | some g₂ =>
          simp only [Option.map_some]
          cases topBar0SkelPlaced S.sync.ntid g₁.items <;> cases topBar0SkelPlaced S.sync.ntid g₂.items <;> rfl

/-- Per-access address interval computed once and shared across all `.intervalDisj` pair checks. -/
def accessInterval (S : DrfSummary) (a : SharedAccessSummary) : Option (ℤ × ℤ) :=
  let b := buildAccessBounds S.ntid S.sync.cutFacts a
  evalIntervalGo 64 S.ntid b (guardConjuncts a.guard) a.addr

def checkIntervalDisjCached (iv₁ iv₂ : Option (ℤ × ℤ)) (bytes₁ bytes₂ : Nat) : Bool :=
  match iv₁, iv₂ with
  | some (lo₁, hi₁), some (lo₂, hi₂) =>
    decide (0 ≤ lo₁) && decide (0 < bytes₁) && decide (hi₁ + (bytes₁ : ℤ) - 1 < 4294967296) &&
    decide (0 ≤ lo₂) && decide (0 < bytes₂) && decide (hi₂ + (bytes₂ : ℤ) - 1 < 4294967296) &&
    (decide (hi₁ + (bytes₁ : ℤ) - 1 < lo₂) || decide (hi₂ + (bytes₂ : ℤ) - 1 < lo₁))
  | _, _ => false

theorem checkIntervalDisjCached_eq (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) :
    checkIntervalDisjCached (accessInterval S a₁) (accessInterval S a₂) a₁.bytes a₂.bytes =
      checkIntervalDisjRule S a₁ a₂ := rfl

/-- Evaluate a pure per-thread function across all active threads (no monad overhead in `decide`). -/
def evalTidList (f : Nat → Option ℤ) : List Nat → Option (List (Nat × ℤ))
  | [] => some []
  | t :: ts =>
    match f t, evalTidList f ts with
    | some z, some rest => some ((t, z) :: rest)
    | _, _ => none

private theorem evalTidList_mem {f : Nat → Option ℤ} :
    ∀ {ts : List Nat} {vs : List (Nat × ℤ)},
      evalTidList f ts = some vs → ∀ t ∈ ts, ∃ z, f t = some z ∧ (t, z) ∈ vs
  | [], _, _, t, hm => by cases hm
  | t₀ :: ts, vs, h, t, hm => by
    simp only [evalTidList] at h
    cases hf : f t₀ with
    | none => rw [hf] at h; cases h
    | some z₀ =>
      cases hr : evalTidList f ts with
      | none => rw [hf, hr] at h; cases h
      | some rest =>
        rw [hf, hr] at h; injection h with hvs; subst hvs
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact ⟨z₀, hf, List.mem_cons_self ..⟩
        · obtain ⟨z, hfz, hzv⟩ := evalTidList_mem hr t hmem
          exact ⟨z, hfz, List.mem_cons_of_mem _ hzv⟩

/-- Unified pure address evaluator for `parts = 1` (fast `evalPureTidGo`) and `parts > 1`
(`evalPureTidPartGo` with injective flat key `t * parts + p`). -/
def evalPureAcc (ntid : Nat) (a : SharedAccessSummary) (core : SymTerm) : Option (List (Nat × ℤ)) :=
  if a.parts == 1 then
    evalTidList (evalPureTidGo 64 · core) (activeTids ntid a.guard)
  else
    evalTidPartList (evalPureTidPartGo 64 · · core) a.parts (activeTids ntid a.guard)

private theorem evalPureAcc_mem {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a : SharedAccessSummary} {t p : Nat} {it : List (Nat × Nat)} {core : SymTerm} {vs : List (Nat × ℤ)}
    (hocc : S.ActiveSharedOcc L cid M₀ cuts a t p it)
    (hev : evalPureAcc S.ntid a core = some vs) :
    ∃ z, evalInt (accessValEnv cuts L cid t p it) M₀ core = some z ∧ (t * a.parts + p, z) ∈ vs := by
  unfold evalPureAcc at hev
  by_cases hp1 : (a.parts == 1) = true
  · simp only [hp1, ↓reduceIte] at hev
    have hpeq : a.parts = 1 := beq_iff_eq.mp hp1
    have hp0 : p = 0 := by have := hocc.2.1; omega
    obtain ⟨z, hfz, hm⟩ := evalTidList_mem hev t (mem_activeTids_of_active hocc)
    have hkey : t * a.parts + p = t := by rw [hpeq, hp0]; omega
    exact ⟨z, evalPureTidGo_sound (env := accessValEnv cuts L cid t p it) (M₀ := M₀) rfl hfz, by rwa [hkey]⟩
  · have hpf : (a.parts == 1) = false := Bool.eq_false_iff.mpr hp1
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hev
    obtain ⟨z, hfz, hm⟩ := evalTidPartList_mem hev t (mem_activeTids_of_active hocc) p hocc.2.1
    exact ⟨z, evalPureTidPartGo_sound (env := accessValEnv cuts L cid t p it) (M₀ := M₀) rfl rfl hfz, hm⟩

/-- Single-pass `O(n)` sweep verifying that every `side = false` interval `(lo₁, hi₁)` and every
`side = true` interval `(lo₂, hi₂)` (with `tid₁ ≠ tid₂` when `diffOnly = true`) are strictly separated
(`hi₁ < lo₂ ∨ hi₂ < lo₁`). Sound for ANY permutation of the entries (sorting via `mergeSort` is purely
a heuristic ordering; soundness relies only on `List.mem_mergeSort`). -/
def sweepUpdate (st : ℤ × Nat × ℤ) (tid : Nat) (hi : ℤ) : ℤ × Nat × ℤ :=
  let (m1, mt, m2) := st
  if tid == mt then (max m1 hi, mt, m2)
  else if m1 ≤ hi then (hi, tid, m1)
  else (m1, mt, max m2 hi)

def sweepStep (diffOnly : Bool) :
    ℤ × Nat × ℤ → ℤ × Nat × ℤ → List (Bool × Nat × ℤ × ℤ) → Bool
  | _, _, [] => true
  | f, t, (side, tid, lo, hi) :: rest =>
    if !side then
      let opp := if diffOnly && tid == t.2.1 then t.2.2 else t.1
      decide (opp < lo) && sweepStep diffOnly (sweepUpdate f tid hi) t rest
    else
      let opp := if diffOnly && tid == f.2.1 then f.2.2 else f.1
      decide (opp < lo) && sweepStep diffOnly f (sweepUpdate t tid hi) rest

private def SweepSeenInv (st : ℤ × Nat × ℤ) (seen : List (Nat × ℤ)) : Prop :=
  ∀ tid hi, (tid, hi) ∈ seen → hi ≤ st.1 ∧ (tid ≠ st.2.1 → hi ≤ st.2.2)

private theorem sweepUpdate_inv {st : ℤ × Nat × ℤ} {seen : List (Nat × ℤ)} {tid : Nat} {hi : ℤ}
    (hinv : SweepSeenInv st seen) :
    SweepSeenInv (sweepUpdate st tid hi) ((tid, hi) :: seen) := by
  rcases st with ⟨m1, mt, m2⟩
  intro t' h' hm
  unfold sweepUpdate; dsimp only
  rcases List.mem_cons.mp hm with heq | hmem
  · injection heq with ht hh; subst ht; subst hh
    split_ifs with h1 h2
    · have htq : t' = mt := beq_iff_eq.mp h1
      exact ⟨le_max_right _ _, fun hne => absurd htq hne⟩
    · exact ⟨le_refl _, fun hne => absurd rfl hne⟩
    · have hne : t' ≠ mt := fun he => by simp [he] at h1
      exact ⟨by omega, fun _ => le_max_right _ _⟩
  · obtain ⟨h1', h2'⟩ := hinv t' h' hmem
    split_ifs with h1 h2
    · exact ⟨le_trans h1' (le_max_left _ _), fun hne => h2' hne⟩
    · exact ⟨le_trans h1' h2, fun _ => h1'⟩
    · exact ⟨h1', fun hne => le_trans (h2' hne) (le_max_left _ _)⟩

private theorem sweepStep_sound {diffOnly : Bool} :
    ∀ (xs : List (Bool × Nat × ℤ × ℤ)) (f t : ℤ × Nat × ℤ) (seenF seenT : List (Nat × ℤ)),
      SweepSeenInv f seenF →
      SweepSeenInv t seenT →
      sweepStep diffOnly f t xs = true →
      (∀ tf hif, (tf, hif) ∈ seenF → ∀ tt lot hit, (true, tt, lot, hit) ∈ xs → (diffOnly = true → tf ≠ tt) → hif < lot) ∧
      (∀ tt hit, (tt, hit) ∈ seenT → ∀ tf lof hif, (false, tf, lof, hif) ∈ xs → (diffOnly = true → tf ≠ tt) → hit < lof) ∧
      (∀ tf lof hif tt lot hit, (false, tf, lof, hif) ∈ xs → (true, tt, lot, hit) ∈ xs →
        (diffOnly = true → tf ≠ tt) → hif < lot ∨ hit < lof)
  | [], _, _, _, _, _, _, _ =>
    ⟨(fun _ _ _ _ _ _ h => by cases h),
     (fun _ _ _ _ _ _ h => by cases h),
     (fun _ _ _ _ _ _ h => by cases h)⟩
  | (side, tid, lo, hi) :: rest, f, t, seenF, seenT, hinvF, hinvT, hstep => by
    cases side with
    | false =>
      simp only [sweepStep, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
      obtain ⟨hlof, hrest⟩ := hstep
      have hinvF' := sweepUpdate_inv (tid := tid) (hi := hi) hinvF
      obtain ⟨h1, h2, h3⟩ := sweepStep_sound rest (sweepUpdate f tid hi) t ((tid, hi) :: seenF) seenT hinvF' hinvT hrest
      have hcur : ∀ tt hit, (tt, hit) ∈ seenT → (diffOnly = true → tid ≠ tt) → hit < lo := by
        intro tt hit hm hne
        obtain ⟨hm1, hm2⟩ := hinvT tt hit hm
        split_ifs at hlof with hdt
        · simp only [Bool.and_eq_true, beq_iff_eq] at hdt
          have hne' : tt ≠ t.2.1 := fun he => hne hdt.1 (by rw [hdt.2, he])
          exact lt_of_le_of_lt (hm2 hne') hlof
        · exact lt_of_le_of_lt hm1 hlof
      refine ⟨?_, ?_, ?_⟩
      · intro tf hif hmf tt lot hit hmt hne
        rcases List.mem_cons.mp hmt with heq | hm'
        · cases heq
        · exact h1 tf hif (List.mem_cons_of_mem _ hmf) tt lot hit hm' hne
      · intro tt hit hmt tf lof hif hmf hne
        rcases List.mem_cons.mp hmf with heq | hm'
        · injection heq with _ h1'; injection h1' with h2' h3'; injection h3' with h4' h5'
          subst h2'; subst h4'; subst h5'
          exact hcur tt hit hmt hne
        · exact h2 tt hit hmt tf lof hif hm' hne
      · intro tf lof hif tt lot hit hmf hmt hne
        rcases List.mem_cons.mp hmt with heq | hmT
        · cases heq
        · rcases List.mem_cons.mp hmf with heqF | hmF
          · injection heqF with _ h1'; injection h1' with h2' h3'; injection h3' with h4' h5'
            subst h2'; subst h4'; subst h5'
            exact Or.inl (h1 tf hif (List.mem_cons_self ..) tt lot hit hmT hne)
          · exact h3 tf lof hif tt lot hit hmF hmT hne
    | true =>
      simp only [sweepStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
      obtain ⟨hlot, hrest⟩ := hstep
      have hinvT' := sweepUpdate_inv (tid := tid) (hi := hi) hinvT
      obtain ⟨h1, h2, h3⟩ := sweepStep_sound rest f (sweepUpdate t tid hi) seenF ((tid, hi) :: seenT) hinvF hinvT' hrest
      have hcur : ∀ tf hif, (tf, hif) ∈ seenF → (diffOnly = true → tf ≠ tid) → hif < lo := by
        intro tf hif hm hne
        obtain ⟨hm1, hm2⟩ := hinvF tf hif hm
        split_ifs at hlot with hdt
        · simp only [Bool.and_eq_true, beq_iff_eq] at hdt
          have hne' : tf ≠ f.2.1 := fun he => hne hdt.1 (by rw [he, hdt.2])
          exact lt_of_le_of_lt (hm2 hne') hlot
        · exact lt_of_le_of_lt hm1 hlot
      refine ⟨?_, ?_, ?_⟩
      · intro tf hif hmf tt lot hit hmt hne
        rcases List.mem_cons.mp hmt with heq | hm'
        · injection heq with _ h1'; injection h1' with h2' h3'; injection h3' with h4' h5'
          subst h2'; subst h4'; subst h5'
          exact hcur tf hif hmf hne
        · exact h1 tf hif hmf tt lot hit hm' hne
      · intro tt hit hmt tf lof hif hmf hne
        rcases List.mem_cons.mp hmf with heq | hm'
        · cases heq
        · exact h2 tt hit (List.mem_cons_of_mem _ hmt) tf lof hif hm' hne
      · intro tf lof hif tt lot hit hmf hmt hne
        rcases List.mem_cons.mp hmf with heq | hmF
        · cases heq
        · rcases List.mem_cons.mp hmt with heqT | hmT
          · injection heqT with _ h1'; injection h1' with h2' h3'; injection h3' with h4' h5'
            subst h2'; subst h4'; subst h5'
            exact Or.inr (h2 tt hit (List.mem_cons_self ..) tf lof hif hmF hne)
          · exact h3 tf lof hif tt lot hit hmF hmT hne

/-- Pure structurally-recursive bottom-up merge sort (100% kernel-reducible in `decide`,
no `WellFounded.fix`). Soundness uses only element preservation `mem_msort`. -/
def mergeByFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeByFuel le fuel xs (y :: ys)
    else y :: mergeByFuel le fuel (x :: xs) ys

def mergePairs {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | a :: b :: rest => mergeByFuel le (a.length + b.length) a b :: mergePairs le rest
  | xs => xs

def mergeAllGo {α : Type} (le : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [a] => a
  | 0, xss => xss.flatten
  | fuel + 1, xss => mergeAllGo le fuel (mergePairs le xss)

def msort {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  mergeAllGo le 16 (xs.map fun x => [x])

private theorem mem_mergeByFuel {α : Type} {le : α → α → Bool} {a : α} :
    ∀ {fuel : Nat} {xs ys : List α}, a ∈ xs ∨ a ∈ ys → a ∈ mergeByFuel le fuel xs ys
  | 0, xs, ys, h => List.mem_append.mpr h
  | _ + 1, [], ys, h => h.resolve_left (by simp)
  | _ + 1, x :: xs, [], h => h.resolve_right (by simp)
  | fuel + 1, x :: xs, y :: ys, h => by
    unfold mergeByFuel
    split_ifs with hle
    · rcases h with hx | hy
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_mergeByFuel (Or.inl hx'))
      · exact List.mem_cons_of_mem _ (mem_mergeByFuel (Or.inr hy))
    · rcases h with hx | hy
      · exact List.mem_cons_of_mem _ (mem_mergeByFuel (Or.inl hx))
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_mergeByFuel (Or.inr hy'))

private theorem mem_mergePairs {α : Type} {le : α → α → Bool} {a : α} :
    ∀ {xss : List (List α)}, (∃ l ∈ xss, a ∈ l) → ∃ l ∈ mergePairs le xss, a ∈ l
  | [], ⟨_, hm, _⟩ => by cases hm
  | [x], h => h
  | x :: y :: rest, ⟨l, hl, ha⟩ => by
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact ⟨mergeByFuel le (l.length + y.length) l y, List.mem_cons_self .., mem_mergeByFuel (Or.inl ha)⟩
    · rcases List.mem_cons.mp hl' with rfl | hl''
      · exact ⟨mergeByFuel le (x.length + l.length) x l, List.mem_cons_self .., mem_mergeByFuel (Or.inr ha)⟩
      · obtain ⟨l', hl'm, hal'⟩ := mem_mergePairs ⟨l, hl'', ha⟩
        exact ⟨l', List.mem_cons_of_mem _ hl'm, hal'⟩

private theorem mem_mergeAllGo {α : Type} {le : α → α → Bool} {a : α} :
    ∀ {fuel : Nat} {xss : List (List α)}, (∃ l ∈ xss, a ∈ l) → a ∈ mergeAllGo le fuel xss
  | _, [], ⟨_, hm, _⟩ => by cases hm
  | _, [x], ⟨l, hl, ha⟩ => by
    simp only [List.mem_singleton] at hl; subst hl; simp only [mergeAllGo]; exact ha
  | 0, x :: y :: rest, ⟨l, hl, ha⟩ => by
    simp only [mergeAllGo]; exact List.mem_flatten.mpr ⟨l, hl, ha⟩
  | fuel + 1, x :: y :: rest, h => by
    simp only [mergeAllGo]
    exact mem_mergeAllGo (mem_mergePairs h)

private theorem mem_msort {α : Type} {le : α → α → Bool} {a : α} {xs : List α}
    (h : a ∈ xs) : a ∈ msort le xs :=
  mem_mergeAllGo ⟨[a], List.mem_map.mpr ⟨a, h, rfl⟩, List.mem_singleton.mpr rfl⟩

/-- Check whether an interval-entry list is already sorted by `lo` (linear `O(n)`). -/
def isSortedByLo : List (Bool × Nat × ℤ × ℤ) → Bool
  | [] | [_] => true
  | x :: y :: rest => decide (x.2.2.1 ≤ y.2.2.1) && isSortedByLo (y :: rest)

/-- `O(n log n)` modular byte-interval disjointness check using `sweepStep` + structural `msort`
(with `O(n)` fast-path merge when both input lists are already sorted by `lo`). -/
def sweepDisjMod (m : Nat) (diffOnly : Bool) (b₁ b₂ : Nat) (vs₁ vs₂ : List (Nat × ℤ)) : Bool :=
  decide (0 < m) && decide (4294967296 % m = 0) &&
  decide (0 < b₁) && decide (0 < b₂) &&
  vs₁.all (fun p => decide (p.2 % (m : ℤ) + (b₁ : ℤ) ≤ (m : ℤ))) &&
  vs₂.all (fun p => decide (p.2 % (m : ℤ) + (b₂ : ℤ) ≤ (m : ℤ))) &&
  let e₁ := vs₁.map fun p => (false, p.1, p.2 % (m : ℤ), p.2 % (m : ℤ) + (b₁ : ℤ) - 1)
  let e₂ := vs₂.map fun p => (true, p.1, p.2 % (m : ℤ), p.2 % (m : ℤ) + (b₂ : ℤ) - 1)
  let le := fun (x y : Bool × Nat × ℤ × ℤ) => decide (x.2.2.1 ≤ y.2.2.1)
  let sorted :=
    if isSortedByLo e₁ && isSortedByLo e₂ then
      mergeByFuel le (e₁.length + e₂.length) e₁ e₂
    else
      msort le (e₁ ++ e₂)
  sweepStep diffOnly (-1, 0, -1) (-1, 0, -1) sorted

private theorem sweepDisjMod_sound {m : Nat} {diffOnly : Bool} {b₁ b₂ : Nat}
    {vs₁ vs₂ : List (Nat × ℤ)}
    (h : sweepDisjMod m diffOnly b₁ b₂ vs₁ vs₂ = true) :
    ∀ t₁ r₁ t₂ r₂, (t₁, r₁) ∈ vs₁ → (t₂, r₂) ∈ vs₂ →
      (diffOnly = true → t₁ ≠ t₂) →
      ∀ a b : ℤ, a % (m : ℤ) = r₁ % (m : ℤ) → b % (m : ℤ) = r₂ % (m : ℤ) →
      DisjointMod 4294967296 a b₁ b b₂ := by
  unfold sweepDisjMod at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hdvd⟩, hb₁⟩, hb₂⟩, hall₁⟩, hall₂⟩, hsw⟩ := h
  have hdvdZ : (m : ℤ) ∣ (4294967296 : ℤ) := by
    have : m ∣ 4294967296 := Nat.dvd_of_mod_eq_zero hdvd
    exact_mod_cast this
  have hinv0 : SweepSeenInv (-1, 0, -1) [] := fun _ _ hm => by cases hm
  set e₁ := vs₁.map fun p => (false, p.1, p.2 % (m : ℤ), p.2 % (m : ℤ) + (b₁ : ℤ) - 1)
  set e₂ := vs₂.map fun p => (true, p.1, p.2 % (m : ℤ), p.2 % (m : ℤ) + (b₂ : ℤ) - 1)
  set le := fun (x y : Bool × Nat × ℤ × ℤ) => decide (x.2.2.1 ≤ y.2.2.1)
  have h3 := (sweepStep_sound _ (-1, 0, -1) (-1, 0, -1) [] [] hinv0 hinv0 hsw).2.2
  intro t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b ha hb
  have hta : a % (m : ℤ) + (b₁ : ℤ) ≤ (m : ℤ) := by
    rw [ha]; exact decide_eq_true_eq.mp (List.all_eq_true.mp hall₁ (t₁, r₁) hm₁)
  have htb : b % (m : ℤ) + (b₂ : ℤ) ≤ (m : ℤ) := by
    rw [hb]; exact decide_eq_true_eq.mp (List.all_eq_true.mp hall₂ (t₂, r₂) hm₂)
  have he₁ : (false, t₁, r₁ % (m : ℤ), r₁ % (m : ℤ) + (b₁ : ℤ) - 1) ∈ e₁ :=
    List.mem_map.mpr ⟨(t₁, r₁), hm₁, rfl⟩
  have he₂ : (true, t₂, r₂ % (m : ℤ), r₂ % (m : ℤ) + (b₂ : ℤ) - 1) ∈ e₂ :=
    List.mem_map.mpr ⟨(t₂, r₂), hm₂, rfl⟩
  have hmem₁ : (false, t₁, r₁ % (m : ℤ), r₁ % (m : ℤ) + (b₁ : ℤ) - 1) ∈
      (if isSortedByLo e₁ && isSortedByLo e₂ then mergeByFuel le (e₁.length + e₂.length) e₁ e₂
       else msort le (e₁ ++ e₂)) := by
    split_ifs
    · exact mem_mergeByFuel (Or.inl he₁)
    · exact mem_msort (List.mem_append_left _ he₁)
  have hmem₂ : (true, t₂, r₂ % (m : ℤ), r₂ % (m : ℤ) + (b₂ : ℤ) - 1) ∈
      (if isSortedByLo e₁ && isSortedByLo e₂ then mergeByFuel le (e₁.length + e₂.length) e₁ e₂
       else msort le (e₁ ++ e₂)) := by
    split_ifs
    · exact mem_mergeByFuel (Or.inr he₂)
    · exact mem_msort (List.mem_append_right _ he₂)
  simp only [Bool.and_eq_true] at hmem₁ hmem₂
  have hsep := h3 t₁ (r₁ % (m : ℤ)) (r₁ % (m : ℤ) + (b₁ : ℤ) - 1)
    t₂ (r₂ % (m : ℤ)) (r₂ % (m : ℤ) + (b₂ : ℤ) - 1) hmem₁ hmem₂ hne
  exact disjointMod_of_spanLowRange (m := (m : ℤ)) (by omega) hdvdZ (by omega)
    (by omega) (by omega) hta htb (by rw [ha, hb]; omega)

/-- Cached pure-`tid` byte disjointness check (uses `O(n log n)` sweep, with quadratic fallback for wraparound). -/
def checkPureTidCached (diffOnly : Bool) (vs₁? vs₂? : Option (List (Nat × ℤ))) (b₁ b₂ : Nat) : Bool :=
  match vs₁?, vs₂? with
  | some vs₁, some vs₂ =>
    sweepDisjMod 4294967296 diffOnly b₁ b₂ vs₁ vs₂ ||
    vs₁.all fun p₁ => vs₂.all fun p₂ =>
      if diffOnly && p₁.1 == p₂.1 then true else bytesDisj32 p₁.2 b₁ p₂.2 b₂
  | _, _ => false

private theorem disj_of_checkPureTidCached {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)} {diffOnly : Bool}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hne : diffOnly = true → t₁ ≠ t₂)
    (hchk : checkPureTidCached diffOnly
      (evalTidList (evalPureTidGo 64 · a₁.addr) (activeTids S.ntid a₁.guard))
      (evalTidList (evalPureTidGo 64 · a₂.addr) (activeTids S.ntid a₂.guard))
      a₁.bytes a₂.bytes = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  unfold checkPureTidCached at hchk
  cases hv₁ : evalTidList (evalPureTidGo 64 · a₁.addr) (activeTids S.ntid a₁.guard) with
  | none => rw [hv₁] at hchk; cases hchk
  | some vs₁ =>
    cases hv₂ : evalTidList (evalPureTidGo 64 · a₂.addr) (activeTids S.ntid a₂.guard) with
    | none => rw [hv₁, hv₂] at hchk; cases hchk
    | some vs₂ =>
      rw [hv₁, hv₂] at hchk
      obtain ⟨z₁, hp₁, hm₁⟩ := evalTidList_mem hv₁ t₁ (mem_activeTids_of_active hocc₁)
      obtain ⟨z₂, hp₂, hm₂⟩ := evalTidList_mem hv₂ t₂ (mem_activeTids_of_active hocc₂)
      intro addr₁ addr₂ hev₁ hev₂
      have hz₁ := evalPureTidGo_sound (env := accessValEnv cuts L cid t₁ p₁ it₁) (M₀ := M₀) rfl hp₁
      have hz₂ := evalPureTidGo_sound (env := accessValEnv cuts L cid t₂ p₂ it₂) (M₀ := M₀) rfl hp₂
      rw [hz₁] at hev₁; rw [hz₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1; subst e2
      simp only [Bool.or_eq_true] at hchk
      rcases hchk with hsw | hq
      · exact sweepDisjMod_sound hsw t₁ z₁ t₂ z₂ hm₁ hm₂ hne z₁ z₂ rfl rfl
      · have h1 := List.all_eq_true.mp hq (t₁, z₁) hm₁
        have h2 := List.all_eq_true.mp h1 (t₂, z₂) hm₂
        have hcond : (diffOnly && t₁ == t₂) = false := by
          cases diffOnly with
          | false => rfl
          | true =>
            have : t₁ ≠ t₂ := hne rfl
            simp [beq_false_of_ne this]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h2
        exact bytesDisj32_sound h2

/-- Cached modular pure-`tid` byte disjointness check (`O(n log n)` sweep, with quadratic fallback). -/
def checkPureTidModCached (m : Nat) (vs₁? vs₂? : Option (List (Nat × ℤ))) (b₁ b₂ : Nat) : Bool :=
  decide (0 < m) && decide (4294967296 % m = 0) &&
  match vs₁?, vs₂? with
  | some vs₁, some vs₂ =>
    sweepDisjMod m true b₁ b₂ vs₁ vs₂ ||
    vs₁.all fun p₁ => vs₂.all fun p₂ =>
      if p₁.1 == p₂.1 then true else bytesDisjMod m p₁.2 b₁ p₂.2 b₂
  | _, _ => false

/-- Like `checkPureTidModCached`, but proves mod-`m` byte disjointness for ALL thread pairs
`(t₁, t₂)` including `t₁ = t₂`. -/
def checkPureTidModAllCached (m : Nat) (vs₁? vs₂? : Option (List (Nat × ℤ))) (b₁ b₂ : Nat) : Bool :=
  decide (0 < m) && decide (4294967296 % m = 0) &&
  match vs₁?, vs₂? with
  | some vs₁, some vs₂ =>
    sweepDisjMod m false b₁ b₂ vs₁ vs₂ ||
    vs₁.all fun p₁ => vs₂.all fun p₂ => bytesDisjMod m p₁.2 b₁ p₂.2 b₂
  | _, _ => false

private theorem disj_of_checkPureTidModCached {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ m : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hne : t₁ ≠ t₂)
    (hchk : checkPureTidModCached m
      (evalTidList (evalPureTidModGo 64 m · a₁.addr) (activeTids S.ntid a₁.guard))
      (evalTidList (evalPureTidModGo 64 m · a₂.addr) (activeTids S.ntid a₂.guard))
      a₁.bytes a₂.bytes = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  unfold checkPureTidModCached at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hm, hdvd⟩, hbody⟩ := hchk
  cases hv₁ : evalTidList (evalPureTidModGo 64 m · a₁.addr) (activeTids S.ntid a₁.guard) with
  | none => rw [hv₁] at hbody; cases hbody
  | some vs₁ =>
    cases hv₂ : evalTidList (evalPureTidModGo 64 m · a₂.addr) (activeTids S.ntid a₂.guard) with
    | none => rw [hv₁, hv₂] at hbody; cases hbody
    | some vs₂ =>
      rw [hv₁, hv₂] at hbody
      obtain ⟨r₁, hp₁, hm₁⟩ := evalTidList_mem hv₁ t₁ (mem_activeTids_of_active hocc₁)
      obtain ⟨r₂, hp₂, hm₂⟩ := evalTidList_mem hv₂ t₂ (mem_activeTids_of_active hocc₂)
      intro addr₁ addr₂ hev₁ hev₂
      have hv1 : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ = some (.int addr₁) := by
        unfold evalInt at hev₁
        cases hv : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ with
        | none => rw [hv] at hev₁; cases hev₁
        | some v => rw [hv] at hev₁; cases v with | int z => simp at hev₁; subst hev₁; rfl | _ => cases hev₁
      have hv2 : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ = some (.int addr₂) := by
        unfold evalInt at hev₂
        cases hv : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ with
        | none => rw [hv] at hev₂; cases hev₂
        | some v => rw [hv] at hev₂; cases v with | int z => simp at hev₂; subst hev₂; rfl | _ => cases hev₂
      obtain ⟨z₁, hz₁, hr₁⟩ := evalPureTidModGo_sound (m := m) rfl (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hp₁ hv1
      obtain ⟨z₂, hz₂, hr₂⟩ := evalPureTidModGo_sound (m := m) rfl (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hp₂ hv2
      injection hz₁ with ez₁; subst ez₁
      injection hz₂ with ez₂; subst ez₂
      simp only [Bool.or_eq_true] at hbody
      rcases hbody with hsw | hq
      · exact sweepDisjMod_sound hsw t₁ r₁ t₂ r₂ hm₁ hm₂ (fun _ => hne) addr₁ addr₂
          (by rw [← hr₁, Int.emod_emod]) (by rw [← hr₂, Int.emod_emod])
      · have h1 := List.all_eq_true.mp hq (t₁, r₁) hm₁
        have h2 := List.all_eq_true.mp h1 (t₂, r₂) hm₂
        have hbf : (t₁ == t₂) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h2
        exact bytesDisjMod_sound h2 hr₁ hr₂

/-- General cross-thread (`t₁ ≠ t₂`) address-disjointness rule. -/
inductive DiffTidRule where
  | pureTid
  | pureTidMod (m : Nat)
  deriving DecidableEq, Repr

/-- General same-thread (`t₁ = t₂`) happens-before or address-disjointness rule. -/
inductive SameTidRule where
  | diffGroups
  | guardContra
  | progOrder
  | pureTid
  | cpTopWait (dir : Bool)
  | cpTopToLoop (dir : Bool) (kWt P : Nat)
  | cpSameLoop (dir : Bool) (d P : Nat)
  | cpLoopSelfToAfter (dir : Bool)
  | cpPrevLoopToNextLoop (dir : Bool) (kWt P : Nat)
  deriving DecidableEq, Repr

/-- General proof-tracked rule discharging one pair `(i, j)` of `S.sharedAccesses`. -/
inductive TrackedPairRule where
  | readOnly
  | benignSameAddr
  | topBar0 (dir : Bool) (barIdx : Nat)
  | cpTopBar0 (dir : Bool) (barIdx : Nat)
  | topOneHop (dir : Bool) (srcIdx dstIdx : Nat)
  | intervalDisj
  | pureTidAll
  | pureTidSelf
  | splitTid (diff : DiffTidRule) (same : SameTidRule)
  deriving DecidableEq, Repr

def checkDiffTidRule (S : DrfSummary) (a₁ a₂ : SharedAccessSummary) : DiffTidRule → Bool
  | .pureTid => checkPureTidPairs S.ntid a₁ a₂ 1
  | .pureTidMod m => checkPureTidModDiff S.ntid m a₁ a₂

def checkSameTidRule (S : DrfSummary) (sameIdx : Bool) (a₁ a₂ : SharedAccessSummary) : SameTidRule → Bool
  | .diffGroups => (activeTids S.ntid a₁.guard).all (fun t => !pureTidAllowed a₂.guard t)
  | .guardContra => guardsContradictSameTid a₁.guard a₂.guard
  | .progOrder => checkStaticProgOrder sameIdx a₁ a₂
  | .pureTid => checkPureTidPairs S.ntid a₁ a₂ 2
  | .cpTopWait true => checkCpTopWaitRule S a₁ a₂
  | .cpTopWait false => checkCpTopWaitRule S a₂ a₁
  | .cpTopToLoop true kWt P => checkCpTopToLoopRule S a₁ a₂ kWt P
  | .cpTopToLoop false kWt P => checkCpTopToLoopRule S a₂ a₁ kWt P
  | .cpSameLoop true d P => checkCpSameLoopRule S sameIdx a₁ a₂ d P
  | .cpSameLoop false d P => checkCpSameLoopRule S sameIdx a₂ a₁ d P
  | .cpLoopSelfToAfter true => checkCpLoopSelfToAfterRule S a₁ a₂
  | .cpLoopSelfToAfter false => checkCpLoopSelfToAfterRule S a₂ a₁
  | .cpPrevLoopToNextLoop true kWt P => checkCpPrevLoopToNextLoopRule S a₁ a₂ kWt P
  | .cpPrevLoopToNextLoop false kWt P => checkCpPrevLoopToNextLoopRule S a₂ a₁ kWt P

def checkBenignSameAddr (a₁ a₂ : SharedAccessSummary) : Bool :=
  symTermEq a₁.addr a₂.addr && isUniformTerm a₁.addr && a₁.bytes == a₂.bytes &&
  ((a₁.atomic && a₂.atomic) || (a₁.morallyStrong && a₂.morallyStrong))

theorem benign_of_checkBenignSameAddr {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (h : checkBenignSameAddr a₁ a₂ = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
        (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
  unfold checkBenignSameAddr at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨heqA, huni⟩, hbEq⟩, hkind⟩ := h
  have haEq : a₁.addr = a₂.addr := (symTermEq_iff _ _).mp heqA
  intro addr₁ addr₂ h1 h2
  rw [← haEq] at h2
  rw [evalInt_uniform_access_to_thread (t₂ := 0) huni] at h1 h2
  rw [h1] at h2
  have haddr : addr₁ = addr₂ := Option.some.inj h2
  refine ⟨haddr, hbEq, ?_⟩
  rcases hkind with ha | hm
  · exact Or.inl ha
  · exact Or.inr (Or.inl hm)

def checkTrackedPairRule (S : DrfSummary) (sameIdx : Bool) (a₁ a₂ : SharedAccessSummary) : TrackedPairRule → Bool
  | .readOnly => !(a₁.write || a₂.write)
  | .benignSameAddr => checkBenignSameAddr a₁ a₂
  | .topBar0 true barIdx => checkTopBar0Rule S a₁ a₂ barIdx
  | .topBar0 false barIdx => checkTopBar0Rule S a₂ a₁ barIdx
  | .cpTopBar0 true barIdx => checkCpTopBar0Rule S a₁ a₂ barIdx
  | .cpTopBar0 false barIdx => checkCpTopBar0Rule S a₂ a₁ barIdx
  | .topOneHop true s d => checkTopExplicitOneHop S a₁ a₂ s d
  | .topOneHop false s d => checkTopExplicitOneHop S a₂ a₁ s d
  | .intervalDisj => checkIntervalDisjRule S a₁ a₂
  | .pureTidAll =>
    checkPureTidCached false (evalPureAcc S.ntid a₁ a₁.addr) (evalPureAcc S.ntid a₂ a₂.addr) a₁.bytes a₂.bytes
  | .pureTidSelf =>
    sameIdx && a₁.iters.isEmpty &&
    let vs := evalPureAcc S.ntid a₁ a₁.addr
    checkPureTidCached true vs vs a₁.bytes a₁.bytes
  | .splitTid diff same => checkDiffTidRule S a₁ a₂ diff && checkSameTidRule S sameIdx a₁ a₂ same

/-- Collect all distinct moduli `m` referenced by `.pureTidMod m` rules in `rules` (kernel-reducible on `List`). -/
def collectRuleMods (rules : List TrackedPairRule) : List Nat :=
  rules.foldl (init := []) fun acc r =>
    match r with
    | .splitTid (.pureTidMod m) _ => if acc.contains m then acc else m :: acc
    | _ => acc

/-- Upper-triangular index `(i, j)` (`i ≤ j < n`) into a flat rule array. -/
def upperPairIdx (n i j : Nat) : Nat :=
  i * n - i * (i - 1) / 2 + (j - i)

/-- Precomputed per-group / per-access tables verified once per `checkTrackedPairRules` invocation. -/
def checkTrackedPairRuleCached (S : DrfSummary)
    (skels : List (Option (List (Nat × SymTerm))))
    (ivs : List (Option (ℤ × ℤ)))
    (tidsArr : List (List Nat))
    (pureAddrs : List (Option (List (Nat × ℤ))))
    (modAddrs : List (Nat × List (Option (List (Nat × ℤ)))))
    (i j : Nat) (a₁ a₂ : SharedAccessSummary) : TrackedPairRule → Bool
  | .readOnly => !(a₁.write || a₂.write)
  | .benignSameAddr => checkBenignSameAddr a₁ a₂
  | .topBar0 true barIdx => checkTopBar0RuleWithSkels skels a₁ a₂ barIdx
  | .topBar0 false barIdx => checkTopBar0RuleWithSkels skels a₂ a₁ barIdx
  | .cpTopBar0 true barIdx => checkCpTopBar0RuleWithSkels skels S a₁ a₂ barIdx
  | .cpTopBar0 false barIdx => checkCpTopBar0RuleWithSkels skels S a₂ a₁ barIdx
  | .topOneHop true s d => checkTopExplicitOneHop S a₁ a₂ s d
  | .topOneHop false s d => checkTopExplicitOneHop S a₂ a₁ s d
  | .intervalDisj =>
    match ivs[i]?, ivs[j]? with
    | some iv₁, some iv₂ => checkIntervalDisjCached iv₁ iv₂ a₁.bytes a₂.bytes
    | _, _ => false
  | .pureTidAll =>
    match pureAddrs[i]?, pureAddrs[j]? with
    | some vs₁?, some vs₂? => checkPureTidCached false vs₁? vs₂? a₁.bytes a₂.bytes
    | _, _ => false
  | .pureTidSelf =>
    (i == j) && a₁.iters.isEmpty && (a₁.parts == 1) &&
    match pureAddrs[i]? with
    | some vs₁? => checkPureTidCached true vs₁? vs₁? a₁.bytes a₁.bytes
    | none => false
  | .splitTid diff same =>
    let diffOk := match diff with
      | .pureTid =>
        match pureAddrs[i]?, pureAddrs[j]? with
        | some vs₁?, some vs₂? => checkPureTidCached true vs₁? vs₂? a₁.bytes a₂.bytes
        | _, _ => false
      | .pureTidMod m =>
        match modAddrs.find? (·.1 == m) with
        | some (_, arr) =>
          match arr[i]?, arr[j]? with
          | some vs₁?, some vs₂? => checkPureTidModCached m vs₁? vs₂? a₁.bytes a₂.bytes
          | _, _ => false
        | none => false
    let sameOk := match same with
      | .diffGroups =>
        match tidsArr[i]? with
        | some ts₁ => ts₁.all (fun t => !pureTidAllowed a₂.guard t)
        | none => false
      | _ => checkSameTidRule S (i == j) a₁ a₂ same
    diffOk && sameOk

/-- Verify that every upper-triangular pair `(i, j)` (`i ≤ j < S.sharedAccesses.length`) is
discharged by its assigned `TrackedPairRule` in `rules` (pure structural check, 100% kernel-reducible
in `decide`, sharing per-group barrier skeletons and per-access intervals/thread-address tables). -/
def DrfSummary.checkTrackedPairRules (S : DrfSummary) (rules : Array TrackedPairRule) : Bool :=
  checkGroupPartition S &&
  let accs := S.sharedAccesses
  let n := accs.length
  let skels := S.sync.groups.map (fun g => topBar0SkelPlaced S.sync.ntid g.items)
  let ivs := accs.map (fun a => accessInterval S a)
  let tidsArr := accs.map (fun a => activeTids S.ntid a.guard)
  let pureAddrs := (List.range n).map fun k =>
    match accs[k]?, tidsArr[k]? with
    | some a, some ts => evalTidList (evalPureTidGo 64 · a.addr) ts
    | _, _ => none
  let modAddrs := (collectRuleMods rules.toList).map fun m =>
    (m, (List.range n).map fun k =>
      match accs[k]?, tidsArr[k]? with
      | some a, some ts => evalTidList (evalPureTidModGo 64 m · a.addr) ts
      | _, _ => none)
  (List.range n).all fun i =>
    match accs[i]? with
    | none => false
    | some a₁ =>
      (List.range (n - i)).all fun d =>
        let j := i + d
        match accs[j]?, rules.toList[upperPairIdx n i j]? with
        | some a₂, some r =>
          checkTrackedPairRuleCached S skels ivs tidsArr pureAddrs modAddrs i j a₁ a₂ r
        | _, _ => false

/-- Master Proof-Tracked Shared-Memory DRF Theorem:
given a deadlock-free synchronization summary (`S.sync.AllCtasDeadlockFree`) and a verified
`TrackedPairRule` table (`S.checkTrackedPairRules rules = true`), every pair of shared-memory
accesses in `S` is either genuinely ordered in `S.sync.syncModel` (`SyncModel.Before` via
`SyncHbOrdered`) or byte-disjoint (`DisjointMod 4294967296`). -/
theorem DrfSummary.trackedSharedDRF_of_rules {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {rules : Array TrackedPairRule}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hchk : S.checkTrackedPairRules rules = true) :
    S.TrackedSharedDRF ms params binding Safe := by
  unfold DrfSummary.checkTrackedPairRules at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hpart, hall⟩ := hchk
  have hntid : S.ntid = S.sync.ntid := by
    unfold checkGroupPartition at hpart; simp only [Bool.and_eq_true, beq_iff_eq] at hpart; exact hpart.1.1.1
  set n := S.sharedAccesses.length
  set skels := S.sync.groups.map (fun g => topBar0SkelPlaced S.sync.ntid g.items)
  set ivs := S.sharedAccesses.map (fun a => accessInterval S a)
  set tidsArr := S.sharedAccesses.map (fun a => activeTids S.ntid a.guard)
  set pureAddrs := (List.range n).map fun k =>
    match S.sharedAccesses[k]?, tidsArr[k]? with
    | some a, some ts => evalTidList (evalPureTidGo 64 · a.addr) ts
    | _, _ => none
  set modAddrs := (collectRuleMods rules.toList).map fun m =>
    (m, (List.range n).map fun k =>
      match S.sharedAccesses[k]?, tidsArr[k]? with
      | some a, some ts => evalTidList (evalPureTidModGo 64 m · a.addr) ts
      | _, _ => none)
  have hgetIv : ∀ (k : Nat) a, S.sharedAccesses[k]? = some a → ivs[k]? = some (accessInterval S a) := by
    intro k a hk; simp [ivs, List.getElem?_map, hk]
  have hgetTids : ∀ (k : Nat) a, S.sharedAccesses[k]? = some a → tidsArr[k]? = some (activeTids S.ntid a.guard) := by
    intro k a hk; simp [tidsArr, List.getElem?_map, hk]
  have hgetPure : ∀ (k : Nat) a, k < n → S.sharedAccesses[k]? = some a →
      pureAddrs[k]? = some (evalTidList (evalPureTidGo 64 · a.addr) (activeTids S.ntid a.guard)) := by
    intro k a hk ha
    simp only [pureAddrs, List.getElem?_map, List.getElem?_range hk, Option.map_some, ha, hgetTids k a ha]
  apply DrfSummary.trackedSharedDRF_of_upper
  intro i hi j hj hij
  unfold DrfSummary.TrackedPairSafe
  have hnoExt := (dynamicCopyWg_false_of_checkGroupPartition hpart).2
  simp only [hnoExt, Bool.false_eq_true, ↓reduceIte]
  have h1 := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  cases ha₁ : S.sharedAccesses[i]? with
  | none => rw [ha₁] at h1; cases h1
  | some a₁ =>
    rw [ha₁] at h1
    have hdLt : j - i < n - i := by omega
    have h2 := List.all_eq_true.mp h1 (j - i) (List.mem_range.mpr hdLt)
    have hji : i + (j - i) = j := by omega
    rw [hji] at h2
    cases ha₂ : S.sharedAccesses[j]? with
    | none => rw [ha₂] at h2; cases h2
    | some a₂ =>
      cases hr : rules.toList[upperPairIdx n i j]? with
      | none => rw [ha₂, hr] at h2; cases h2
      | some rule =>
        rw [ha₂, hr] at h2
        have ha₁Mem : a₁ ∈ S.sharedAccesses := List.mem_of_getElem? ha₁
        have ha₂Mem : a₂ ∈ S.sharedAccesses := List.mem_of_getElem? ha₂
        have hsame : i = j → a₁ = a₂ := fun heq => by
          subst heq; rw [ha₁] at ha₂; exact Option.some.inj ha₂
        intro hw L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
        obtain ⟨hE, hN, hG1, _⟩ := hdlf L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
        cases rule with
        | readOnly =>
          simp only [checkTrackedPairRuleCached, Bool.not_eq_true', Bool.or_eq_false_iff] at h2
          rcases hw with h | h <;> simp [h] at h2
        | benignSameAddr =>
          simp only [checkTrackedPairRuleCached] at h2
          right; intro addr₁ addr₂ hev₁ hev₂
          exact Or.inr (benign_of_checkBenignSameAddr h2 addr₁ addr₂ hev₁ hev₂)
        | topBar0 dir barIdx =>
          cases dir
          · simp only [checkTrackedPairRuleCached, skels, checkTopBar0RuleWithSkels_eq] at h2
            exact Or.inl (Or.inr (syncBefore_of_checkTopBar0Rule hpart ha₂Mem ha₁Mem hocc₂ hocc₁ h2 hE hN hG1))
          · simp only [checkTrackedPairRuleCached, skels, checkTopBar0RuleWithSkels_eq] at h2
            exact Or.inl (Or.inl (syncBefore_of_checkTopBar0Rule hpart ha₁Mem ha₂Mem hocc₁ hocc₂ h2 hE hN hG1))
        | cpTopBar0 dir barIdx =>
          cases dir
          · simp only [checkTrackedPairRuleCached, skels, checkCpTopBar0RuleWithSkels_eq] at h2
            exact Or.inl (Or.inr (syncBefore_of_checkCpTopBar0Rule hpart ha₂Mem ha₁Mem hocc₂ hocc₁ h2 hE hN hG1))
          · simp only [checkTrackedPairRuleCached, skels, checkCpTopBar0RuleWithSkels_eq] at h2
            exact Or.inl (Or.inl (syncBefore_of_checkCpTopBar0Rule hpart ha₁Mem ha₂Mem hocc₁ hocc₂ h2 hE hN hG1))
        | topOneHop dir s d =>
          cases dir
          · simp only [checkTrackedPairRuleCached] at h2
            exact Or.inl (Or.inr (syncBefore_of_checkTopExplicitOneHop hpart ha₂Mem ha₁Mem hocc₂ hocc₁ h2 hE hN hG1))
          · simp only [checkTrackedPairRuleCached] at h2
            exact Or.inl (Or.inl (syncBefore_of_checkTopExplicitOneHop hpart ha₁Mem ha₂Mem hocc₁ hocc₂ h2 hE hN hG1))
        | intervalDisj =>
          simp only [checkTrackedPairRuleCached, hgetIv i a₁ ha₁, hgetIv j a₂ ha₂, checkIntervalDisjCached_eq] at h2
          right; intro addr₁ addr₂ hev₁ hev₂
          exact Or.inl (disj_of_checkIntervalDisjRule hntid hcid hcuts hocc₁ hocc₂ h2 addr₁ addr₂ hev₁ hev₂)
        | pureTidAll =>
          simp only [checkTrackedPairRuleCached, hgetPure i a₁ hi ha₁, hgetPure j a₂ hj ha₂] at h2
          right; intro addr₁ addr₂ hev₁ hev₂
          exact Or.inl (disj_of_checkPureTidCached (diffOnly := false) hocc₁ hocc₂ (fun h => by cases h) h2 addr₁ addr₂ hev₁ hev₂)
        | pureTidSelf =>
          simp only [checkTrackedPairRuleCached, hgetPure i a₁ hi ha₁, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
          obtain ⟨⟨⟨heqij, hnil⟩, hparts1⟩, hdisj⟩ := h2
          have haeq : a₁ = a₂ := hsame heqij
          subst heqij; subst haeq
          have hit1 : it₁ = [] := validIters_nil_eq (by have hv := hocc₁.2.2.1; rwa [hnil] at hv)
          have hit2 : it₂ = [] := validIters_nil_eq (by have hv := hocc₂.2.2.1; rwa [hnil] at hv)
          have hp1 : p₁ = 0 := by have := hocc₁.2.1; omega
          have hp2 : p₂ = 0 := by have := hocc₂.2.1; omega
          have hne_t : t₁ ≠ t₂ := fun ht => hne (by simp [ht, hp1, hp2, hit1, hit2])
          right; intro addr₁ addr₂ hev₁ hev₂
          exact Or.inl (disj_of_checkPureTidCached (diffOnly := true) hocc₁ hocc₂ (fun _ => hne_t) hdisj addr₁ addr₂ hev₁ hev₂)
        | splitTid diff same =>
          simp only [checkTrackedPairRuleCached, Bool.and_eq_true] at h2
          obtain ⟨hdiff, hsameChk⟩ := h2
          by_cases hteq : t₁ = t₂
          · subst hteq
            cases same with
            | diffGroups =>
              simp only [hgetTids i a₁ ha₁] at hsameChk
              have hm₁ := mem_activeTids_of_active hocc₁
              have ha₂p : pureTidAllowed a₂.guard t₁ = true := (List.mem_filter.mp (mem_activeTids_of_active hocc₂)).2
              have hnot := List.all_eq_true.mp hsameChk t₁ hm₁
              simp [ha₂p] at hnot
            | guardContra =>
              exact absurd (guardsContradictSameTid_sound hsameChk hocc₁.2.2.2 hocc₂.2.2.2) id
            | progOrder =>
              exact Or.inl (syncHbOrdered_of_progOrder hsame hocc₁ hocc₂ hne hsameChk)
            | pureTid =>
              right; intro addr₁ addr₂ hev₁ hev₂
              exact Or.inl (disj_of_checkPureTidPairs hocc₁ hocc₂ (Or.inr (Or.inr ⟨rfl, rfl⟩)) hsameChk addr₁ addr₂ hev₁ hev₂)
            | cpTopWait dir =>
              cases dir
              · exact Or.inl (Or.inr (syncBefore_of_checkCpTopWaitRule hpart ha₂Mem hocc₂ hsameChk hE hN hG1))
              · exact Or.inl (Or.inl (syncBefore_of_checkCpTopWaitRule hpart ha₁Mem hocc₁ hsameChk hE hN hG1))
            | cpTopToLoop dir kWt P =>
              cases dir
              · rcases safe_of_checkCpTopToLoopRule hpart ha₂Mem hocc₂ hocc₁ hsameChk hE hN hG1 with hb | hd
                · exact Or.inl (Or.inr hb)
                · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (disjointMod_symm (hd addr₂ addr₁ hev₂ hev₁))
              · rcases safe_of_checkCpTopToLoopRule hpart ha₁Mem hocc₁ hocc₂ hsameChk hE hN hG1 with hb | hd
                · exact Or.inl (Or.inl hb)
                · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (hd addr₁ addr₂ hev₁ hev₂)
            | cpSameLoop dir d P =>
              cases dir
              · dsimp only [checkSameTidRule] at hsameChk
                have hjiEq : (j == i) = (i == j) := by by_cases h : i = j <;> simp [h, Ne.symm]
                have hsame' : j = i → a₂ = a₁ := fun h => (hsame h.symm).symm
                rcases safe_of_checkCpSameLoopRule hpart hsame' ha₂Mem hocc₂ hocc₁ hne.symm (by simpa [hjiEq] using hsameChk) hE hN hG1 with hb | hd
                · exact Or.inl hb.symm
                · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (disjointMod_symm (hd addr₂ addr₁ hev₂ hev₁))
              · rcases safe_of_checkCpSameLoopRule hpart hsame ha₁Mem hocc₁ hocc₂ hne hsameChk hE hN hG1 with hb | hd
                · exact Or.inl hb
                · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (hd addr₁ addr₂ hev₁ hev₂)
            | cpLoopSelfToAfter dir =>
              cases dir
              · exact Or.inl (Or.inr (syncBefore_of_checkCpLoopSelfToAfterRule hpart ha₂Mem hocc₂ hsameChk hE hN hG1))
              · exact Or.inl (Or.inl (syncBefore_of_checkCpLoopSelfToAfterRule hpart ha₁Mem hocc₁ hsameChk hE hN hG1))
            | cpPrevLoopToNextLoop dir kWt P =>
              cases dir
              · rcases safe_of_checkCpPrevLoopToNextLoopRule hpart ha₂Mem hocc₂ hocc₁ hsameChk hE hN hG1 with hb | hd
                · exact Or.inl (Or.inr hb)
                · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (disjointMod_symm (hd addr₂ addr₁ hev₂ hev₁))
              · rcases safe_of_checkCpPrevLoopToNextLoopRule hpart ha₁Mem hocc₁ hocc₂ hsameChk hE hN hG1 with hb | hd
                · exact Or.inl (Or.inl hb)
                · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (hd addr₁ addr₂ hev₁ hev₂)
          · right; intro addr₁ addr₂ hev₁ hev₂
            cases diff with
            | pureTid =>
              simp only [hgetPure i a₁ hi ha₁, hgetPure j a₂ hj ha₂] at hdiff
              exact Or.inl (disj_of_checkPureTidCached hocc₁ hocc₂ (fun _ => hteq) hdiff addr₁ addr₂ hev₁ hev₂)
            | pureTidMod m =>
              dsimp only at hdiff
              cases hmf : modAddrs.find? (·.1 == m) with
              | none => rw [hmf] at hdiff; cases hdiff
              | some pair =>
                rw [hmf] at hdiff
                have hpMem : pair ∈ modAddrs := List.mem_of_find?_eq_some hmf
                have hpEq : pair.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hmf)
                obtain ⟨m', _, hm'Eq⟩ := List.mem_map.mp hpMem
                rcases pair with ⟨m0, arr⟩
                simp only at hpEq
                subst hpEq
                injection hm'Eq with hm0 harr
                subst hm0; subst harr
                have hgetMod : ∀ (k : Nat) a, k < n → S.sharedAccesses[k]? = some a →
                    ((List.range n).map fun k' =>
                      match S.sharedAccesses[k']?, tidsArr[k']? with
                      | some a', some ts => evalTidList (evalPureTidModGo 64 m' · a'.addr) ts
                      | _, _ => none)[k]? =
                      some (evalTidList (evalPureTidModGo 64 m' · a.addr) (activeTids S.ntid a.guard)) := by
                  intro k a hk ha
                  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, ha, hgetTids k a ha]
                simp only [hgetMod i a₁ hi ha₁, hgetMod j a₂ hj ha₂] at hdiff
                exact Or.inl (disj_of_checkPureTidModCached hocc₁ hocc₂ hteq hdiff addr₁ addr₂ hev₁ hev₂)

/-! ### 4D. Materialized Per-Access Tables & Zero-Indexing Row Replay (`checkUpperRows`) -/

/-- Structural equality on `List (Nat × SymTerm)` (100% kernel-reducible in `decide`). -/
def barSkelEq : List (Nat × SymTerm) → List (Nat × SymTerm) → Bool
  | [], [] => true
  | (p₁, g₁) :: r₁, (p₂, g₂) :: r₂ => p₁ == p₂ && symTermEq g₁ g₂ && barSkelEq r₁ r₂
  | _, _ => false

private theorem barSkelEq_iff : ∀ {xs ys : List (Nat × SymTerm)}, barSkelEq xs ys = true ↔ xs = ys
  | [], [] => by simp [barSkelEq]
  | [], _ :: _ => by simp [barSkelEq]
  | _ :: _, [] => by simp [barSkelEq]
  | (p₁, g₁) :: r₁, (p₂, g₂) :: r₂ => by
    simp only [barSkelEq, Bool.and_eq_true, beq_iff_eq, symTermEq_iff, barSkelEq_iff,
      List.cons.injEq, Prod.mk.injEq, and_assoc]

/-- Reconstruct a group's `bar.sync 0` skeleton in `O(|idxs|)` directly from item indices. -/
def skelFromIdxs (items : List SyncItemSummary) (idxs : List Nat) : List (Nat × SymTerm) :=
  idxs.filterMap fun idx =>
    match items[idx]? with
    | some (SyncItemSummary.op _ bp gb (SyncOpSym.barSync 0 _) _) => some (bp, gb)
    | _ => none

def checkPrecompBarIdxs (S : DrfSummary) (barIdxs : List (Option (List Nat))) : Bool :=
  barIdxs.length == S.sync.groups.length &&
  (List.zip S.sync.groups barIdxs).all fun (g, idxs?) =>
    match idxs? with
    | none => true
    | some idxs =>
      match topBar0SkelPlaced S.sync.ntid g.items with
      | some sk => barSkelEq sk (skelFromIdxs g.items idxs)
      | none => false

def checkPrecompIntervals (S : DrfSummary) (ivs : List (Option (ℤ × ℤ))) : Bool :=
  ivs.length == S.sharedAccesses.length &&
  (List.zip S.sharedAccesses ivs).all fun (a, iv?) =>
    match iv? with
    | none => true
    | some iv => accessInterval S a == some iv

/-- Conservative structural check: whether `evalPureTidGo` could EVER return `some _` on `e`. -/
def maybePureTid : SymTerm → Bool
  | .const _ | .var .tid => true
  | .var _ | .unknown => false
  | .app1 f a => isPureIntFn1 f && maybePureTid a
  | .app2 f a b => isPureIntFn2 f && maybePureTid a && maybePureTid b
  | .app3 .selp c a b => maybePureTid c && (maybePureTid a || maybePureTid b)
  | .app3 f a b c => isPureIntFn3 f && maybePureTid a && maybePureTid b && maybePureTid c

private theorem evalPureTidGo_none_of_not_maybePureTid :
    ∀ {fuel t : Nat} {e : SymTerm}, maybePureTid e = false → evalPureTidGo fuel t e = none
  | 0, _, _, _ => rfl
  | _ + 1, _, .const _, h => by cases h
  | _ + 1, _, .var v, h => by cases v <;> simp [maybePureTid, evalPureTidGo] at h ⊢
  | _ + 1, _, .unknown, _ => rfl
  | fuel + 1, t, .app1 f a, h => by
    simp only [maybePureTid, Bool.and_eq_false_iff] at h
    simp only [evalPureTidGo]
    rcases h with hf | ha
    · simp [hf]
    · split_ifs
      · rw [evalPureTidGo_none_of_not_maybePureTid ha]; rfl
      · rfl
  | fuel + 1, t, .app2 f a b, h => by
    simp only [maybePureTid, Bool.and_eq_false_iff] at h
    simp only [evalPureTidGo]
    rcases h with (hf | ha) | hb
    · simp [hf]
    · split_ifs
      · rw [evalPureTidGo_none_of_not_maybePureTid ha]
      · rfl
    · split_ifs
      · rw [evalPureTidGo_none_of_not_maybePureTid hb]; cases evalPureTidGo fuel t a <;> rfl
      · rfl
  | fuel + 1, t, .app3 f a b c, h => by
    cases f with
    | selp =>
      simp only [maybePureTid, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h
      simp only [evalPureTidGo]
      rcases h with hc | ⟨ha, hb⟩
      · rw [evalPureTidGo_none_of_not_maybePureTid hc]
      · cases evalPureTidGo fuel t a with
        | none => rfl
        | some z =>
          cases z with
          | ofNat n =>
            cases n with
            | zero => exact evalPureTidGo_none_of_not_maybePureTid hb
            | succ m =>
              cases m with
              | zero => exact evalPureTidGo_none_of_not_maybePureTid ha
              | succ _ => exact evalPureTidGo_none_of_not_maybePureTid hb
          | negSucc _ => exact evalPureTidGo_none_of_not_maybePureTid hb
    | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _
    | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ =>
      simp only [maybePureTid, Bool.and_eq_false_iff] at h
      simp only [evalPureTidGo]
      rcases h with ((hf | ha) | hb) | hc
      · simp [hf]
      · split_ifs
        · rw [evalPureTidGo_none_of_not_maybePureTid ha]
        · rfl
      · split_ifs
        · rw [evalPureTidGo_none_of_not_maybePureTid hb]; cases evalPureTidGo fuel t a <;> rfl
        · rfl
      · split_ifs
        · rw [evalPureTidGo_none_of_not_maybePureTid hc]
          cases evalPureTidGo fuel t a <;> cases evalPureTidGo fuel t b <;> rfl
        · rfl

/-- Pure-`tid` leaf conjuncts of guard `g` (all other conjuncts evaluate to `none` in `evalPureTidGo`). -/
def pureTidLeaves (g : SymTerm) : List SymTerm :=
  (guardConjuncts g).filter maybePureTid

def symTermListEq : List SymTerm → List SymTerm → Bool
  | [], [] => true
  | x :: xs, y :: ys => symTermEq x y && symTermListEq xs ys
  | _, _ => false

private theorem symTermListEq_iff : ∀ {xs ys : List SymTerm}, symTermListEq xs ys = true ↔ xs = ys
  | [], [] => by simp [symTermListEq]
  | [], _ :: _ => by simp [symTermListEq]
  | _ :: _, [] => by simp [symTermListEq]
  | x :: xs, y :: ys => by
    simp only [symTermListEq, Bool.and_eq_true, symTermEq_iff, symTermListEq_iff, List.cons.injEq]

private theorem pureTidAllowedNeg_eq_leaves (x : SymTerm) (t : Nat) :
    pureTidAllowedNeg x t = ((guardConjunctsNeg x).filter maybePureTid).all (fun c =>
      match evalPureTidGo 64 t c with | some z => z == 1 | none => true) := by
  induction x with
  | app2 f a b iha ihb =>
    cases f with
    | pbin op =>
      cases op with
      | or =>
        simp only [pureTidAllowedNeg, guardConjunctsNeg]
        split_ifs with h01
        · simp only [List.filter_append, List.all_append, iha, ihb]
        · simp only [List.filter_cons, List.filter_nil]
          cases hm : maybePureTid _ with
          | true => simp
          | false => simp [evalPureTidGo_none_of_not_maybePureTid hm]
      | and | xor =>
        simp only [pureTidAllowedNeg, guardConjunctsNeg, List.filter_cons, List.filter_nil]
        cases hm : maybePureTid _ with
        | true => simp
        | false => simp [evalPureTidGo_none_of_not_maybePureTid hm]
    | _ =>
      simp only [pureTidAllowedNeg, guardConjunctsNeg, List.filter_cons, List.filter_nil]
      cases hm : maybePureTid _ with
      | true => simp
      | false => simp [evalPureTidGo_none_of_not_maybePureTid hm]
  | _ =>
    simp only [pureTidAllowedNeg, guardConjunctsNeg, List.filter_cons, List.filter_nil]
    cases hm : maybePureTid _ with
    | true => simp
    | false => simp [evalPureTidGo_none_of_not_maybePureTid hm]

private theorem pureTidAllowed_eq_leaves (g : SymTerm) (t : Nat) :
    pureTidAllowed g t = (pureTidLeaves g).all (fun c =>
      match evalPureTidGo 64 t c with | some z => z == 1 | none => true) := by
  unfold pureTidLeaves
  induction g with
  | app1 f x _ =>
    cases f with
    | pnot => exact pureTidAllowedNeg_eq_leaves x t
    | _ =>
      simp only [pureTidAllowed, guardConjuncts, List.filter_cons, List.filter_nil]
      cases hm : maybePureTid _ with
      | true => simp
      | false => simp [evalPureTidGo_none_of_not_maybePureTid hm]
  | app2 f a b iha ihb =>
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [pureTidAllowed, guardConjuncts, List.filter_append, List.all_append, iha, ihb]
      | or | xor =>
        simp only [pureTidAllowed, guardConjuncts, List.filter_cons, List.filter_nil]
        cases hm : maybePureTid _ with
        | true => simp
        | false => simp [evalPureTidGo_none_of_not_maybePureTid hm]
    | _ =>
      simp only [pureTidAllowed, guardConjuncts, List.filter_cons, List.filter_nil]
      cases hm : maybePureTid _ with
      | true => simp
      | false => simp [evalPureTidGo_none_of_not_maybePureTid hm]
  | _ =>
    simp only [pureTidAllowed, guardConjuncts, List.filter_cons, List.filter_nil]
    cases hm : maybePureTid _ with
    | true => simp
    | false => simp [evalPureTidGo_none_of_not_maybePureTid hm]

private theorem activeTids_eq_of_leaves {ntid : Nat} {g₁ g₂ : SymTerm}
    (h : symTermListEq (pureTidLeaves g₁) (pureTidLeaves g₂) = true) :
    activeTids ntid g₁ = activeTids ntid g₂ := by
  have heq : pureTidLeaves g₁ = pureTidLeaves g₂ := symTermListEq_iff.mp h
  unfold activeTids
  congr 1; funext t
  rw [pureTidAllowed_eq_leaves, pureTidAllowed_eq_leaves, heq]

/-- Fast `activeTids`: extracts `pureTidLeaves g` once outside the thread loop so CTA-uniform guards
(`pureTidLeaves g = []`) return `List.range ntid` in O(|g|) instead of O(ntid · |g|). -/
def activeTidsFast (ntid : Nat) (g : SymTerm) : List Nat :=
  let leaves := pureTidLeaves g
  if leaves.isEmpty then List.range ntid
  else (List.range ntid).filter fun t =>
    leaves.all fun c => match evalPureTidGo 64 t c with | some z => z == 1 | none => true

theorem activeTidsFast_eq_activeTids (ntid : Nat) (g : SymTerm) :
    activeTidsFast ntid g = activeTids ntid g := by
  unfold activeTidsFast activeTids
  cases hl : pureTidLeaves g with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    symm
    exact List.filter_eq_self.mpr fun t _ => by rw [pureTidAllowed_eq_leaves, hl]; rfl
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext t
    rw [pureTidAllowed_eq_leaves, hl]

/-- Shift every `(tid, addr)` entry in `vs` by `delta` modulo `2^32`. -/
def shiftTidList (delta : ℤ) (vs : List (Nat × ℤ)) : List (Nat × ℤ) :=
  if delta == 0 then vs else vs.map fun (t, z) => (t, (z + delta) % 4294967296)

private theorem mem_shiftTidList {delta : ℤ} {vs : List (Nat × ℤ)} {t : Nat} {z : ℤ}
    (h : (t, z) ∈ vs) :
    (t, if delta == 0 then z else (z + delta) % 4294967296) ∈ shiftTidList delta vs := by
  unfold shiftTidList
  by_cases hd : (delta == 0) = true
  · simp only [hd, ↓reduceIte]; exact h
  · simp only [hd, ↓reduceIte]; exact List.mem_map.mpr ⟨(t, z), h, rfl⟩

private theorem disjointMod_shift_cancel {a₁ a₂ z₁ z₂ off₁ off₂ delta : ℤ} {b₁ b₂ : Nat}
    (h1 : a₁ % 4294967296 = (z₁ + off₁) % 4294967296)
    (h2 : a₂ % 4294967296 = (z₂ + off₂) % 4294967296)
    (hdelta : delta = (off₂ - off₁) % 4294967296)
    (hd : DisjointMod 4294967296 z₁ b₁ (if delta == 0 then z₂ else (z₂ + delta) % 4294967296) b₂) :
    DisjointMod 4294967296 a₁ b₁ a₂ b₂ := by
  have hmod2 : (if delta == 0 then z₂ else (z₂ + delta) % 4294967296) % 4294967296 =
      (z₂ + (off₂ - off₁)) % 4294967296 := by
    by_cases h0 : (delta == 0) = true
    · simp only [h0, ↓reduceIte]
      have hd0 : (off₂ - off₁) % 4294967296 = 0 := by rw [← hdelta]; exact beq_iff_eq.mp h0
      rw [Int.add_emod, hd0, add_zero, Int.emod_emod]
    · have hf : (delta == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Int.emod_emod]
      rw [hdelta, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hsub1 : (a₂ - a₁) % 4294967296 = ((if delta == 0 then z₂ else (z₂ + delta) % 4294967296) - z₁) % 4294967296 := by
    rw [Int.sub_emod a₂ a₁, h1, h2, ← Int.sub_emod, Int.sub_emod _ z₁, hmod2, ← Int.sub_emod]
    congr 1; ring
  have hsub2 : (a₁ - a₂) % 4294967296 = (z₁ - (if delta == 0 then z₂ else (z₂ + delta) % 4294967296)) % 4294967296 := by
    rw [Int.sub_emod a₁ a₂, h1, h2, ← Int.sub_emod, Int.sub_emod z₁ _, hmod2, ← Int.sub_emod]
    congr 1; ring
  exact ⟨by rw [hsub1]; exact hd.1, by rw [hsub2]; exact hd.2⟩

/-- Check group-pair `bar.sync 0` skeleton compatibility for `(g₁, g₂, barIdx)` once. -/
def checkBarPairWithIdxs (S : DrfSummary) (barIdxs : List (Option (List Nat)))
    (g₁ g₂ barIdx : Nat) : Bool :=
  match S.sync.groups[g₁]?, barIdxs[g₁]?, S.sync.groups[g₂]?, barIdxs[g₂]? with
  | some grp₁, some (some idxs₁), some grp₂, some (some idxs₂) =>
    let sk₁ := skelFromIdxs grp₁.items idxs₁
    let sk₂ := skelFromIdxs grp₂.items idxs₂
    match sk₁[barIdx]?, sk₂[barIdx]? with
    | some (_, gb₁), some (_, gb₂) =>
      symTermEq gb₁ gb₂ && isUniformTerm gb₁ && guardPrefixEq barIdx sk₁ sk₂
    | _, _ => false
  | _, _, _, _ => false

/-- Check once per access `a` that `a` completes at or before barrier `barIdx` (direct or 2-hop `cp.async`). -/
def checkAccBeforeBar0 (S : DrfSummary) (barIdxs : List (Option (List Nat)))
    (a : SharedAccessSummary) (barIdx : Nat) (imp : Bool) : Bool :=
  match S.sync.groups[a.group]?, barIdxs[a.group]? with
  | some grp, some (some idxs) =>
    match (skelFromIdxs grp.items idxs)[barIdx]? with
    | some (bp, gb) =>
      (!imp || guardImplies a.guard gb) &&
      if !a.engine then checkSyncPathLeBar a.syncPath bp
      else a.iters.isEmpty &&
        match a.syncPath with
        | [pIss] =>
          grp.items.any fun item =>
            match item with
            | .op _ p' gIss (.cpIssue sl sl') _ =>
              p' == pIss && symTermEq sl sl' && noIterOrPartVar gIss && guardImplies a.guard gIss &&
              grp.items.any fun witem =>
                match witem with
                | .op _ pWt gWt (.cpWait gr) _ =>
                  symTermEq gr sl && noIterOrPartVar gWt && guardImplies a.guard gWt &&
                  hasTopCpWaitBeforeBar0 pWt gWt sl barIdx grp.items
                | _ => false
            | _ => false
        | _ => false
    | none => false
  | _, _ => false

/-- Check once per access `a` that `a` starts strictly after barrier `barIdx`. -/
def checkAccAfterBar0 (S : DrfSummary) (barIdxs : List (Option (List Nat)))
    (a : SharedAccessSummary) (barIdx : Nat) (imp : Bool) : Bool :=
  match S.sync.groups[a.group]?, barIdxs[a.group]? with
  | some grp, some (some idxs) =>
    match (skelFromIdxs grp.items idxs)[barIdx]? with
    | some (bp, gb) => (!imp || guardImplies a.guard gb) && checkBarLtSyncPath bp a.syncPath
    | none => false
  | _, _ => false

def checkPrecompBarTable (S : DrfSummary)
    (barIdxs : List (Option (List Nat)))
    (barPairs : List (Nat × Nat × Nat))
    (barAccs : List (List (Nat × Bool) × List (Nat × Bool))) : Bool :=
  checkPrecompBarIdxs S barIdxs &&
  barPairs.all (fun (g₁, g₂, b) => checkBarPairWithIdxs S barIdxs g₁ g₂ b) &&
  barAccs.length == S.sharedAccesses.length &&
  (List.zip S.sharedAccesses barAccs).all fun (a, bef, aft) =>
    bef.all (fun (b, imp) => checkAccBeforeBar0 S barIdxs a b imp) &&
    aft.all (fun (b, imp) => checkAccAfterBar0 S barIdxs a b imp)

/-- Verify deduplicated `pureReps` (`(repAccIdx, poolIdx)`) once and match every access's
`(off, core)` + `pureTidLeaves` + `parts` against its representative in O(1). -/
def checkPrecompPureAddrs (S : DrfSummary) (pool : List (List (Nat × ℤ)))
    (pureReps : List (Nat × Nat)) (pureRefs : List (Option (ℤ × Nat))) : Bool :=
  pureReps.all (fun (rIdx, pIdx) =>
    match S.sharedAccesses[rIdx]?, pool[pIdx]? with
    | some a_r, some vs =>
      let (_, core_r) := splitOffset32 1 0 16 a_r.addr
      evalPureAcc S.ntid a_r core_r == some vs
    | _, _ => false) &&
  pureRefs.length == S.sharedAccesses.length &&
  (List.zip S.sharedAccesses pureRefs).all fun (a, ref?) =>
    match ref? with
    | none => true
    | some (off, pIdx) =>
      let (off', core) := splitOffset32 1 0 16 a.addr
      off == off' &&
      pureReps.any fun (rIdx, pIdx') =>
        pIdx' == pIdx &&
        match S.sharedAccesses[rIdx]? with
        | some a_r =>
          let (_, core_r) := splitOffset32 1 0 16 a_r.addr
          a.parts == a_r.parts && symTermEq core core_r && symTermListEq (pureTidLeaves a.guard) (pureTidLeaves a_r.guard)
        | none => false

/-- Verify deduplicated `modReps` (`(m, oMod, repAccIdx, poolIdx)`) once and match every access's
`(off % m, core)` + `pureTidLeaves` against its representative in O(1). -/
def checkPrecompModAddrs (S : DrfSummary) (pool : List (List (Nat × ℤ)))
    (modReps : List (Nat × ℤ × Nat × Nat)) (mods : List (List (Nat × Nat))) : Bool :=
  modReps.all (fun (m, oMod, rIdx, pIdx) =>
    decide (0 < m) && decide (4294967296 % m = 0) &&
    match S.sharedAccesses[rIdx]?, pool[pIdx]? with
    | some a_r, some vs =>
      let (_, core_r) := splitOffset32 1 0 16 a_r.addr
      evalTidList (fun t => (evalPureTidModGo 64 m t core_r).map fun r => (r + oMod) % (m : ℤ))
        (activeTidsFast S.ntid a_r.guard) == some vs
    | _, _ => false) &&
  mods.length == S.sharedAccesses.length &&
  (List.zip S.sharedAccesses mods).all fun (a, ms) =>
    ms.all fun (m, pIdx) =>
      decide (0 < m) &&
      let (off, core) := splitOffset32 1 0 16 a.addr
      modReps.any fun (m', oMod, rIdx, pIdx') =>
        m' == m && pIdx' == pIdx && off % (m : ℤ) == oMod &&
        match S.sharedAccesses[rIdx]? with
        | some a_r =>
          let (_, core_r) := splitOffset32 1 0 16 a_r.addr
          symTermEq core core_r && symTermListEq (pureTidLeaves a.guard) (pureTidLeaves a_r.guard)
        | none => false

/-- Check whether a `(owner, addr)` list is already sorted by `addr % 2^32` (O(n)). -/
def isSortedByMod32 : List (Nat × ℤ) → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a.2 % 4294967296 ≤ b.2 % 4294967296) && isSortedByMod32 (b :: rest)

def sortPoolEntry (vs : List (Nat × ℤ)) : List (Nat × ℤ) :=
  if isSortedByMod32 vs then vs
  else msort (fun a b => decide (a.2 % 4294967296 ≤ b.2 % 4294967296)) vs

private theorem mem_sortPoolEntry {vs : List (Nat × ℤ)} {p : Nat × ℤ} (h : p ∈ vs) :
    p ∈ sortPoolEntry vs := by
  unfold sortPoolEntry
  split_ifs
  · exact h
  · exact mem_msort h

/-- Fast `z % 2^32` into `Nat` (avoids `Int.emod` completely for `0 ≤ z < 2^32`). -/
def intMod32Nat : ℤ → Nat
  | .ofNat n => if Nat.ble n 4294967295 then n else Nat.mod n 4294967296
  | .negSucc k => ((Int.negSucc k) % 4294967296).toNat

private theorem intMod32Nat_lt (z : ℤ) : intMod32Nat z < 4294967296 := by
  cases z with
  | ofNat n =>
    dsimp only [intMod32Nat]
    split_ifs with h
    · have := Nat.le_of_ble_eq_true h; omega
    · exact Nat.mod_lt _ (by omega)
  | negSucc k =>
    dsimp only [intMod32Nat]
    have h2 : (Int.negSucc k) % 4294967296 < (4294967296 : Nat) := Int.emod_lt_of_pos _ (by norm_num)
    exact (Int.toNat_lt (Int.emod_nonneg _ (by norm_num))).mpr h2

private theorem intMod32Nat_eq (z : ℤ) : (intMod32Nat z : ℤ) = z % 4294967296 := by
  cases z with
  | ofNat n =>
    dsimp only [intMod32Nat]
    split_ifs with h
    · have hle := Nat.le_of_ble_eq_true h
      change (n : ℤ) = (n : ℤ) % 4294967296
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · change ((n % 4294967296 : Nat) : ℤ) = (n : ℤ) % 4294967296
      exact Int.natCast_emod n 4294967296
  | negSucc k =>
    dsimp only [intMod32Nat]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

def poolToNat (vs : List (Nat × ℤ)) : List (Nat × Nat) :=
  vs.map fun (k, z) => (k, intMod32Nat z)

def isSortedN : List (Nat × Nat) → Bool
  | [] | [_] => true
  | a :: b :: rest => Nat.ble a.2 b.2 && isSortedN (b :: rest)

def sortPoolEntryN (vs : List (Nat × Nat)) : List (Nat × Nat) :=
  if isSortedN vs then vs else msort (fun a b => Nat.ble a.2 b.2) vs

theorem mem_sortPoolEntryN {vs : List (Nat × Nat)} {p : Nat × Nat} (h : p ∈ vs) :
    p ∈ sortPoolEntryN vs := by
  unfold sortPoolEntryN; split_ifs
  · exact h
  · exact mem_msort h

def poolMinMaxNGo (lo hi : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (lo, hi)
  | (_, v) :: rest =>
    poolMinMaxNGo (if Nat.ble v lo then v else lo) (if Nat.ble hi v then v else hi) rest

def poolMinMaxN : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | (_, v) :: rest => some (poolMinMaxNGo v v rest)

private theorem poolMinMaxNGo_bounds :
    ∀ {xs : List (Nat × Nat)} {lo hi lo' hi' : Nat},
      lo ≤ hi → poolMinMaxNGo lo hi xs = (lo', hi') →
      lo' ≤ lo ∧ hi ≤ hi' ∧ ∀ p ∈ xs, lo' ≤ p.2 ∧ p.2 ≤ hi'
  | [], lo, hi, lo', hi', _, h => by
    simp only [poolMinMaxNGo, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ hm => by cases hm⟩
  | (k, v) :: rest, lo, hi, lo', hi', hle, h => by
    unfold poolMinMaxNGo at h
    set nlo := if Nat.ble v lo then v else lo
    set nhi := if Nat.ble hi v then v else hi
    have hnlo_le : nlo ≤ lo ∧ nlo ≤ v := by
      dsimp [nlo]; split_ifs with hb
      · exact ⟨Nat.le_of_ble_eq_true hb, Nat.le_refl _⟩
      · have := Nat.lt_of_not_le (fun hl => hb (Nat.ble_eq.mpr hl)); omega
    have hnhi_ge : hi ≤ nhi ∧ v ≤ nhi := by
      dsimp [nhi]; split_ifs with hb
      · exact ⟨Nat.le_of_ble_eq_true hb, Nat.le_refl _⟩
      · have := Nat.lt_of_not_le (fun hl => hb (Nat.ble_eq.mpr hl)); omega
    have hrec := poolMinMaxNGo_bounds (by omega : nlo ≤ nhi) h
    refine ⟨by omega, by omega, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨by omega, by omega⟩
    · exact hrec.2.2 p hrest

private theorem poolMinMaxN_sound {vs : List (Nat × Nat)} {lo hi : Nat}
    (h : poolMinMaxN vs = some (lo, hi)) :
    ∀ p ∈ vs, lo ≤ p.2 ∧ p.2 ≤ hi := by
  cases vs with
  | nil => simp [poolMinMaxN] at h
  | cons p0 rest =>
    rcases p0 with ⟨k0, v0⟩
    unfold poolMinMaxN at h; simp only [Option.some.injEq] at h
    have hb := poolMinMaxNGo_bounds (Nat.le_refl v0) h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨hb.1, hb.2.1⟩
    · exact hb.2.2 p hrest

/-- Pure-`Nat` O(1) bounding-box disjointness check modulo `2^32`. -/
def checkBoundsDisj32N (mm₁ mm₂ : Option (Nat × Nat)) (b₁ b₂ : Nat) (delta : ℤ) : Bool :=
  match mm₁, mm₂ with
  | none, _ | _, none => true
  | some (lo₁, hi₁), some (lo₂, hi₂) =>
    let d := intMod32Nat delta
    Nat.ble 1 b₁ && Nat.ble 1 b₂ && Nat.ble (Nat.add hi₁ b₁) 4294967296 &&
    if Nat.ble d 2147483647 then
      let lo₂' := Nat.add lo₂ d
      let hi₂' := Nat.add hi₂ d
      Nat.ble (Nat.add hi₂' b₂) 4294967296 &&
      (Nat.ble (Nat.add hi₁ b₁) lo₂' || Nat.ble (Nat.add hi₂' b₂) lo₁)
    else
      let neg := Nat.sub 4294967296 d
      let lo₁' := Nat.add lo₁ neg
      let hi₁' := Nat.add hi₁ neg
      Nat.ble (Nat.add hi₁' b₁) 4294967296 &&
      Nat.ble (Nat.add hi₂ b₂) 4294967296 &&
      (Nat.ble (Nat.add hi₁' b₁) lo₂ || Nat.ble (Nat.add hi₂ b₂) lo₁')

theorem checkBoundsDisj32N_sound {vs₁ vs₂ : List (Nat × ℤ)} {b₁ b₂ : Nat} {delta : ℤ}
    (h : checkBoundsDisj32N (poolMinMaxN (poolToNat vs₁)) (poolMinMaxN (poolToNat vs₂)) b₁ b₂ delta = true) :
    ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ →
      DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂ := by
  intro k₁ x₁ k₂ x₂ hm₁ hm₂
  have hm₁N : (k₁, intMod32Nat x₁) ∈ poolToNat vs₁ := List.mem_map.mpr ⟨(k₁, x₁), hm₁, rfl⟩
  have hm₂N : (k₂, intMod32Nat x₂) ∈ poolToNat vs₂ := List.mem_map.mpr ⟨(k₂, x₂), hm₂, rfl⟩
  cases h1 : poolMinMaxN (poolToNat vs₁) with
  | none => cases vs₁ with | nil => cases hm₁ | cons _ _ => simp [poolToNat, poolMinMaxN] at h1
  | some p1 =>
    cases h2 : poolMinMaxN (poolToNat vs₂) with
    | none => cases vs₂ with | nil => cases hm₂ | cons _ _ => simp [poolToNat, poolMinMaxN] at h2
    | some p2 =>
      rcases p1 with ⟨lo₁, hi₁⟩; rcases p2 with ⟨lo₂, hi₂⟩
      rw [h1, h2] at h; unfold checkBoundsDisj32N at h; dsimp only at h
      have hb1 := poolMinMaxN_sound h1 (k₁, intMod32Nat x₁) hm₁N
      have hb2 := poolMinMaxN_sound h2 (k₂, intMod32Nat x₂) hm₂N
      dsimp only at hb1 hb2
      set v₁ := intMod32Nat x₁
      set v₂ := intMod32Nat x₂
      set d := intMod32Nat delta
      have hdLt : d < 4294967296 := intMod32Nat_lt delta
      have hv1Eq : (v₁ : ℤ) = x₁ % 4294967296 := intMod32Nat_eq x₁
      have hv2Eq : (v₂ : ℤ) = x₂ % 4294967296 := intMod32Nat_eq x₂
      have hdEq : (d : ℤ) = delta % 4294967296 := intMod32Nat_eq delta
      set y₂ : ℤ := if delta == 0 then x₂ else (x₂ + delta) % 4294967296
      have hy₂_mod : y₂ % 4294967296 = ((v₂ : ℤ) + (d : ℤ)) % 4294967296 := by
        dsimp only [y₂]
        split_ifs with hz
        · have hdeq : delta = 0 := beq_iff_eq.mp hz
          subst hdeq
          have hd0 : d = 0 := by decide
          rw [hd0, Nat.cast_zero, add_zero, hv2Eq, Int.emod_emod]
        · rw [Int.emod_emod, Int.add_emod, ← hv2Eq, ← hdEq]
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hb1Pos, hb2Pos⟩, hhi1⟩, hbranch⟩ := h
      have hb1P : 1 ≤ b₁ := Nat.le_of_ble_eq_true hb1Pos
      have hb2P : 1 ≤ b₂ := Nat.le_of_ble_eq_true hb2Pos
      have hhi1Le : hi₁ + b₁ ≤ 4294967296 := Nat.le_of_ble_eq_true hhi1
      have hsub1 : (y₂ - x₁) % 4294967296 = (y₂ % 4294967296 - (v₁ : ℤ)) % 4294967296 := by
        rw [Int.sub_emod, ← hv1Eq]
      have hsub2 : (x₁ - y₂) % 4294967296 = ((v₁ : ℤ) - y₂ % 4294967296) % 4294967296 := by
        rw [Int.sub_emod, ← hv1Eq]
      have finish : ∀ (u₂ : Nat), y₂ % 4294967296 = (u₂ : ℤ) → u₂ + b₂ ≤ 4294967296 →
          (v₁ + b₁ ≤ u₂ ∨ u₂ + b₂ ≤ v₁) → DisjointMod 4294967296 x₁ b₁ y₂ b₂ := by
        intro u₂ hu2 hu2Le hsep
        unfold DisjointMod; rw [hsub1, hsub2, hu2]
        rcases hsep with hs | hs
        · constructor
          · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          · rw [show ((v₁ : ℤ) - (u₂ : ℤ)) % 4294967296 = ((v₁ : ℤ) - (u₂ : ℤ) + 4294967296) % 4294967296 by
              rw [Int.add_emod_right]]
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        · constructor
          · rw [show ((u₂ : ℤ) - (v₁ : ℤ)) % 4294967296 = ((u₂ : ℤ) - (v₁ : ℤ) + 4294967296) % 4294967296 by
              rw [Int.add_emod_right]]
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      split_ifs at hbranch with hdSmall
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hbranch
        obtain ⟨hhi2, hsep⟩ := hbranch
        have hhi2Le : hi₂ + d + b₂ ≤ 4294967296 := Nat.le_of_ble_eq_true hhi2
        have hsep' : hi₁ + b₁ ≤ lo₂ + d ∨ hi₂ + d + b₂ ≤ lo₁ := by
          rcases hsep with s | s
          · left; exact Nat.le_of_ble_eq_true s
          · right; exact Nat.le_of_ble_eq_true s
        apply finish (v₂ + d)
        · rw [hy₂_mod, show ((v₂ + d : Nat) : ℤ) = (v₂ : ℤ) + (d : ℤ) by push_cast; rfl]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        · omega
        · rcases hsep' with s | s <;> [left; right] <;> omega
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hbranch
        obtain ⟨⟨hhi1', hhi2⟩, hsep⟩ := hbranch
        have hhi1'Le : hi₁ + (4294967296 - d) + b₁ ≤ 4294967296 := Nat.le_of_ble_eq_true hhi1'
        have hhi2Le : hi₂ + b₂ ≤ 4294967296 := Nat.le_of_ble_eq_true hhi2
        have hsep' : hi₁ + (4294967296 - d) + b₁ ≤ lo₂ ∨ hi₂ + b₂ ≤ lo₁ + (4294967296 - d) := by
          rcases hsep with s | s
          · left; exact Nat.le_of_ble_eq_true s
          · right; exact Nat.le_of_ble_eq_true s
        set u₁ : Nat := v₁ + (4294967296 - d)
        have hsub1' : (y₂ - x₁) % 4294967296 = ((v₂ : ℤ) - (u₁ : ℤ)) % 4294967296 := by
          rw [hsub1, hy₂_mod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
          have h1 : (v₂ : ℤ) + (d : ℤ) - (v₁ : ℤ) = ((v₂ : ℤ) - (u₁ : ℤ)) + 4294967296 := by omega
          rw [h1, Int.add_emod_right]
        have hsub2' : (x₁ - y₂) % 4294967296 = ((u₁ : ℤ) - (v₂ : ℤ)) % 4294967296 := by
          rw [hsub2, hy₂_mod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
          have h1 : (v₁ : ℤ) - ((v₂ : ℤ) + (d : ℤ)) = ((u₁ : ℤ) - (v₂ : ℤ)) - 4294967296 := by omega
          rw [h1, Int.sub_emod_right]
        unfold DisjointMod; rw [hsub1', hsub2']
        rcases hsep' with hs | hs
        · constructor
          · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          · rw [show ((u₁ : ℤ) - (v₂ : ℤ)) % 4294967296 = ((u₁ : ℤ) - (v₂ : ℤ) + 4294967296) % 4294967296 by
              rw [Int.add_emod_right]]
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        · constructor
          · rw [show ((v₂ : ℤ) - (u₁ : ℤ)) % 4294967296 = ((v₂ : ℤ) - (u₁ : ℤ) + 4294967296) % 4294967296 by
              rw [Int.add_emod_right]]
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Pure-`Nat` sweep state update tracking `(maxEnd, ownerOfMaxEnd, secondMaxEnd)` (exclusive ends). -/
def sweepUpdateN (st : Nat × Nat × Nat) (tid hi : Nat) : Nat × Nat × Nat :=
  if Nat.beq tid st.2.1 then
    (if Nat.ble st.1 hi then hi else st.1, st.2.1, st.2.2)
  else if Nat.ble st.1 hi then
    (hi, tid, st.1)
  else
    (st.1, st.2.1, if Nat.ble st.2.2 hi then hi else st.2.2)

private def SweepSeenInvN (st : Nat × Nat × Nat) (seen : List (Nat × Nat)) : Prop :=
  ∀ tid hi, (tid, hi) ∈ seen → hi ≤ st.1 ∧ (tid ≠ st.2.1 → hi ≤ st.2.2)

private theorem sweepUpdateN_inv {st : Nat × Nat × Nat} {seen : List (Nat × Nat)} {tid hi : Nat}
    (hinv : SweepSeenInvN st seen) :
    SweepSeenInvN (sweepUpdateN st tid hi) ((tid, hi) :: seen) := by
  rcases st with ⟨m1, mt, m2⟩
  intro t' h' hm
  unfold sweepUpdateN; dsimp only
  rcases List.mem_cons.mp hm with heq | hmem
  · injection heq with ht hh; subst ht; subst hh
    split_ifs with h1 h2 h3 h4
    · have htq : t' = mt := Nat.beq_eq.mp h1
      exact ⟨Nat.le_refl _, fun hne => absurd htq hne⟩
    · have htq : t' = mt := Nat.beq_eq.mp h1
      have hlt : h' < m1 := Nat.lt_of_not_le (fun hl => h2 (Nat.ble_eq.mpr hl))
      exact ⟨by omega, fun hne => absurd htq hne⟩
    · exact ⟨Nat.le_refl _, fun hne => absurd rfl hne⟩
    · have hlt : h' < m1 := Nat.lt_of_not_le (fun hl => h3 (Nat.ble_eq.mpr hl))
      exact ⟨by omega, fun _ => Nat.le_refl _⟩
    · have hlt1 : h' < m1 := Nat.lt_of_not_le (fun hl => h3 (Nat.ble_eq.mpr hl))
      have hlt2 : h' < m2 := Nat.lt_of_not_le (fun hl => h4 (Nat.ble_eq.mpr hl))
      exact ⟨by omega, fun _ => by dsimp only; omega⟩
  · obtain ⟨h1', h2'⟩ := hinv t' h' hmem
    split_ifs with h1 h2 h3 h4
    · have hle := Nat.le_of_ble_eq_true h2
      exact ⟨by omega, h2'⟩
    · exact ⟨h1', h2'⟩
    · have hle := Nat.le_of_ble_eq_true h3
      exact ⟨by omega, fun _ => h1'⟩
    · have hle := Nat.le_of_ble_eq_true h4
      exact ⟨h1', fun hne => by dsimp only at h2' hne ⊢; have := h2' hne; omega⟩
    · exact ⟨h1', h2'⟩

/-- Zero-allocation 2-pointer pure-`Nat` merge-sweep on two pre-sorted `(owner, addr)` lists. -/
def mergeSweepN (diffOnly : Bool) (b₁ b₂ : Nat) :
    Nat → (Nat × Nat × Nat) → (Nat × Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → Bool
  | _, _, _, [], [] => true
  | _, _, t, xs, [] =>
    xs.all fun (k, v) => Nat.ble (if diffOnly && Nat.beq k t.2.1 then t.2.2 else t.1) v
  | _, f, _, [], ys =>
    ys.all fun (k, v) => Nat.ble (if diffOnly && Nat.beq k f.2.1 then f.2.2 else f.1) v
  | 0, _, _, _ :: _, _ :: _ => false
  | fuel + 1, f, t, (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
    if Nat.ble v₁ v₂ then
      let opp := if diffOnly && Nat.beq k₁ t.2.1 then t.2.2 else t.1
      Nat.ble opp v₁ && mergeSweepN diffOnly b₁ b₂ fuel (sweepUpdateN f k₁ (Nat.add v₁ b₁)) t xs ((k₂, v₂) :: ys)
    else
      let opp := if diffOnly && Nat.beq k₂ f.2.1 then f.2.2 else f.1
      Nat.ble opp v₂ && mergeSweepN diffOnly b₁ b₂ fuel f (sweepUpdateN t k₂ (Nat.add v₂ b₂)) ((k₁, v₁) :: xs) ys

private theorem mergeSweepN_sound {diffOnly : Bool} {b₁ b₂ : Nat} :
    ∀ {fuel : Nat} {f t : Nat × Nat × Nat} {seenF seenT xs ys : List (Nat × Nat)},
      SweepSeenInvN f seenF →
      SweepSeenInvN t seenT →
      mergeSweepN diffOnly b₁ b₂ fuel f t xs ys = true →
      (∀ kf hif, (kf, hif) ∈ seenF → ∀ kt vt, (kt, vt) ∈ ys → (diffOnly = true → kf ≠ kt) → hif ≤ vt) ∧
      (∀ kt hit, (kt, hit) ∈ seenT → ∀ kf vf, (kf, vf) ∈ xs → (diffOnly = true → kf ≠ kt) → hit ≤ vf) ∧
      (∀ kf vf kt vt, (kf, vf) ∈ xs → (kt, vt) ∈ ys → (diffOnly = true → kf ≠ kt) →
        vf + b₁ ≤ vt ∨ vt + b₂ ≤ vf)
  | _, _, _, _, _, [], [], _, _, _ =>
    ⟨fun _ _ _ _ _ hm _ => (by cases hm), fun _ _ _ _ _ hm _ => (by cases hm), fun _ _ _ _ hm _ _ => (by cases hm)⟩
  | fuel, f, t, seenF, seenT, x :: xs, [], _, hinvT, h => by
    refine ⟨fun _ _ _ _ _ hm _ => (by cases hm), ?_, fun _ _ _ _ _ hm _ => (by cases hm)⟩
    intro kt hit hmt kf vf hmf hne
    have hall : (x :: xs).all (fun p => Nat.ble (if diffOnly && Nat.beq p.1 t.2.1 then t.2.2 else t.1) p.2) = true := by
      cases fuel <;> exact h
    have hp := List.all_eq_true.mp hall (kf, vf) hmf
    have hle := Nat.le_of_ble_eq_true hp
    obtain ⟨h1, h2⟩ := hinvT kt hit hmt
    split_ifs at hle with hc
    · simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      have hne' := hne hc.1
      have : kt ≠ t.2.1 := by intro heq; exact hne' (hc.2.trans heq.symm)
      have := h2 this; omega
    · omega
  | fuel, f, t, seenF, seenT, [], y :: ys, hinvF, _, h => by
    refine ⟨?_, fun _ _ _ _ _ hm _ => (by cases hm), fun _ _ _ _ hm _ _ => (by cases hm)⟩
    intro kf hif hmf kt vt hmt hne
    have hall : (y :: ys).all (fun p => Nat.ble (if diffOnly && Nat.beq p.1 f.2.1 then f.2.2 else f.1) p.2) = true := by
      cases fuel <;> exact h
    have hp := List.all_eq_true.mp hall (kt, vt) hmt
    have hle := Nat.le_of_ble_eq_true hp
    obtain ⟨h1, h2⟩ := hinvF kf hif hmf
    split_ifs at hle with hc
    · simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      have hne' := hne hc.1
      have : kf ≠ f.2.1 := by intro heq; exact hne' (heq.trans hc.2.symm)
      have := h2 this; omega
    · omega
  | 0, _, _, _, _, _ :: _, _ :: _, _, _, h => by cases h
  | fuel + 1, f, t, seenF, seenT, (k₁, v₁) :: xs, (k₂, v₂) :: ys, hinvF, hinvT, h => by
    unfold mergeSweepN at h
    by_cases hvle : Nat.ble v₁ v₂ = true
    · simp only [hvle, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨hcur, hrec⟩ := h
      have hcurLe := Nat.le_of_ble_eq_true hcur
      obtain ⟨hF, hT, hXY⟩ := mergeSweepN_sound (sweepUpdateN_inv hinvF) hinvT hrec
      refine ⟨?_, ?_, ?_⟩
      · intro kf hif hmf kt vt hmt hne
        exact hF kf hif (List.mem_cons_of_mem _ hmf) kt vt hmt hne
      · intro kt hit hmt kf vf hmf hne
        rcases List.mem_cons.mp hmf with heq | hxs
        · injection heq with hk hv; subst hk; subst hv
          obtain ⟨h1, h2⟩ := hinvT kt hit hmt
          split_ifs at hcurLe with hc
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hc
            have hne' := hne hc.1
            have : kt ≠ t.2.1 := by intro heq; exact hne' (hc.2.trans heq.symm)
            have := h2 this; omega
          · omega
        · exact hT kt hit hmt kf vf hxs hne
      · intro kf vf kt vt hmf hmt hne
        rcases List.mem_cons.mp hmf with heq | hxs
        · injection heq with hk hv; subst hk; subst hv
          left; exact hF kf (vf + b₁) List.mem_cons_self kt vt hmt hne
        · exact hXY kf vf kt vt hxs hmt hne
    · simp only [hvle, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨hcur, hrec⟩ := h
      have hcurLe := Nat.le_of_ble_eq_true hcur
      obtain ⟨hF, hT, hXY⟩ := mergeSweepN_sound hinvF (sweepUpdateN_inv hinvT) hrec
      refine ⟨?_, ?_, ?_⟩
      · intro kf hif hmf kt vt hmt hne
        rcases List.mem_cons.mp hmt with heq | hys
        · injection heq with hk hv; subst hk; subst hv
          obtain ⟨h1, h2⟩ := hinvF kf hif hmf
          split_ifs at hcurLe with hc
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hc
            have hne' := hne hc.1
            have : kf ≠ f.2.1 := by intro heq; exact hne' (heq.trans hc.2.symm)
            have := h2 this; omega
          · omega
        · exact hF kf hif hmf kt vt hys hne
      · intro kt hit hmt kf vf hmf hne
        exact hT kt hit (List.mem_cons_of_mem _ hmt) kf vf hmf hne
      · intro kf vf kt vt hmf hmt hne
        rcases List.mem_cons.mp hmt with heq | hys
        · injection heq with hk hv; subst hk; subst hv
          right; exact hT kt (vt + b₂) List.mem_cons_self kf vf hmf hne
        · exact hXY kf vf kt vt hmf hys hne

def shiftNatList (d : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  if Nat.beq d 0 then xs
  else xs.map fun (k, v) => (k, Nat.mod (Nat.add v d) 4294967296)

private theorem mem_shiftNatList {d : Nat} {xs : List (Nat × Nat)} {k v : Nat} (h : (k, v) ∈ xs) :
    (k, if Nat.beq d 0 then v else (v + d) % 4294967296) ∈ shiftNatList d xs := by
  unfold shiftNatList
  split_ifs with hd
  · exact h
  · exact List.mem_map.mpr ⟨(k, v), h, rfl⟩

def checkPureTidN (diffOnly : Bool) (b₁ b₂ : Nat) (xs ys : List (Nat × Nat)) (delta : ℤ) : Bool :=
  Nat.ble 1 b₁ && Nat.ble 1 b₂ &&
  xs.all (fun p => Nat.ble (Nat.add p.2 b₁) 4294967296) &&
  let d := intMod32Nat delta
  let ys' := if Nat.beq d 0 then ys else sortPoolEntryN (shiftNatList d ys)
  ys'.all (fun p => Nat.ble (Nat.add p.2 b₂) 4294967296) &&
  mergeSweepN diffOnly b₁ b₂ (Nat.add xs.length ys'.length) (0, 0, 0) (0, 0, 0) xs ys'

theorem checkPureTidN_sound_gen {diffOnly : Bool} {b₁ b₂ : Nat} {xs₁ xs₂ : List (Nat × Nat)} {delta : ℤ}
    (h : checkPureTidN diffOnly b₁ b₂ xs₁ xs₂ delta = true)
    {k₁ k₂ : Nat} {x₁ x₂ : ℤ}
    (hm₁s : (k₁, intMod32Nat x₁) ∈ xs₁) (hm₂s0 : (k₂, intMod32Nat x₂) ∈ xs₂)
    (hne : diffOnly = true → k₁ ≠ k₂) :
    DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂ := by
  unfold checkPureTidN at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb1, hb2⟩, hall1⟩, ⟨hall2, hsw⟩⟩ := h
  have hb1P : 1 ≤ b₁ := Nat.le_of_ble_eq_true hb1
  have hb2P : 1 ≤ b₂ := Nat.le_of_ble_eq_true hb2
  set v₁ := intMod32Nat x₁
  set v₂ := intMod32Nat x₂
  set d := intMod32Nat delta
  set u₂ : Nat := if Nat.beq d 0 then v₂ else (v₂ + d) % 4294967296
  have hm₂s : (k₂, u₂) ∈ (if Nat.beq d 0 then xs₂
      else sortPoolEntryN (shiftNatList d xs₂)) := by
    split_ifs with hd
    · simpa [u₂, hd] using hm₂s0
    · apply mem_sortPoolEntryN
      simpa [u₂, hd] using mem_shiftNatList (d := d) hm₂s0
  have hv1Le : v₁ + b₁ ≤ 4294967296 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hall1 (k₁, v₁) hm₁s)
  have hu2Le : u₂ + b₂ ≤ 4294967296 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hall2 (k₂, u₂) hm₂s)
  have hinv0 : SweepSeenInvN (0, 0, 0) [] := fun _ _ hm => by cases hm
  have hsep := (mergeSweepN_sound hinv0 hinv0 hsw).2.2 k₁ v₁ k₂ u₂ hm₁s hm₂s hne
  have hv1Eq : (v₁ : ℤ) = x₁ % 4294967296 := intMod32Nat_eq x₁
  have hv2Eq : (v₂ : ℤ) = x₂ % 4294967296 := intMod32Nat_eq x₂
  have hdEq : (d : ℤ) = delta % 4294967296 := intMod32Nat_eq delta
  set y₂ : ℤ := if delta == 0 then x₂ else (x₂ + delta) % 4294967296
  have hy2Eq : y₂ % 4294967296 = (u₂ : ℤ) := by
    have hv2Lt : v₂ < 4294967296 := intMod32Nat_lt x₂
    have hy2Mod : y₂ % 4294967296 = ((v₂ : ℤ) + (d : ℤ)) % 4294967296 := by
      dsimp only [y₂]; split_ifs with hz
      · have hdeq : delta = 0 := beq_iff_eq.mp hz; subst hdeq
        have hd0 : d = 0 := by decide
        rw [hd0, Nat.cast_zero, add_zero, hv2Eq, Int.emod_emod]
      · rw [Int.emod_emod, Int.add_emod, ← hv2Eq, ← hdEq]
    rw [hy2Mod]
    dsimp only [u₂]
    split_ifs with hd0
    · have hdz : d = 0 := Nat.beq_eq.mp hd0
      rw [hdz, Nat.cast_zero, add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [show ((v₂ : ℤ) + (d : ℤ)) = ((v₂ + d : Nat) : ℤ) by push_cast; rfl]
      exact (Int.natCast_emod (v₂ + d) 4294967296).symm
  have hsub1 : (y₂ - x₁) % 4294967296 = ((u₂ : ℤ) - (v₁ : ℤ)) % 4294967296 := by
    rw [Int.sub_emod, hy2Eq, ← hv1Eq]
  have hsub2 : (x₁ - y₂) % 4294967296 = ((v₁ : ℤ) - (u₂ : ℤ)) % 4294967296 := by
    rw [Int.sub_emod, hy2Eq, ← hv1Eq]
  unfold DisjointMod; rw [hsub1, hsub2]
  rcases hsep with hs | hs
  · constructor
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [show ((v₁ : ℤ) - (u₂ : ℤ)) % 4294967296 = ((v₁ : ℤ) - (u₂ : ℤ) + 4294967296) % 4294967296 by
        rw [Int.add_emod_right]]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · constructor
    · rw [show ((u₂ : ℤ) - (v₁ : ℤ)) % 4294967296 = ((u₂ : ℤ) - (v₁ : ℤ) + 4294967296) % 4294967296 by
        rw [Int.add_emod_right]]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem checkPureTidN_sound {diffOnly : Bool} {b₁ b₂ : Nat} {vs₁ vs₂ : List (Nat × ℤ)} {delta : ℤ}
    (h : checkPureTidN diffOnly b₁ b₂ (sortPoolEntryN (poolToNat vs₁)) (sortPoolEntryN (poolToNat vs₂)) delta = true) :
    ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (diffOnly = true → k₁ ≠ k₂) →
      DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂ := by
  intro k₁ x₁ k₂ x₂ hm₁ hm₂ hne
  exact checkPureTidN_sound_gen h
    (mem_sortPoolEntryN (List.mem_map.mpr ⟨(k₁, x₁), hm₁, rfl⟩))
    (mem_sortPoolEntryN (List.mem_map.mpr ⟨(k₂, x₂), hm₂, rfl⟩)) hne

/-- Fast O(N) pure-`Nat` modular disjointness sweep over pre-sorted `sPool` entries (`xs`, `ys`),
avoiding `Int.emod` and re-sorting in `sweepDisjMod`. -/
def checkPureTidModN (m : Nat) (diffOnly : Bool) (b₁ b₂ : Nat) (xs ys : List (Nat × Nat)) : Bool :=
  Nat.ble 1 m && Nat.beq (Nat.mod 4294967296 m) 0 &&
  Nat.ble 1 b₁ && Nat.ble 1 b₂ &&
  xs.all (fun p => Nat.ble (Nat.add p.2 b₁) m) &&
  ys.all (fun p => Nat.ble (Nat.add p.2 b₂) m) &&
  mergeSweepN diffOnly b₁ b₂ (Nat.add xs.length ys.length) (0, 0, 0) (0, 0, 0) xs ys

theorem checkPureTidModN_sound {m : Nat} {diffOnly : Bool} {b₁ b₂ : Nat}
    {vs₁ vs₂ : List (Nat × ℤ)}
    (h : checkPureTidModN m diffOnly b₁ b₂ (sortPoolEntryN (poolToNat vs₁)) (sortPoolEntryN (poolToNat vs₂)) = true) :
    ∀ t₁ r₁ t₂ r₂, (t₁, r₁) ∈ vs₁ → (t₂, r₂) ∈ vs₂ →
      (diffOnly = true → t₁ ≠ t₂) →
      ∀ a b : ℤ, a % (m : ℤ) = r₁ % (m : ℤ) → b % (m : ℤ) = r₂ % (m : ℤ) →
      DisjointMod 4294967296 a b₁ b b₂ := by
  unfold checkPureTidModN at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hdvd⟩, hb₁⟩, hb₂⟩, hall₁⟩, hall₂⟩, hsw⟩ := h
  have hmP : 1 ≤ m := Nat.le_of_ble_eq_true hm
  have hdvd0 : 4294967296 % m = 0 := Nat.beq_eq.mp hdvd
  have hdvdZ : (m : ℤ) ∣ (4294967296 : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hdvd0
  have hb₁P : 1 ≤ b₁ := Nat.le_of_ble_eq_true hb₁
  have hb₂P : 1 ≤ b₂ := Nat.le_of_ble_eq_true hb₂
  have hinv0 : SweepSeenInvN (0, 0, 0) [] := fun _ _ hm => by cases hm
  have hsep := (mergeSweepN_sound hinv0 hinv0 hsw).2.2
  intro t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b ha hb
  have hm₁s : (t₁, intMod32Nat r₁) ∈ sortPoolEntryN (poolToNat vs₁) :=
    mem_sortPoolEntryN (List.mem_map.mpr ⟨(t₁, r₁), hm₁, rfl⟩)
  have hm₂s : (t₂, intMod32Nat r₂) ∈ sortPoolEntryN (poolToNat vs₂) :=
    mem_sortPoolEntryN (List.mem_map.mpr ⟨(t₂, r₂), hm₂, rfl⟩)
  have hv₁Le : intMod32Nat r₁ + b₁ ≤ m := Nat.le_of_ble_eq_true (List.all_eq_true.mp hall₁ _ hm₁s)
  have hv₂Le : intMod32Nat r₂ + b₂ ≤ m := Nat.le_of_ble_eq_true (List.all_eq_true.mp hall₂ _ hm₂s)
  have hr₁Eq : r₁ % (m : ℤ) = (intMod32Nat r₁ : ℤ) := by
    calc r₁ % (m : ℤ) = (r₁ % 4294967296) % (m : ℤ) := (Int.emod_emod_of_dvd _ hdvdZ).symm
      _ = (intMod32Nat r₁ : ℤ) % (m : ℤ) := by rw [intMod32Nat_eq]
      _ = (intMod32Nat r₁ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  have hr₂Eq : r₂ % (m : ℤ) = (intMod32Nat r₂ : ℤ) := by
    calc r₂ % (m : ℤ) = (r₂ % 4294967296) % (m : ℤ) := (Int.emod_emod_of_dvd _ hdvdZ).symm
      _ = (intMod32Nat r₂ : ℤ) % (m : ℤ) := by rw [intMod32Nat_eq]
      _ = (intMod32Nat r₂ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  have hdisj := hsep t₁ (intMod32Nat r₁) t₂ (intMod32Nat r₂) hm₁s hm₂s hne
  exact disjointMod_of_spanLowRange (m := (m : ℤ)) (by omega) hdvdZ (by omega) (by omega) (by omega)
    (by rw [ha, hr₁Eq]; omega) (by rw [hb, hr₂Eq]; omega) (by rw [ha, hb, hr₁Eq, hr₂Eq]; omega)

/-- Strict CPS list forcers preventing Lean 4 kernel call-by-name re-evaluation of `mmPool`/`sPool`. -/
def forceOptNatPairListRevK {α : Type} :
    List (Option (Nat × Nat)) → List (Option (Nat × Nat)) → (List (Option (Nat × Nat)) → α) → α
  | [], acc, k => k acc.reverse
  | none :: xs, acc, k => forceOptNatPairListRevK xs (none :: acc) k
  | some (a, b) :: xs, acc, k =>
    SymDag.forceNatK a fun a' => SymDag.forceNatK b fun b' =>
      forceOptNatPairListRevK xs (some (a', b') :: acc) k

theorem forceOptNatPairListRevK_eq {α : Type} :
    ∀ (xs acc : List (Option (Nat × Nat))) (k : List (Option (Nat × Nat)) → α),
      forceOptNatPairListRevK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forceOptNatPairListRevK]
  | none :: xs, acc, k => by simp [forceOptNatPairListRevK, forceOptNatPairListRevK_eq]
  | some (a, b) :: xs, acc, k => by
    simp [forceOptNatPairListRevK, SymDag.forceNatK_eq, forceOptNatPairListRevK_eq]

def forceNatPairsRevK {α : Type} :
    List (Nat × Nat) → List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], acc, k => k acc.reverse
  | (a, b) :: xs, acc, k =>
    SymDag.forceNatK a fun a' => SymDag.forceNatK b fun b' =>
      forceNatPairsRevK xs ((a', b') :: acc) k

private theorem forceNatPairsRevK_eq {α : Type} :
    ∀ (xs acc : List (Nat × Nat)) (k : List (Nat × Nat) → α),
      forceNatPairsRevK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forceNatPairsRevK]
  | (a, b) :: xs, acc, k => by
    simp [forceNatPairsRevK, SymDag.forceNatK_eq, forceNatPairsRevK_eq]

def forceNatPoolRevK {α : Type} :
    List (List (Nat × Nat)) → List (List (Nat × Nat)) → (List (List (Nat × Nat)) → α) → α
  | [], acc, k => k acc.reverse
  | xs :: xss, acc, k =>
    forceNatPairsRevK xs [] fun xs' => forceNatPoolRevK xss (xs' :: acc) k

theorem forceNatPoolRevK_eq {α : Type} :
    ∀ (xss acc : List (List (Nat × Nat))) (k : List (List (Nat × Nat)) → α),
      forceNatPoolRevK xss acc k = k (acc.reverse ++ xss)
  | [], acc, k => by simp [forceNatPoolRevK]
  | xs :: xss, acc, k => by
    simp [forceNatPoolRevK, forceNatPairsRevK_eq, forceNatPoolRevK_eq]

/-- Check deduplicated `(m, diffOnly, idx₁, b₁, idx₂, b₂, delta)` disjointness table once on `pool`.
Strictly forces pure-`Nat` bounding boxes (`mmPool`) and pre-sorted pools (`sPool`) once via CPS,
deciding cross-region pairs in O(1) and overlapping `m = 0` pairs via zero-allocation pure-`Nat` 2-pointer merge-sweep. -/
def checkPrecompDisj (pool : List (List (Nat × ℤ)))
    (disjs : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ)) : Bool :=
  forceNatPoolRevK (pool.map poolToNat) [] fun nPool =>
    forceOptNatPairListRevK (nPool.map poolMinMaxN) [] fun mmPool =>
      forceNatPoolRevK (nPool.map sortPoolEntryN) [] fun sPool =>
        disjs.all fun (m, diffOnly, idx₁, b₁, idx₂, b₂, delta) =>
          if m == 0 then
            match mmPool[idx₁]?, mmPool[idx₂]? with
            | some mm₁, some mm₂ =>
              if checkBoundsDisj32N mm₁ mm₂ b₁ b₂ delta then true
              else
                match sPool[idx₁]?, sPool[idx₂]? with
                | some xs₁, some xs₂ => checkPureTidN diffOnly b₁ b₂ xs₁ xs₂ delta
                | _, _ => false
            | _, _ => false
          else
            match pool[idx₁]?, pool[idx₂]? with
            | some vs₁, some vs₂ => diffOnly && delta == 0 && checkPureTidModCached m (some vs₁) (some vs₂) b₁ b₂
            | _, _ => false

theorem zip_mem_of_getElem? {α β : Type} {xs : List α} {ys : List β} {i : Nat} {a : α} {b : β}
    (hx : xs[i]? = some a) (hy : ys[i]? = some b) : (a, b) ∈ List.zip xs ys := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases i with
      | zero =>
        simp at hx hy; subst hx; subst hy; exact List.mem_cons_self ..
      | succ i =>
        simp only [List.getElem?_cons_succ] at hx hy
        exact List.mem_cons_of_mem _ (ih hx hy)

private theorem precompBarIdxs_get {S : DrfSummary} {barIdxs : List (Option (List Nat))}
    (h : checkPrecompBarIdxs S barIdxs = true) {g : Nat} {grp : SyncGroupSummary} {idxs : List Nat}
    (hg : S.sync.groups[g]? = some grp) (hi : barIdxs[g]? = some (some idxs)) :
    topBar0SkelPlaced S.sync.ntid grp.items = some (skelFromIdxs grp.items idxs) := by
  unfold checkPrecompBarIdxs at h
  simp only [Bool.and_eq_true] at h
  have hm := List.all_eq_true.mp h.2 (grp, some idxs) (zip_mem_of_getElem? hg hi)
  cases hsk : topBar0SkelPlaced S.sync.ntid grp.items with
  | none => rw [hsk] at hm; cases hm
  | some sk =>
    rw [hsk] at hm
    have heq := barSkelEq_iff.mp hm
    subst heq; rfl

theorem precompIntervals_get {S : DrfSummary} {ivs : List (Option (ℤ × ℤ))}
    (h : checkPrecompIntervals S ivs = true) {i : Nat} {a : SharedAccessSummary} {iv : ℤ × ℤ}
    (ha : S.sharedAccesses[i]? = some a) (hiv : ivs[i]? = some (some iv)) :
    accessInterval S a = some iv := by
  unfold checkPrecompIntervals at h
  simp only [Bool.and_eq_true] at h
  have hm := List.all_eq_true.mp h.2 (a, some iv) (zip_mem_of_getElem? ha hiv)
  exact beq_iff_eq.mp hm

private theorem precompPureAddrs_get {S : DrfSummary} {pool : List (List (Nat × ℤ))}
    {pureReps : List (Nat × Nat)} {pureRefs : List (Option (ℤ × Nat))}
    (h : checkPrecompPureAddrs S pool pureReps pureRefs = true)
    {i pIdx : Nat} {off : ℤ} {a : SharedAccessSummary}
    (ha : S.sharedAccesses[i]? = some a) (href : pureRefs[i]? = some (some (off, pIdx))) :
    ∃ core vs, splitOffset32 1 0 16 a.addr = (off, core) ∧ pool[pIdx]? = some vs ∧
      evalPureAcc S.ntid a core = some vs := by
  unfold checkPrecompPureAddrs at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hreps, _⟩, hall⟩ := h
  have hm := List.all_eq_true.mp hall (a, some (off, pIdx)) (zip_mem_of_getElem? ha href)
  dsimp only at hm
  cases hsp : splitOffset32 1 0 16 a.addr with
  | mk off' core =>
    rw [hsp] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hoffEq, hany⟩ := hm; subst hoffEq
    obtain ⟨⟨rIdx, pIdx'⟩, hrMem, hrOk⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hrOk
    obtain ⟨hpEq, hmatch⟩ := hrOk; subst hpEq
    have hrepOk := List.all_eq_true.mp hreps (rIdx, pIdx') hrMem
    cases har : S.sharedAccesses[rIdx]? with
    | none => rw [har] at hmatch; cases hmatch
    | some a_r =>
      rw [har] at hmatch hrepOk; dsimp only at hmatch hrepOk
      cases hspr : splitOffset32 1 0 16 a_r.addr with
      | mk off_r core_r =>
        rw [hspr] at hmatch; dsimp only at hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        have hpartsEq : a.parts = a_r.parts := hmatch.1.1
        have hcoreEq : core = core_r := (symTermEq_iff _ _).mp hmatch.1.2
        have htidsEq : activeTids S.ntid a.guard = activeTids S.ntid a_r.guard :=
          activeTids_eq_of_leaves hmatch.2
        cases hpl : pool[pIdx']? with
        | none => rw [hpl] at hrepOk; cases hrepOk
        | some vs =>
          rw [hpl] at hrepOk; dsimp only at hrepOk
          rw [hspr] at hrepOk; dsimp only at hrepOk
          refine ⟨core, vs, rfl, rfl, ?_⟩
          have hrepEq : evalPureAcc S.ntid a_r core_r = some vs := beq_iff_eq.mp hrepOk
          unfold evalPureAcc at hrepEq ⊢
          rw [hpartsEq, hcoreEq, htidsEq]
          exact hrepEq

theorem precompModAddrs_get {S : DrfSummary} {pool : List (List (Nat × ℤ))}
    {modReps : List (Nat × ℤ × Nat × Nat)} {mods : List (List (Nat × Nat))}
    (h : checkPrecompModAddrs S pool modReps mods = true)
    {i m pIdx : Nat} {a : SharedAccessSummary} {ms : List (Nat × Nat)}
    (ha : S.sharedAccesses[i]? = some a) (hms : mods[i]? = some ms) (hmMem : (m, pIdx) ∈ ms) :
    ∃ off core vs, 0 < m ∧ 4294967296 % m = 0 ∧ splitOffset32 1 0 16 a.addr = (off, core) ∧
      pool[pIdx]? = some vs ∧
      evalTidList (fun t => (evalPureTidModGo 64 m t core).map fun r => (r + off % (m : ℤ)) % (m : ℤ))
        (activeTids S.ntid a.guard) = some vs := by
  unfold checkPrecompModAddrs at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hreps, _⟩, hall⟩ := h
  have hm1 := List.all_eq_true.mp hall (a, ms) (zip_mem_of_getElem? ha hms)
  have hm2 := List.all_eq_true.mp hm1 (m, pIdx) hmMem
  dsimp only at hm2
  cases hsp : splitOffset32 1 0 16 a.addr with
  | mk off core =>
    rw [hsp] at hm2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
    obtain ⟨hmPos, hany⟩ := hm2
    obtain ⟨⟨m', oMod, rIdx, pIdx'⟩, hrMem, hrOk⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hrOk
    obtain ⟨⟨⟨hmEq, hpEq⟩, hoEq⟩, hmatch⟩ := hrOk
    subst hmEq; subst hpEq; subst hoEq
    have hrepOk := List.all_eq_true.mp hreps (m', off % (m' : ℤ), rIdx, pIdx') hrMem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrepOk
    obtain ⟨⟨_, hdvd⟩, hrepBody⟩ := hrepOk
    cases har : S.sharedAccesses[rIdx]? with
    | none => rw [har] at hmatch; cases hmatch
    | some a_r =>
      rw [har] at hmatch hrepBody; dsimp only at hmatch hrepBody
      cases hspr : splitOffset32 1 0 16 a_r.addr with
      | mk off_r core_r =>
        rw [hspr] at hmatch; dsimp only at hmatch
        simp only [Bool.and_eq_true] at hmatch
        have hcoreEq : core = core_r := (symTermEq_iff _ _).mp hmatch.1
        have htidsEq : activeTids S.ntid a.guard = activeTids S.ntid a_r.guard :=
          activeTids_eq_of_leaves hmatch.2
        cases hpl : pool[pIdx']? with
        | none => rw [hpl] at hrepBody; cases hrepBody
        | some vs =>
          rw [hpl] at hrepBody; dsimp only at hrepBody
          rw [hspr, activeTidsFast_eq_activeTids] at hrepBody; dsimp only at hrepBody
          exact ⟨off, core, vs, hmPos, hdvd, rfl, rfl, by rw [hcoreEq, htidsEq]; exact beq_iff_eq.mp hrepBody⟩

theorem precompDisj_pure_get {pool : List (List (Nat × ℤ))}
    {disjs : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ)}
    (h : checkPrecompDisj pool disjs = true) {diffOnly : Bool} {idx₁ b₁ idx₂ b₂ : Nat} {delta : ℤ}
    {vs₁ vs₂ : List (Nat × ℤ)}
    (hmem : (0, diffOnly, idx₁, b₁, idx₂, b₂, delta) ∈ disjs)
    (hp₁ : pool[idx₁]? = some vs₁) (hp₂ : pool[idx₂]? = some vs₂) :
    ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (diffOnly = true → k₁ ≠ k₂) →
      DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂ := by
  unfold checkPrecompDisj at h
  rw [forceNatPoolRevK_eq, forceOptNatPairListRevK_eq, forceNatPoolRevK_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  have hm := List.all_eq_true.mp h (0, diffOnly, idx₁, b₁, idx₂, b₂, delta) hmem
  simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_map, hp₁, hp₂, Option.map_some] at hm
  split_ifs at hm with hbb
  · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _
    exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
  · exact checkPureTidN_sound hm

theorem precompDisj_mod_get {pool : List (List (Nat × ℤ))}
    {disjs : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ)}
    (h : checkPrecompDisj pool disjs = true) {m idx₁ b₁ idx₂ b₂ : Nat}
    {vs₁ vs₂ : List (Nat × ℤ)} (hm0 : m ≠ 0)
    (hmem : (m, true, idx₁, b₁, idx₂, b₂, 0) ∈ disjs)
    (hp₁ : pool[idx₁]? = some vs₁) (hp₂ : pool[idx₂]? = some vs₂) :
    checkPureTidModCached m (some vs₁) (some vs₂) b₁ b₂ = true := by
  unfold checkPrecompDisj at h
  rw [forceNatPoolRevK_eq, forceOptNatPairListRevK_eq, forceNatPoolRevK_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  have hm := List.all_eq_true.mp h (m, true, idx₁, b₁, idx₂, b₂, 0) hmem
  have hne : (m == 0) = false := beq_false_of_ne hm0
  simpa [hp₁, hp₂, hne] using hm

/-- Whether every node of a `SymDag` uses only pure integer operations and `tid`/`accessPart`. -/
def dagNodePureInt : SymDagNode → Bool
  | .const _ => true
  | .var .tid | .var .accessPart => true
  | .var _ => false
  | .unknown => false
  | .app1 f _ => isPureIntFn1 f
  | .app2 f _ _ => isPureIntFn2 f
  | .app3 .selp _ _ _ => true
  | .app3 f _ _ _ => isPureIntFn3 f

/-- Pure integer `SymTerm` predicate matching `dagNodePureInt`. -/
def isPureTidPartTerm : SymTerm → Bool
  | .const _ => true
  | .var .tid | .var .accessPart => true
  | .var _ => false
  | .unknown => false
  | .app1 f a => isPureIntFn1 f && isPureTidPartTerm a
  | .app2 f a b => isPureIntFn2 f && isPureTidPartTerm a && isPureTidPartTerm b
  | .app3 .selp c a b => isPureTidPartTerm c && isPureTidPartTerm a && isPureTidPartTerm b
  | .app3 f a b c => isPureIntFn3 f && isPureTidPartTerm a && isPureTidPartTerm b && isPureTidPartTerm c

theorem evalInt_of_symTerm_eval_pure {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t p : Nat}
    (htid : env .tid = some (.int t)) (hpart : env .accessPart = some (.int p)) :
    ∀ {e : SymTerm} {z : ℤ}, isPureTidPartTerm e = true → e.eval (tpIntEnv t p) = some z →
      evalInt env M₀ e = some z := by
  intro e
  induction e with
  | const c =>
    intro z _ h; simp only [SymTerm.eval, Option.some.injEq] at h; subst h; rfl
  | var v =>
    intro z hp h
    cases v with
    | tid =>
      simp only [SymTerm.eval, tpIntEnv, Option.some.injEq] at h; subst h
      simp [evalInt, SymTerm.evalVal, htid]
    | accessPart =>
      simp only [SymTerm.eval, tpIntEnv, Option.some.injEq] at h; subst h
      simp [evalInt, SymTerm.evalVal, hpart]
    | _ => cases hp
  | unknown => intro _ hp; cases hp
  | app1 f a iha =>
    intro z hp h
    simp only [isPureTidPartTerm, Bool.and_eq_true] at hp
    simp only [SymTerm.eval, Option.bind_eq_bind] at h
    cases ha : a.eval (tpIntEnv t p) with
    | none => rw [ha] at h; cases h
    | some x =>
      rw [ha] at h; simp only [Option.bind_some] at h
      have hni : ∀ w, f ≠ .initCell w := by intro w rfl; cases hp.1
      rw [Fn1.evalIn_of_ne _ hni] at h
      have hax := iha hp.2 ha
      unfold evalInt at hax ⊢
      cases hva : a.evalVal env M₀ with
      | none => rw [hva] at hax; cases hax
      | some va =>
        rw [hva] at hax
        cases va with
        | int vx =>
          simp only [Option.some.injEq] at hax; subst hax
          simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
            fn1_evalVal_pureInt M₀ hp.1 vx, h]; rfl
        | num _ _ | pair _ _ => cases hax
  | app2 f a b iha ihb =>
    intro z hp h
    simp only [isPureTidPartTerm, Bool.and_eq_true] at hp
    simp only [SymTerm.eval, Option.bind_eq_bind] at h
    cases ha : a.eval (tpIntEnv t p) with
    | none => rw [ha] at h; cases h
    | some x =>
      cases hb : b.eval (tpIntEnv t p) with
      | none => rw [ha, hb] at h; cases h
      | some y =>
        rw [ha, hb] at h; simp only [Option.bind_some] at h
        have hax := iha hp.1.2 ha; have hby := ihb hp.2 hb
        unfold evalInt at hax hby ⊢
        cases hva : a.evalVal env M₀ with
        | none => rw [hva] at hax; cases hax
        | some va =>
          rw [hva] at hax
          cases va with
          | int vx =>
            simp only [Option.some.injEq] at hax; subst hax
            cases hvb : b.evalVal env M₀ with
            | none => rw [hvb] at hby; cases hby
            | some vb =>
              rw [hvb] at hby
              cases vb with
              | int vy =>
                simp only [Option.some.injEq] at hby; subst hby
                simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                  fn2_evalVal_pureInt env M₀ hp.1.1 vx vy, h]; rfl
              | num _ _ | pair _ _ => cases hby
          | num _ _ | pair _ _ => cases hax
  | app3 f a b c iha ihb ihc =>
    intro z hp h
    cases f with
    | selp =>
      simp only [isPureTidPartTerm, Bool.and_eq_true] at hp
      simp only [SymTerm.eval, Option.bind_eq_bind] at h
      cases hc : a.eval (tpIntEnv t p) with
      | none => rw [hc] at h; cases h
      | some cv =>
        rw [hc] at h; simp only [Option.bind_some] at h
        have hca := iha hp.1.1 hc
        unfold evalInt at hca ⊢
        cases hva : a.evalVal env M₀ with
        | none => rw [hva] at hca; cases hca
        | some va =>
          rw [hva] at hca
          cases va with
          | int vcv =>
            simp only [Option.some.injEq] at hca; subst hca
            by_cases h1 : vcv = 1
            · subst h1
              simp only [↓reduceIte] at h
              have hres := ihb hp.1.2 h
              unfold evalInt at hres
              simpa [SymTerm.evalVal, hva] using hres
            · simp only [h1, ↓reduceIte] at h
              have hres := ihc hp.2 h
              unfold evalInt at hres
              simp [SymTerm.evalVal, hva, h1, hres]
          | num _ _ | pair _ _ => cases hca
    | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | substHoles _ =>
      simp [isPureTidPartTerm, isPureIntFn3] at hp
    | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [isPureTidPartTerm, Bool.and_eq_true] at hp
      simp only [SymTerm.eval, Option.bind_eq_bind] at h
      cases ha : a.eval (tpIntEnv t p) with
      | none => rw [ha] at h; cases h
      | some x =>
        cases hb : b.eval (tpIntEnv t p) with
        | none => rw [ha, hb] at h; cases h
        | some y =>
          cases hc : c.eval (tpIntEnv t p) with
          | none => rw [ha, hb, hc] at h; cases h
          | some w =>
            rw [ha, hb, hc] at h; simp only [Option.bind_some] at h
            have hax := iha hp.1.1.2 ha; have hby := ihb hp.1.2 hb; have hcw := ihc hp.2 hc
            unfold evalInt at hax hby hcw ⊢
            cases hva : a.evalVal env M₀ with
            | none => rw [hva] at hax; cases hax
            | some va =>
              rw [hva] at hax
              cases va with
              | int vx =>
                simp only [Option.some.injEq] at hax; subst hax
                cases hvb : b.evalVal env M₀ with
                | none => rw [hvb] at hby; cases hby
                | some vb =>
                  rw [hvb] at hby
                  cases vb with
                  | int vy =>
                    simp only [Option.some.injEq] at hby; subst hby
                    cases hvc : c.evalVal env M₀ with
                    | none => rw [hvc] at hcw; cases hcw
                    | some vc =>
                      rw [hvc] at hcw
                      cases vc with
                      | int vw =>
                        simp only [Option.some.injEq] at hcw; subst hcw
                        simp only [SymTerm.evalVal, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some,
                          fn3_evalVal_pureInt hp.1.1.1 vx vy vw, h]; rfl
                      | num _ _ | pair _ _ => cases hcw
                  | num _ _ | pair _ _ => cases hby
              | num _ _ | pair _ _ => cases hax

/-- O(1) pure-`Nat` lockstep cursor over a vectorized `SymDag.NVecVal` (`scalar` or `vec`). -/
def ncursorOf : SymDag.NVecVal → Option (Sum Nat (List Nat))
  | .scalar n => some (.inl n)
  | .vec xs => some (.inr xs)
  | _ => none

def ncursorGet : Sum Nat (List Nat) → Nat → Option Nat
  | .inl n, _ => some n
  | .inr xs, d => xs[d]?

def ncursorPop : Sum Nat (List Nat) → Option (Nat × Sum Nat (List Nat))
  | .inl n => some (n, .inl n)
  | .inr (x :: xs) => some (x, .inr xs)
  | .inr [] => none

def ncursorSkip : Sum Nat (List Nat) → Option (Sum Nat (List Nat))
  | .inl n => some (.inl n)
  | .inr (_ :: xs) => some (.inr xs)
  | .inr [] => none

def ncursorsOfList : List SymDag.NVecVal → Option (List (Sum Nat (List Nat)))
  | [] => some []
  | v :: vs =>
    match ncursorOf v with
    | none => none
    | some c => (ncursorsOfList vs).map (c :: ·)

def checkNCursorsMatch (t parts p : Nat) :
    List (Sum Nat (List Nat)) → List (Nat × ℤ) → Option (List (Sum Nat (List Nat)) × List (Nat × ℤ))
  | [], vs => some ([], vs)
  | c :: cs, (k, z') :: rest =>
    match ncursorPop c, z' with
    | some (n, c'), .ofNat zn =>
      if Nat.beq k (Nat.add (Nat.mul t parts) p) && Nat.beq n zn then
        (checkNCursorsMatch t parts (Nat.add p 1) cs rest).map fun (cs', vs') => (c' :: cs', vs')
      else none
    | _, _ => none
  | _ :: _, [] => none

def skipNCursors : List (Sum Nat (List Nat)) → Option (List (Sum Nat (List Nat)))
  | [] => some []
  | c :: cs =>
    match ncursorSkip c with
    | some c' => (skipNCursors cs).map (c' :: ·)
    | none => none

/-- Pure-`Nat` lockstep O(ntid * parts) check matching per-part `NVecVal` cursors against `vs`. -/
def checkNCursorsGo (parts : Nat) :
    Nat → Nat → List Nat → List (Sum Nat (List Nat)) → List (Nat × ℤ) → Bool
  | _, _, [], _, vs => vs.isEmpty
  | 0, _, _ :: _, _, _ => false
  | rem + 1, t, t0 :: ts, cs, vs =>
    if Nat.beq t t0 then
      match checkNCursorsMatch t parts 0 cs vs with
      | some (cs', vs') => checkNCursorsGo parts rem (Nat.add t 1) ts cs' vs'
      | none => false
    else
      match skipNCursors cs with
      | some cs' => checkNCursorsGo parts rem (Nat.add t 1) (t0 :: ts) cs' vs
      | none => false

private def NCursorAt (v : SymDag.NVecVal) (t : Nat) (c : Sum Nat (List Nat)) : Prop :=
  ∀ d, ncursorGet c d = v.atIdx (t + d)

private theorem ncursorOf_at {v : SymDag.NVecVal} {c : Sum Nat (List Nat)} (h : ncursorOf v = some c) :
    NCursorAt v 0 c := by
  cases v with
  | none => cases h
  | negScalar _ => cases h
  | scalar n => simp only [ncursorOf, Option.some.injEq] at h; subst h; intro d; rfl
  | vec xs => simp only [ncursorOf, Option.some.injEq] at h; subst h; intro d; simp [ncursorGet, SymDag.NVecVal.atIdx]

private theorem ncursorPop_at {v : SymDag.NVecVal} {t : Nat} {c c' : Sum Nat (List Nat)} {n : Nat}
    (hat : NCursorAt v t c) (h : ncursorPop c = some (n, c')) :
    v.atIdx t = some n ∧ NCursorAt v (t + 1) c' := by
  cases c with
  | inl n0 =>
    simp only [ncursorPop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by have h0 := hat 0; simpa [ncursorGet] using h0.symm, fun d => ?_⟩
    have h1 := hat (d + 1)
    simpa [ncursorGet, Nat.add_assoc, Nat.add_comm 1 d] using h1
  | inr xs =>
    cases xs with
    | nil => cases h
    | cons x rest =>
      simp only [ncursorPop, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by have h0 := hat 0; simpa [ncursorGet] using h0.symm, fun d => ?_⟩
      have h1 := hat (d + 1)
      simpa [ncursorGet, List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 d] using h1

private theorem ncursorSkip_at {v : SymDag.NVecVal} {t : Nat} {c c' : Sum Nat (List Nat)}
    (hat : NCursorAt v t c) (h : ncursorSkip c = some c') : NCursorAt v (t + 1) c' := by
  cases c with
  | inl n0 =>
    simp only [ncursorSkip, Option.some.injEq] at h; subst h
    intro d; have h1 := hat (d + 1)
    simpa [ncursorGet, Nat.add_assoc, Nat.add_comm 1 d] using h1
  | inr xs =>
    cases xs with
    | nil => cases h
    | cons x rest =>
      simp only [ncursorSkip, Option.some.injEq] at h; subst h
      intro d; have h1 := hat (d + 1)
      simpa [ncursorGet, List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 d] using h1

private theorem ncursorsOfList_sound :
    ∀ {nvs : List SymDag.NVecVal} {cs : List (Sum Nat (List Nat))},
      ncursorsOfList nvs = some cs →
      cs.length = nvs.length ∧
      ∀ (idx : Nat) v c, nvs[idx]? = some v → cs[idx]? = some c → NCursorAt v 0 c
  | [], cs, h => by
    simp only [ncursorsOfList, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ _ hv => by simp at hv⟩
  | v0 :: vs, cs, h => by
    unfold ncursorsOfList at h
    cases hc : ncursorOf v0 with
    | none => rw [hc] at h; cases h
    | some c0 =>
      rw [hc] at h
      cases hrec : ncursorsOfList vs with
      | none => rw [hrec] at h; cases h
      | some cs' =>
        rw [hrec] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hlen, hat'⟩ := ncursorsOfList_sound hrec
        refine ⟨by simp [hlen], ?_⟩
        intro idx v c hv hcg
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hcg
          subst hv; subst hcg; exact ncursorOf_at hc
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hv hcg
          exact hat' idx' v c hv hcg

private theorem skipNCursors_sound {t : Nat} :
    ∀ {nvs : List SymDag.NVecVal} {cs cs' : List (Sum Nat (List Nat))},
      cs.length = nvs.length →
      (∀ (idx : Nat) v c, nvs[idx]? = some v → cs[idx]? = some c → NCursorAt v t c) →
      skipNCursors cs = some cs' →
      cs'.length = nvs.length ∧
      ∀ (idx : Nat) v c', nvs[idx]? = some v → cs'[idx]? = some c' → NCursorAt v (t + 1) c'
  | [], [], cs', _, _, h => by
    simp only [skipNCursors, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ _ hv => by simp at hv⟩
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | v0 :: vs, c0 :: cs, cs', hlen, hat, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold skipNCursors at h
    cases hs : ncursorSkip c0 with
    | none => rw [hs] at h; cases h
    | some c0' =>
      rw [hs] at h
      cases hrec : skipNCursors cs with
      | none => rw [hrec] at h; cases h
      | some cs1 =>
        rw [hrec] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have hrecS := skipNCursors_sound hlen (fun idx v c hv hc => hat (idx + 1) v c hv hc) hrec
        refine ⟨by simp [hrecS.1], ?_⟩
        intro idx v c' hv hc'
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hc'; subst hv; subst hc'
          exact ncursorSkip_at (hat 0 v0 c0 rfl rfl) hs
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hv hc'
          exact hrecS.2 idx' v c' hv hc'

private theorem checkNCursorsMatch_sound {t parts : Nat} :
    ∀ {base : Nat} {nvs : List SymDag.NVecVal} {cs cs' : List (Sum Nat (List Nat))} {vs vs' : List (Nat × ℤ)},
      cs.length = nvs.length →
      (∀ (idx : Nat) v c, nvs[idx]? = some v → cs[idx]? = some c → NCursorAt v t c) →
      checkNCursorsMatch t parts base cs vs = some (cs', vs') →
      cs'.length = nvs.length ∧
      (∀ (idx : Nat) v c', nvs[idx]? = some v → cs'[idx]? = some c' → NCursorAt v (t + 1) c') ∧
      (∀ x, x ∈ vs' → x ∈ vs) ∧
      (∀ (idx : Nat) v, nvs[idx]? = some v → ∃ n, v.atIdx t = some n ∧ (t * parts + (base + idx), (n : ℤ)) ∈ vs)
  | _, [], [], cs', vs, vs', _, _, h => by
    simp only [checkNCursorsMatch, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ _ hv => by simp at hv, fun _ hx => hx, fun _ _ hv => by simp at hv⟩
  | _, [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | _, _ :: _, _ :: _, _, [], _, _, _, h => by simp [checkNCursorsMatch] at h
  | base, v0 :: vs_nv, c0 :: cs, cs', (k0, z0) :: rest, vs', hlen, hat, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold checkNCursorsMatch at h
    cases hp : ncursorPop c0 with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨n, c0'⟩
      cases z0 with
      | negSucc _ => rw [hp] at h; cases h
      | ofNat zn =>
        rw [hp] at h; dsimp only at h
        split_ifs at h with hcond
        · simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
          obtain ⟨hkEq, hnEq⟩ := hcond
          cases hrec : checkNCursorsMatch t parts (base + 1) cs rest with
          | none => rw [hrec] at h; cases h
          | some res =>
            rcases res with ⟨cs1, vs1⟩
            rw [hrec] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hpop := ncursorPop_at (hat 0 v0 c0 rfl rfl) hp
            obtain ⟨hlen1, hat1, hsub1, hmatch1⟩ :=
              checkNCursorsMatch_sound hlen (fun idx v c hv hc => hat (idx + 1) v c hv hc) hrec
            refine ⟨by simp [hlen1], ?_, fun x hx => List.mem_cons_of_mem _ (hsub1 x hx), ?_⟩
            · intro idx v c' hv hc'
              cases idx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hc'; subst hv; subst hc'
                exact hpop.2
              | succ idx' =>
                simp only [List.getElem?_cons_succ] at hv hc'
                exact hat1 idx' v c' hv hc'
            · intro idx v hv
              cases idx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
                have hkEq' : k0 = t * parts + base := hkEq
                exact ⟨n, hpop.1, by rw [Nat.add_zero, ← hkEq', hnEq]; exact List.mem_cons_self⟩
              | succ idx' =>
                simp only [List.getElem?_cons_succ] at hv
                obtain ⟨n', hv', hm'⟩ := hmatch1 idx' v hv
                have hadd : base + (idx' + 1) = base + 1 + idx' := by omega
                exact ⟨n', hv', by rw [hadd]; exact List.mem_cons_of_mem _ hm'⟩

private theorem checkNCursorsGo_sound {parts : Nat} {nvs : List SymDag.NVecVal} :
    ∀ {rem t : Nat} {tids : List Nat} {cs : List (Sum Nat (List Nat))} {vs : List (Nat × ℤ)},
      cs.length = nvs.length →
      (∀ (idx : Nat) v c, nvs[idx]? = some v → cs[idx]? = some c → NCursorAt v t c) →
      checkNCursorsGo parts rem t tids cs vs = true →
      ∀ t' ∈ tids, ∀ (p : Nat) v, nvs[p]? = some v → ∃ n, v.atIdx t' = some n ∧ (t' * parts + p, (n : ℤ)) ∈ vs
  | _, _, [], _, _, _, _, _, _, ht', _, _, _ => by cases ht'
  | 0, _, _ :: _, _, _, _, _, h, _, _, _, _, _ => by cases h
  | rem + 1, t, t0 :: ts, cs, vs, hlen, hat, h, t', ht', p, v, hv => by
    unfold checkNCursorsGo at h
    split_ifs at h with hteq
    · have ht0Eq : t = t0 := Nat.beq_eq.mp hteq
      subst ht0Eq
      cases hm : checkNCursorsMatch t parts 0 cs vs with
      | none => rw [hm] at h; cases h
      | some res =>
        rcases res with ⟨cs', vs'⟩
        rw [hm] at h
        obtain ⟨hlen', hat', hsub', hcur⟩ := checkNCursorsMatch_sound hlen hat hm
        rcases List.mem_cons.mp ht' with rfl | hts
        · obtain ⟨n, hvn, hmem⟩ := hcur p v hv
          exact ⟨n, hvn, by simpa using hmem⟩
        · obtain ⟨n, hvn, hmem⟩ := checkNCursorsGo_sound hlen' hat' h t' hts p v hv
          exact ⟨n, hvn, hsub' _ hmem⟩
    · cases hs : skipNCursors cs with
      | none => rw [hs] at h; cases h
      | some cs' =>
        rw [hs] at h
        obtain ⟨hlen', hat'⟩ := skipNCursors_sound hlen hat hs
        exact checkNCursorsGo_sound hlen' hat' h t' ht' p v hv

/-- Strictly evaluate `p = cur .. cur + rem - 1` `NVecTree`s once via CPS (`evalNDagVecIdxK`). -/
def evalNPartTreesK {α : Type} (tidVec : List Nat) (ntid : Nat)
    (partNodes : List (Nat × SymDagNode)) (nonPartTr : SymDag.NVecTree) :
    Nat → Nat → List SymDag.NVecTree → (List SymDag.NVecTree → α) → α
  | _, 0, acc, cont => cont acc.reverse
  | cur, rem + 1, acc, cont =>
    SymDag.evalNDagVecIdxK tidVec ntid cur none partNodes nonPartTr fun tr =>
      evalNPartTreesK tidVec ntid partNodes nonPartTr (Nat.add cur 1) rem (tr :: acc) cont

private theorem evalNPartTreesK_eq {α : Type} (tidVec : List Nat) (ntid : Nat)
    (partNodes : List (Nat × SymDagNode)) (nonPartTr : SymDag.NVecTree) :
    ∀ (cur rem : Nat) (acc : List SymDag.NVecTree) (cont : List SymDag.NVecTree → α),
      evalNPartTreesK tidVec ntid partNodes nonPartTr cur rem acc cont =
        cont (acc.reverse ++ (List.range rem).map fun d =>
          SymDag.evalNDagVecIdx tidVec ntid (cur + d) none partNodes nonPartTr)
  | _, 0, acc, cont => by simp [evalNPartTreesK]
  | cur, rem + 1, acc, cont => by
    unfold evalNPartTreesK
    rw [SymDag.evalNDagVecIdxK_eq, evalNPartTreesK_eq]
    congr 1
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.range_succ_eq_map,
        List.map_cons, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left; intro d _; simp only [Function.comp_apply]; congr 1; change cur + 1 + d = cur + (d + 1); omega

/-- Check `pureRefs` using strictly-forced pure-`Nat` vectorized part-split `SymDag` evaluation
(`evalNDagVecSplitGoK` + `evalNPartTreesK` + `forceTermMapK`) for complex/multi-part representatives
and `evalPureAcc` for remaining small representatives. -/
def checkPrecompPureAddrsDag (S : DrfSummary) (dag : SymDag) (pool : List (List (Nat × ℤ)))
    (dagGroups : List (Nat × List (Nat × Nat × Nat)))
    (pureReps : List (Nat × Nat)) (pureRefs : List (Option (ℤ × Nat))) : Bool :=
  dag.wf && decide (dag.size ≤ 4096) &&
  SymDag.forceTermMapK dag.buildTermMap fun tm =>
  SymDag.forceNatListK (List.range S.ntid) fun tidVec =>
  SymDag.forceNatK (dagGroups.foldl (fun acc (ancIdx, _) =>
    match S.sharedAccesses[ancIdx]? with | some a => max acc a.parts | none => acc) 0) fun maxParts =>
  SymDag.evalNDagVecSplitGoK tidVec S.ntid (SymDag.zipIdxDag dag.toList 0) .empty .empty [] fun nonPartTr partNodes =>
  evalNPartTreesK tidVec S.ntid partNodes nonPartTr 0 maxParts [] fun trs =>
    dagGroups.all (fun (anchorIdx, entries) =>
      match S.sharedAccesses[anchorIdx]? with
      | none => false
      | some anchor =>
        let tids := activeTidsFast S.ntid anchor.guard
        decide (anchor.parts ≤ trs.length) &&
        entries.all fun (rIdx, dagRoot, pIdx) =>
          decide (dagRoot < dag.size) && decide (pIdx < pool.length) &&
          match S.sharedAccesses[rIdx]?, pool[pIdx]? with
          | some a_r, some vs =>
            let (_, core_r) := splitOffset32 1 0 16 a_r.addr
            a_r.parts == anchor.parts &&
            symTermListEq (pureTidLeaves a_r.guard) (pureTidLeaves anchor.guard) &&
            isPureTidPartTerm core_r &&
            symTermEq (SymDag.termMapGet dag.size tm dagRoot) core_r &&
            match ncursorsOfList ((trs.take anchor.parts).map fun tr => SymDag.nvtGet 12 tr dagRoot) with
            | some cs => checkNCursorsGo anchor.parts S.ntid 0 tids cs vs
            | none => false
          | _, _ => false) &&
    pureReps.all (fun (rIdx, pIdx) =>
      match S.sharedAccesses[rIdx]?, pool[pIdx]? with
      | some a_r, some vs =>
        let (_, core_r) := splitOffset32 1 0 16 a_r.addr
        evalPureAcc S.ntid a_r core_r == some vs
      | _, _ => false) &&
    pureRefs.length == S.sharedAccesses.length &&
    let allReps : List (Nat × Nat) := pureReps ++ dagGroups.flatMap (fun (_, es) => es.map fun (r, _, p) => (r, p))
    (List.zip S.sharedAccesses pureRefs).all fun (a, ref?) =>
      match ref? with
      | none => true
      | some (off, pIdx) =>
        let (off', core) := splitOffset32 1 0 16 a.addr
        off == off' &&
        allReps.any fun (rIdx, pIdx') =>
          pIdx' == pIdx &&
          match S.sharedAccesses[rIdx]? with
          | some a_r =>
            let (_, core_r) := splitOffset32 1 0 16 a_r.addr
            a.parts == a_r.parts && symTermEq core core_r && symTermListEq (pureTidLeaves a.guard) (pureTidLeaves a_r.guard)
          | none => false

/-- Abstract specification satisfied by both `checkPrecompPureAddrs` and `checkPrecompPureAddrsDag`. -/
def PureAddrsSpec (S : DrfSummary) (pool : List (List (Nat × ℤ)))
    (pureRefs : List (Option (ℤ × Nat))) : Prop :=
  pureRefs.length = S.sharedAccesses.length ∧
  ∀ {i pIdx : Nat} {off : ℤ} {a : SharedAccessSummary},
    S.sharedAccesses[i]? = some a → pureRefs[i]? = some (some (off, pIdx)) →
    ∃ core vs, splitOffset32 1 0 16 a.addr = (off, core) ∧ pool[pIdx]? = some vs ∧
      ∀ (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal) (t p : Nat) (it : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a t p it →
        ∃ z, evalInt (accessValEnv cuts L cid t p it) M₀ core = some z ∧ (t * a.parts + p, z) ∈ vs

theorem pureAddrsSpec_of_check {S : DrfSummary} {pool : List (List (Nat × ℤ))}
    {pureReps : List (Nat × Nat)} {pureRefs : List (Option (ℤ × Nat))}
    (h : checkPrecompPureAddrs S pool pureReps pureRefs = true) :
    PureAddrsSpec (𝕜 := 𝕜) S pool pureRefs := by
  refine ⟨by unfold checkPrecompPureAddrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2, ?_⟩
  intro i pIdx off a ha href
  obtain ⟨core, vs, hsp, hpool, hev⟩ := precompPureAddrs_get h ha href
  exact ⟨core, vs, hsp, hpool, fun L cid M₀ cuts t p it hocc => evalPureAcc_mem hocc hev⟩

theorem pureAddrsSpec_of_checkDag {S : DrfSummary} {dag : SymDag}
    {pool : List (List (Nat × ℤ))} {dagGroups : List (Nat × List (Nat × Nat × Nat))}
    {pureReps : List (Nat × Nat)} {pureRefs : List (Option (ℤ × Nat))}
    (h : checkPrecompPureAddrsDag S dag pool dagGroups pureReps pureRefs = true) :
    PureAddrsSpec (𝕜 := 𝕜) S pool pureRefs := by
  unfold checkPrecompPureAddrsDag at h
  rw [SymDag.forceTermMapK_eq, SymDag.forceNatListK_eq, SymDag.forceNatK_eq,
      SymDag.evalNDagVecSplitGoK_eq, evalNPartTreesK_eq] at h
  dsimp only at h
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hwf, hsz⟩, ⟨⟨⟨hdagG, hreps⟩, hlen⟩, hall⟩⟩ := h
  set maxParts : Nat := dagGroups.foldl (fun acc (ancIdx, _) =>
    match S.sharedAccesses[ancIdx]? with | some a => max acc a.parts | none => acc) 0
  set splitRes := SymDag.evalNDagVecSplitGo (List.range S.ntid) S.ntid (SymDag.zipIdxDag dag.toList 0) .empty .empty []
  set trs : List SymDag.NVecTree :=
    (List.range maxParts).map fun d =>
      SymDag.evalNDagVecIdx (List.range S.ntid) S.ntid d none splitRes.2 splitRes.1
  have hzipMem : ∀ p ∈ SymDag.zipIdxDag dag.toList 0, p.1 < 4096 ∧ dag[p.1]? = some p.2 :=
    SymDag.zipIdxDag_mem dag dag.toList 0 (fun k _ => by simp [Array.getElem?_toList]) (by simpa using hsz)
  have hsplitS := SymDag.evalNDagVecSplitGo_sound (ntid := S.ntid) hwf (SymDag.zipIdxDag dag.toList 0)
    .empty .empty [] hzipMem (fun _ hm => by cases hm)
    (fun r _ => by show (SymDag.NVecVal.none).wfLen S.ntid; trivial)
    (fun _ _ _ _ r _ => by show (SymDag.NVecVal.none).validAt _ _; trivial)
  refine ⟨hlen, ?_⟩
  intro i pIdx off a ha href
  have hm := List.all_eq_true.mp hall (a, some (off, pIdx)) (zip_mem_of_getElem? ha href)
  dsimp only at hm
  cases hsp : splitOffset32 1 0 16 a.addr with
  | mk off' core =>
    rw [hsp] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hoffEq, hany⟩ := hm; subst hoffEq
    obtain ⟨⟨rIdx, pIdx'⟩, hrMem, hrOk⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hrOk
    obtain ⟨hpEq, hmatch⟩ := hrOk; subst hpEq
    cases har : S.sharedAccesses[rIdx]? with
    | none => rw [har] at hmatch; cases hmatch
    | some a_r =>
      rw [har] at hmatch; dsimp only at hmatch
      cases hspr : splitOffset32 1 0 16 a_r.addr with
      | mk off_r core_r =>
        rw [hspr] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        have hpartsEq : a.parts = a_r.parts := hmatch.1.1
        have hcoreEq : core = core_r := (symTermEq_iff _ _).mp hmatch.1.2
        have htidsEq : activeTids S.ntid a.guard = activeTids S.ntid a_r.guard :=
          activeTids_eq_of_leaves hmatch.2
        rcases List.mem_append.mp hrMem with hInPure | hInDag
        · have hrepOk := List.all_eq_true.mp hreps (rIdx, pIdx') hInPure
          rw [har] at hrepOk; dsimp only at hrepOk
          cases hpl : pool[pIdx']? with
          | none => rw [hpl] at hrepOk; cases hrepOk
          | some vs =>
            rw [hpl] at hrepOk; dsimp only at hrepOk; rw [hspr] at hrepOk; dsimp only at hrepOk
            have hrepEq : evalPureAcc S.ntid a_r core_r = some vs := beq_iff_eq.mp hrepOk
            refine ⟨core, vs, rfl, rfl, ?_⟩
            intro L cid M₀ cuts t p it hocc
            have hevA : evalPureAcc S.ntid a core = some vs := by
              unfold evalPureAcc at hrepEq ⊢; rw [hpartsEq, hcoreEq, htidsEq]; exact hrepEq
            exact evalPureAcc_mem hocc hevA
        · obtain ⟨⟨anchorIdx, entries⟩, hgMem, hInE⟩ := List.mem_flatMap.mp hInDag
          obtain ⟨⟨rIdx', dagRoot, pIdx''⟩, heMem, hpairEq⟩ := List.mem_map.mp hInE
          dsimp only at heMem hpairEq
          injection hpairEq with hrEq hpEq2
          rw [hrEq, hpEq2] at heMem
          have hgOk := List.all_eq_true.mp hdagG (anchorIdx, entries) hgMem
          cases hanc : S.sharedAccesses[anchorIdx]? with
          | none => rw [hanc] at hgOk; cases hgOk
          | some anchor =>
            rw [hanc] at hgOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hgOk
            obtain ⟨hpartsLe, heAll⟩ := hgOk
            have heOk := List.all_eq_true.mp heAll (rIdx, dagRoot, pIdx') heMem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at heOk
            obtain ⟨⟨hrootLt, hpLt⟩, hbody⟩ := heOk
            have hpoolGet : pool[pIdx']? = some (pool[pIdx']'hpLt) := List.getElem?_eq_getElem hpLt
            rw [har, hpoolGet] at hbody; dsimp only at hbody; rw [hspr] at hbody
            simp only [Bool.and_eq_true, beq_iff_eq] at hbody
            obtain ⟨⟨⟨⟨hpartsAnc, hleavesAnc⟩, hpureT⟩, htermEq⟩, hcurMatch⟩ := hbody
            cases hcs : ncursorsOfList ((trs.take anchor.parts).map fun tr => SymDag.nvtGet 12 tr dagRoot) with
            | none => rw [hcs] at hcurMatch; cases hcurMatch
            | some cs =>
              rw [hcs] at hcurMatch
              obtain ⟨hcsLen, hcsAt⟩ := ncursorsOfList_sound hcs
              have htidsAnc : activeTids S.ntid a.guard = activeTids S.ntid anchor.guard := by
                rw [htidsEq]; exact activeTids_eq_of_leaves hleavesAnc
              refine ⟨core, pool[pIdx']'hpLt, rfl, hpoolGet, ?_⟩
              intro L cid M₀ cuts t p it hocc
              have htMem : t ∈ activeTidsFast S.ntid anchor.guard := by
                rw [activeTidsFast_eq_activeTids, ← htidsAnc]; exact mem_activeTids_of_active hocc
              have htLt : t < S.ntid := hocc.1
              have hpLtAnc : p < anchor.parts := by have := hocc.2.1; omega
              have hpLtMax : p < maxParts := by
                have htrsLen : trs.length = maxParts := by simp [trs]
                omega
              have htrsGet : trs[p]? = some (SymDag.evalNDagVecIdx (List.range S.ntid) S.ntid p none splitRes.2 splitRes.1) := by
                simp [trs, List.getElem?_map, List.getElem?_range hpLtMax]
              have hnvsGet : ((trs.take anchor.parts).map fun tr => SymDag.nvtGet 12 tr dagRoot)[p]? =
                  some (SymDag.nvtGet 12 (SymDag.evalNDagVecIdx (List.range S.ntid) S.ntid p none splitRes.2 splitRes.1) dagRoot) := by
                rw [List.getElem?_map, List.getElem?_take_of_lt hpLtAnc, htrsGet]; rfl
              obtain ⟨n, hatN, hMemVs0⟩ := checkNCursorsGo_sound hcsLen hcsAt hcurMatch t htMem p _ hnvsGet
              have hidxS := SymDag.evalNDagVecIdx_sound (ntid := S.ntid) (pVal := p) (bVal? := none)
                hwf splitRes.2 splitRes.1 hsplitS.1 hsplitS.2.1 (hsplitS.2.2 p none)
              have hvalid := hidxS.2 t htLt dagRoot (by omega)
              have hdagEval := (SymDag.NVecVal.validAt_atIdx hvalid hatN).2
              have hdagEval' : (dag.eval (tpIntEnv t p))[dagRoot]?.join = some (n : ℤ) := by
                convert hdagEval using 3
                congr 1; funext v; cases v <;> rfl
              rw [SymDag.eval_eq_symTerm_eval hwf (tpIntEnv t p) dagRoot hrootLt] at hdagEval'
              have htermEq' : dag.termAt dagRoot = core := by
                rw [hcoreEq, ← SymDag.termMapGet_eq_termAt dag dagRoot]
                exact (symTermEq_iff _ _).mp htermEq
              rw [htermEq'] at hdagEval'
              have hEvInt : evalInt (accessValEnv cuts L cid t p it) M₀ core = some (n : ℤ) :=
                evalInt_of_symTerm_eval_pure rfl rfl (by rwa [hcoreEq]) hdagEval'
              have hpa : a.parts = anchor.parts := by omega
              have hMemVs : (t * a.parts + p, (n : ℤ)) ∈ pool[pIdx']'hpLt := by rwa [hpa]
              exact ⟨(n : ℤ), hEvInt, hMemVs⟩

/-- Abstract interval specification satisfied by both `checkPrecompIntervals` and `checkPrecompIntervalsDag`. -/
def IntervalsSpec (S : DrfSummary) (ivs : List (Option (ℤ × ℤ))) : Prop :=
  ivs.length = S.sharedAccesses.length ∧
  ∀ {i : Nat} {a : SharedAccessSummary} {lo hi : ℤ},
    S.sharedAccesses[i]? = some a → ivs[i]? = some (some (lo, hi)) →
    0 ≤ lo → hi < 4294967296 →
    ∀ (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal) (t p : Nat) (it : List (Nat × Nat)),
      S.ntid = S.sync.ntid →
      cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
      S.sync.CutValSatisfies L M₀ cuts →
      S.ActiveSharedOcc L cid M₀ cuts a t p it →
      ∀ addr, evalInt (accessValEnv cuts L cid t p it) M₀ a.addr = some addr →
        lo ≤ addr % 4294967296 ∧ addr % 4294967296 ≤ hi

theorem intervalsSpec_of_check {S : DrfSummary} {ivs : List (Option (ℤ × ℤ))}
    (h : checkPrecompIntervals S ivs = true) : IntervalsSpec (𝕜 := 𝕜) S ivs := by
  have hlen : ivs.length = S.sharedAccesses.length := by
    unfold checkPrecompIntervals at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  refine ⟨hlen, ?_⟩
  intro i a lo hi ha hiv hlo0 hhiLt L cid M₀ cuts t p it hntid hcid hcuts hocc addr hev
  have hacc := precompIntervals_get h ha hiv
  have hv : a.addr.evalVal (accessValEnv cuts L cid t p it) M₀ = some (.int addr) := by
    unfold evalInt at hev
    cases hval : a.addr.evalVal (accessValEnv cuts L cid t p it) M₀ with
    | none => rw [hval] at hev; cases hev
    | some v => rw [hval] at hev; cases v with | int z => simp at hev; subst hev; rfl | _ => cases hev
  have hgConjs := evalInt_guardConjuncts (by unfold evalInt; rw [hocc.2.2.2])
  obtain ⟨z, hz, h1, h2⟩ := evalIntervalGo_sound ⟨t, hocc.1, rfl⟩
    (hiterNn_accessValEnv cuts L cid t p it)
    (buildAccessBounds_valid hntid hcid hcuts hocc) hgConjs hacc hv
  injection hz with ez; subst ez
  have hmod : addr % 4294967296 = addr := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]; exact ⟨h1, h2⟩

theorem disj_of_intervalsSpec {S : DrfSummary} {ivs : List (Option (ℤ × ℤ))}
    (hiv : IntervalsSpec (𝕜 := 𝕜) S ivs)
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {iv₁ iv₂ : ℤ × ℤ}
    (ha₁ : S.sharedAccesses[i]? = some a₁) (ha₂ : S.sharedAccesses[j]? = some a₂)
    (hiv₁ : ivs[i]? = some (some iv₁)) (hiv₂ : ivs[j]? = some (some iv₂))
    (hchk : checkIntervalDisjCached (some iv₁) (some iv₂) a₁.bytes a₂.bytes = true)
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hntid : S.ntid = S.sync.ntid)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z)
    (hcuts : S.sync.CutValSatisfies L M₀ cuts)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  rcases iv₁ with ⟨lo₁, hi₁⟩; rcases iv₂ with ⟨lo₂, hi₂⟩
  unfold checkIntervalDisjCached at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hlo₁, hb₁⟩, hhi₁⟩, hlo₂⟩, hb₂⟩, hhi₂⟩, hsep⟩ := hchk
  intro addr₁ addr₂ hev₁ hev₂
  obtain ⟨h1a, h1b⟩ := hiv.2 ha₁ hiv₁ hlo₁ (by omega) L cid M₀ cuts t₁ p₁ it₁ hntid hcid hcuts hocc₁ addr₁ hev₁
  obtain ⟨h2a, h2b⟩ := hiv.2 ha₂ hiv₂ hlo₂ (by omega) L cid M₀ cuts t₂ p₂ it₂ hntid hcid hcuts hocc₂ addr₂ hev₂
  set x₁ := addr₁ % 4294967296
  set x₂ := addr₂ % 4294967296
  unfold DisjointMod
  rw [show (addr₂ - addr₁) % 4294967296 = (x₂ - x₁) % 4294967296 by rw [Int.sub_emod],
      show (addr₁ - addr₂) % 4294967296 = (x₁ - x₂) % 4294967296 by rw [Int.sub_emod]]
  rcases hsep with hs | hs
  · constructor
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [show (x₁ - x₂) % 4294967296 = (x₁ - x₂ + 4294967296) % 4294967296 by rw [Int.add_emod_right]]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · constructor
    · rw [show (x₂ - x₁) % 4294967296 = (x₂ - x₁ + 4294967296) % 4294967296 by rw [Int.add_emod_right]]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Check that every thread lane `t < ntid` in `nv` lies in `[lo, hi]`. -/
def checkNVecValBounds (ntid lo hi : Nat) : SymDag.NVecVal → Bool
  | .scalar v => Nat.ble lo v && Nat.ble v hi
  | .vec vs => vs.length == ntid && vs.all (fun v => Nat.ble lo v && Nat.ble v hi)
  | _ => false

theorem checkNVecValBounds_atIdx {ntid lo hi t : Nat} {nv : SymDag.NVecVal}
    (h : checkNVecValBounds ntid lo hi nv = true) (ht : t < ntid) :
    ∃ n, nv.atIdx t = some n ∧ lo ≤ n ∧ n ≤ hi := by
  cases nv with
  | none => cases h
  | negScalar _ => cases h
  | scalar v =>
    simp only [checkNVecValBounds, Bool.and_eq_true] at h
    exact ⟨v, rfl, Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  | vec vs =>
    simp only [checkNVecValBounds, Bool.and_eq_true, beq_iff_eq] at h
    have hlt : t < vs.length := by omega
    have hm := List.all_eq_true.mp h.2 (vs[t]'hlt) (List.getElem_mem hlt)
    simp only [Bool.and_eq_true] at hm
    exact ⟨vs[t]'hlt, List.getElem?_eq_getElem hlt, Nat.le_of_ble_eq_true hm.1, Nat.le_of_ble_eq_true hm.2⟩

/-- Binary trie mapping 12-bit `dagRoot` indices to pre-verified `(lo, hi)` bounds. -/
inductive BoundsTree where
  | empty : BoundsTree
  | node : Option (Nat × Nat × Nat) → BoundsTree → BoundsTree → BoundsTree

def btGet : Nat → BoundsTree → Nat → Nat → Option (Nat × Nat)
  | _, .empty, _, _ => none
  | 0, .node v _ _, _, key =>
    match v with
    | some (k, lo, hi) => if Nat.beq k key then some (lo, hi) else none
    | none => none
  | fuel + 1, .node v l r, path, key =>
    if Nat.beq path 0 then
      match v with
      | some (k, lo, hi) => if Nat.beq k key then some (lo, hi) else none
      | none => none
    else if Nat.beq (Nat.mod path 2) 0 then
      btGet fuel l (Nat.div path 2) key
    else
      btGet fuel r (Nat.div path 2) key

def btSetK {α : Type} : Nat → BoundsTree → Nat → Nat → Nat → Nat → (BoundsTree → α) → α
  | 0, .empty, _, key, lo, hi, k => k (.node (some (key, lo, hi)) .empty .empty)
  | 0, .node _ l r, _, key, lo, hi, k => k (.node (some (key, lo, hi)) l r)
  | fuel + 1, .empty, path, key, lo, hi, k =>
    match Nat.beq path 0 with
    | true => k (.node (some (key, lo, hi)) .empty .empty)
    | false =>
      SymDag.forceNatK (Nat.div path 2) fun p2 =>
        match Nat.beq (Nat.mod path 2) 0 with
        | true => btSetK fuel .empty p2 key lo hi fun l' => k (.node none l' .empty)
        | false => btSetK fuel .empty p2 key lo hi fun r' => k (.node none .empty r')
  | fuel + 1, .node u l r, path, key, lo, hi, k =>
    match Nat.beq path 0 with
    | true => k (.node (some (key, lo, hi)) l r)
    | false =>
      SymDag.forceNatK (Nat.div path 2) fun p2 =>
        match Nat.beq (Nat.mod path 2) 0 with
        | true => btSetK fuel l p2 key lo hi fun l' => k (.node u l' r)
        | false => btSetK fuel r p2 key lo hi fun r' => k (.node u l r')

def BtInv (P : Nat → Nat → Nat → Prop) : BoundsTree → Prop
  | .empty => True
  | .node v l r =>
    (∀ k lo hi, v = some (k, lo, hi) → P k lo hi) ∧ BtInv P l ∧ BtInv P r

theorem BtInv.mono {P Q : Nat → Nat → Nat → Prop} (himp : ∀ k lo hi, P k lo hi → Q k lo hi) :
    ∀ {bt : BoundsTree}, BtInv P bt → BtInv Q bt
  | .empty, _ => trivial
  | .node _ _ _, ⟨hv, hl, hr⟩ => ⟨fun k lo hi h => himp k lo hi (hv k lo hi h), hl.mono himp, hr.mono himp⟩

theorem btGet_of_BtInv {P : Nat → Nat → Nat → Prop} :
    ∀ {d : Nat} {bt : BoundsTree} {path key lo hi : Nat},
      BtInv P bt → btGet d bt path key = some (lo, hi) → P key lo hi
  | d, .empty, _, _, _, _, _, h => by cases d <;> cases h
  | 0, .node v _ _, _, key, lo, hi, ⟨hv, _, _⟩, h => by
    unfold btGet at h
    cases v with
    | none => cases h
    | some t =>
      rcases t with ⟨k, lo', hi'⟩
      simp only at h
      by_cases hk : Nat.beq k key = true
      · rw [if_pos hk] at h
        have hkEq : k = key := Nat.eq_of_beq_eq_true hk
        injection h with hpair
        injection hpair with h1 h2
        subst hkEq; subst h1; subst h2
        exact hv _ _ _ rfl
      · rw [if_neg hk] at h; cases h
  | d + 1, .node v l r, path, key, lo, hi, ⟨hv, hl, hr⟩, h => by
    unfold btGet at h
    split_ifs at h with h0 h2
    · cases v with
      | none => cases h
      | some t =>
        rcases t with ⟨k, lo', hi'⟩
        simp only at h
        by_cases hk : Nat.beq k key = true
        · rw [if_pos hk] at h
          have hkEq : k = key := Nat.eq_of_beq_eq_true hk
          injection h with hpair
          injection hpair with h1 h2
          subst hkEq; subst h1; subst h2
          exact hv _ _ _ rfl
        · rw [if_neg hk] at h; cases h
    · exact btGet_of_BtInv hl h
    · exact btGet_of_BtInv hr h

private theorem btSetK_preserves {P : Nat → Nat → Nat → Prop} {Q : Prop} :
    ∀ (d : Nat) (bt : BoundsTree) (path key lo hi : Nat) (k : BoundsTree → Bool),
      BtInv P bt → P key lo hi →
      (∀ bt', BtInv P bt' → k bt' = true → Q) →
      btSetK d bt path key lo hi k = true → Q
  | 0, .empty, _, key, lo, hi, k, _, hp, hk, h =>
    hk (.node (some (key, lo, hi)) .empty .empty) ⟨(fun k' lo' hi' heq => by
      injection heq with h1; injection h1 with h2 h3; injection h3 with h4 h5
      subst h2; subst h4; subst h5; exact hp), trivial, trivial⟩ h
  | 0, .node _ l r, _, key, lo, hi, k, ⟨_, hl, hr⟩, hp, hk, h =>
    hk (.node (some (key, lo, hi)) l r) ⟨(fun k' lo' hi' heq => by
      injection heq with h1; injection h1 with h2 h3; injection h3 with h4 h5
      subst h2; subst h4; subst h5; exact hp), hl, hr⟩ h
  | d + 1, .empty, path, key, lo, hi, k, _, hp, hk, h => by
    unfold btSetK at h
    cases hp0 : Nat.beq path 0
    · rw [hp0] at h; dsimp only at h
      rw [SymDag.forceNatK_eq] at h
      cases hp2 : Nat.beq (Nat.mod path 2) 0
      · rw [hp2] at h; dsimp only at h
        exact btSetK_preserves d .empty (Nat.div path 2) key lo hi _ trivial hp
          (fun r' hr' h' => hk (.node none .empty r') ⟨(fun _ _ _ heq => by cases heq), trivial, hr'⟩ h') h
      · rw [hp2] at h; dsimp only at h
        exact btSetK_preserves d .empty (Nat.div path 2) key lo hi _ trivial hp
          (fun l' hl' h' => hk (.node none l' .empty) ⟨(fun _ _ _ heq => by cases heq), hl', trivial⟩ h') h
    · rw [hp0] at h; dsimp only at h
      exact hk (.node (some (key, lo, hi)) .empty .empty) ⟨(fun k' lo' hi' heq => by
        injection heq with h1; injection h1 with h2 h3; injection h3 with h4 h5
        subst h2; subst h4; subst h5; exact hp), trivial, trivial⟩ h
  | d + 1, .node u l r, path, key, lo, hi, k, ⟨hu, hl, hr⟩, hp, hk, h => by
    unfold btSetK at h
    cases hp0 : Nat.beq path 0
    · rw [hp0] at h; dsimp only at h
      rw [SymDag.forceNatK_eq] at h
      cases hp2 : Nat.beq (Nat.mod path 2) 0
      · rw [hp2] at h; dsimp only at h
        exact btSetK_preserves d r (Nat.div path 2) key lo hi _ hr hp
          (fun r' hr' h' => hk (.node u l r') ⟨hu, hl, hr'⟩ h') h
      · rw [hp2] at h; dsimp only at h
        exact btSetK_preserves d l (Nat.div path 2) key lo hi _ hl hp
          (fun l' hl' h' => hk (.node u l' r) ⟨hu, hl', hr⟩ h') h
    · rw [hp0] at h; dsimp only at h
      exact hk (.node (some (key, lo, hi)) l r) ⟨(fun k' lo' hi' heq => by
        injection heq with h1; injection h1 with h2 h3; injection h3 with h4 h5
        subst h2; subst h4; subst h5; exact hp), hl, hr⟩ h

def isPureTidPartDagNode : SymDagNode → Bool
  | .const _ => true
  | .var .tid | .var .accessPart => true
  | .var _ => false
  | .unknown => false
  | .app1 f _ => isPureIntFn1 f
  | .app2 f _ _ => isPureIntFn2 f
  | .app3 .selp _ _ _ => true
  | .app3 f _ _ _ => isPureIntFn3 f

theorem isPureTidPartTerm_of_dag {dag : SymDag}
    (hwf : dag.wf = true) (hall : dag.toList.all isPureTidPartDagNode = true)
    {r : Nat} (hr : r < dag.size) :
    isPureTidPartTerm (dag.termAt r) = true := by
  let stepT : Array SymTerm → SymDagNode → SymTerm := fun acc node =>
    match node with
    | .const z => .const z
    | .var v => .var v
    | .unknown => .unknown
    | .app1 f a => .app1 f (acc[a]?.getD .unknown)
    | .app2 f a b => .app2 f (acc[a]?.getD .unknown) (acc[b]?.getD .unknown)
    | .app3 f a b c => .app3 f (acc[a]?.getD .unknown) (acc[b]?.getD .unknown) (acc[c]?.getD .unknown)
  have hbt : dag.buildTerms = dag.toList.foldl (fun acc nd => acc.push (stepT acc nd)) #[] := by
    unfold SymDag.buildTerms
    rw [← Array.foldl_toList]
    rfl
  have hgo : ∀ (ns : List SymDagNode) (acc : Array SymTerm),
      SymDag.wfGo ns acc.size = true →
      ns.all isPureTidPartDagNode = true →
      (∀ i < acc.size, isPureTidPartTerm (acc[i]?.getD .unknown) = true) →
      let res := ns.foldl (fun a nd => a.push (stepT a nd)) acc
      res.size = acc.size + ns.length ∧
      ∀ i < res.size, isPureTidPartTerm (res[i]?.getD .unknown) = true := by
    intro ns
    induction ns with
    | nil =>
      intro acc _ _ hinv
      exact ⟨by simp, hinv⟩
    | cons nd rest ih =>
      intro acc hwf' hall' hinv
      simp only [List.all_cons, Bool.and_eq_true] at hall'
      obtain ⟨hnd, hrestAll⟩ := hall'
      unfold SymDag.wfGo at hwf'
      have hadd1 : Nat.add acc.size 1 = acc.size + 1 := rfl
      have hstepPure : isPureTidPartTerm (stepT acc nd) = true ∧ SymDag.wfGo rest (acc.size + 1) = true := by
        cases nd with
        | const z =>
          dsimp only at hwf'; rw [hadd1] at hwf'
          exact ⟨rfl, hwf'⟩
        | var v =>
          dsimp only at hwf'; rw [hadd1] at hwf'
          cases v with
          | tid | accessPart => exact ⟨rfl, hwf'⟩
          | _ => cases hnd
        | unknown => cases hnd
        | app1 f a =>
          dsimp only at hwf'
          cases hb : Nat.ble (a + 1) acc.size
          · rw [hb] at hwf'; cases hwf'
          · rw [hb] at hwf'; dsimp [cond] at hwf'
            have ha : a < acc.size := Nat.le_of_ble_eq_true hb
            exact ⟨by simp [stepT, isPureTidPartTerm, isPureTidPartDagNode] at hnd ⊢; exact ⟨hnd, hinv a ha⟩, hwf'⟩
        | app2 f a b =>
          dsimp only at hwf'
          cases hb : (Nat.ble (a + 1) acc.size && Nat.ble (b + 1) acc.size)
          · rw [hb] at hwf'; cases hwf'
          · rw [hb] at hwf'; dsimp [cond] at hwf'
            simp only [Bool.and_eq_true] at hb
            have ha : a < acc.size := Nat.le_of_ble_eq_true hb.1
            have hbi : b < acc.size := Nat.le_of_ble_eq_true hb.2
            exact ⟨by simp [stepT, isPureTidPartTerm, isPureTidPartDagNode] at hnd ⊢; exact ⟨⟨hnd, hinv a ha⟩, hinv b hbi⟩, hwf'⟩
        | app3 f a b c =>
          dsimp only at hwf'
          cases hb : (Nat.ble (a + 1) acc.size && Nat.ble (b + 1) acc.size && Nat.ble (c + 1) acc.size)
          · rw [hb] at hwf'; cases hwf'
          · rw [hb] at hwf'; dsimp [cond] at hwf'
            simp only [Bool.and_eq_true] at hb
            have ha : a < acc.size := Nat.le_of_ble_eq_true hb.1.1
            have hbi : b < acc.size := Nat.le_of_ble_eq_true hb.1.2
            have hc : c < acc.size := Nat.le_of_ble_eq_true hb.2
            cases f with
            | selp =>
              exact ⟨by simp [stepT, isPureTidPartTerm, hinv a ha, hinv b hbi, hinv c hc], hwf'⟩
            | _ =>
              exact ⟨by simp [stepT, isPureTidPartTerm, isPureTidPartDagNode] at hnd ⊢; exact ⟨⟨⟨hnd, hinv a ha⟩, hinv b hbi⟩, hinv c hc⟩, hwf'⟩
      have hacc' : ∀ i < (acc.push (stepT acc nd)).size,
          isPureTidPartTerm ((acc.push (stepT acc nd))[i]?.getD .unknown) = true := by
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [Array.getElem?_push_lt hlt]
          simpa [Array.getElem?_eq_getElem hlt] using hinv i hlt
        · have heq : i = acc.size := by omega
          subst heq
          rw [Array.getElem?_push_size]
          exact hstepPure.1
      have hres := ih (acc.push (stepT acc nd)) (by simpa [Array.size_push] using hstepPure.2) hrestAll hacc'
      refine ⟨?_, hres.2⟩
      simp only [List.foldl_cons, Array.size_push, List.length_cons] at hres ⊢
      omega
  have hmain := hgo dag.toList #[] (by simpa [SymDag.wf] using hwf) hall (fun _ h => by simp at h)
  rw [SymDag.termAt, hbt]
  exact hmain.2 r (by rw [hmain.1]; simpa)

def buildBoundsTreeK (S : DrfSummary) (dag : SymDag) (nonPartTr : SymDag.NVecTree) :
    List (Nat × Nat × Nat) → BoundsTree → (BoundsTree → Bool) → Bool
  | [], bt, k => k bt
  | (dagRoot, loR, hiR) :: rest, bt, k =>
    decide (dagRoot < dag.size) &&
    Nat.ble (hiR + 1) 4294967296 &&
    checkNVecValBounds S.ntid loR hiR (SymDag.nvtGet 12 nonPartTr dagRoot) &&
    btSetK 12 bt dagRoot dagRoot loR hiR fun bt' =>
      buildBoundsTreeK S dag nonPartTr rest bt' k

theorem buildBoundsTreeK_sound {S : DrfSummary} {dag : SymDag}
    {nonPartTr : SymDag.NVecTree} {Q : Prop} :
    ∀ (entries : List (Nat × Nat × Nat)) (bt : BoundsTree) (k : BoundsTree → Bool),
      BtInv (fun dagRoot loR hiR =>
        dagRoot < dag.size ∧ hiR < 4294967296 ∧
        checkNVecValBounds S.ntid loR hiR (SymDag.nvtGet 12 nonPartTr dagRoot) = true) bt →
      (∀ bt', BtInv (fun dagRoot loR hiR =>
        dagRoot < dag.size ∧ hiR < 4294967296 ∧
        checkNVecValBounds S.ntid loR hiR (SymDag.nvtGet 12 nonPartTr dagRoot) = true) bt' →
        k bt' = true → Q) →
      buildBoundsTreeK S dag nonPartTr entries bt k = true → Q
  | [], bt, k, hbt, hk, h => hk bt hbt h
  | (dagRoot, loR, hiR) :: rest, bt, k, hbt, hk, h => by
    unfold buildBoundsTreeK at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlt, hhiLt⟩, hbd⟩, hrest⟩ := h
    exact btSetK_preserves 12 bt dagRoot dagRoot loR hiR _ hbt ⟨hlt, Nat.le_of_ble_eq_true hhiLt, hbd⟩
      (fun bt' hbt' h' => buildBoundsTreeK_sound rest bt' k hbt' hk h') hrest

/-- Extract a single summand `p` satisfying `pred p = true` from an arbitrary `add.w32`
tree of `isIntExpr` operands, returning `(rest, p)` with `e ≡ rest + p (mod 2^32)`. -/
def extractAdd32Child (pred : SymTerm → Bool) : SymTerm → Option (SymTerm × SymTerm)
  | .app2 (.ibin .add ty) a b =>
    if ty.width == .w32 && isIntExpr a && isIntExpr b then
      if pred a then some (b, a)
      else if pred b then some (a, b)
      else match extractAdd32Child pred a with
        | some (a', p) => some (.app2 (.ibin .add ty) a' b, p)
        | none =>
          match extractAdd32Child pred b with
          | some (b', p) => some (.app2 (.ibin .add ty) a b', p)
          | none => none
    else none
  | _ => none

theorem extractAdd32Child_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hintEnv : ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart → ∀ u, env v = some u → ∃ z, u = .int z)
    {pred : SymTerm → Bool} :
    ∀ {e rest p : SymTerm} {v : Val 𝕜},
      extractAdd32Child pred e = some (rest, p) →
      e.evalVal env M₀ = some v →
      pred p = true ∧ ∃ zr zp : ℤ,
        rest.evalVal env M₀ = some (.int zr) ∧
        p.evalVal env M₀ = some (.int zp) ∧
        v = .int ((zr + zp) % 4294967296) := by
  intro e
  induction e with
  | app2 f a b iha ihb =>
    intro rest p v hex hev
    cases f with
    | ibin op ty =>
      cases op with
      | add =>
        unfold extractAdd32Child at hex
        split_ifs at hex with hcond hpa hpb
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hw32, hia⟩, hib⟩ := hcond
          injection hex with hp; injection hp with hr hp'; subst hr; subst hp'
          cases hva : a.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, hva] at hev
          | some va =>
            cases hvb : b.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva, hvb] at hev
            | some vb =>
              obtain ⟨za, rfl⟩ := evalVal_isIntExpr hintEnv hia hva
              obtain ⟨zb, rfl⟩ := evalVal_isIntExpr hintEnv hib hvb
              simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                IBin.eval, Option.map_some, Option.some.injEq] at hev
              subst hev
              have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
              have hread : ∀ x : ℤ, ty.read x % 4294967296 = x % 4294967296 := fun x => by
                simpa [hbits] using itype_read_mod_eq ty 4294967296 x (by rw [hw32]; rfl)
              refine ⟨hpa, zb, za, rfl, rfl, ?_⟩
              congr 1
              rw [hbits, Int.add_emod, hread za, hread zb, ← Int.add_emod, add_comm]
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hw32, hia⟩, hib⟩ := hcond
          injection hex with hp; injection hp with hr hp'; subst hr; subst hp'
          cases hva : a.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, hva] at hev
          | some va =>
            cases hvb : b.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva, hvb] at hev
            | some vb =>
              obtain ⟨za, rfl⟩ := evalVal_isIntExpr hintEnv hia hva
              obtain ⟨zb, rfl⟩ := evalVal_isIntExpr hintEnv hib hvb
              simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                IBin.eval, Option.map_some, Option.some.injEq] at hev
              subst hev
              have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
              have hread : ∀ x : ℤ, ty.read x % 4294967296 = x % 4294967296 := fun x => by
                simpa [hbits] using itype_read_mod_eq ty 4294967296 x (by rw [hw32]; rfl)
              refine ⟨hpb, za, zb, rfl, rfl, ?_⟩
              congr 1
              rw [hbits, Int.add_emod, hread za, hread zb, ← Int.add_emod]
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hw32, hia⟩, hib⟩ := hcond
          have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
          have hread : ∀ x : ℤ, ty.read x % 4294967296 = x % 4294967296 := fun x => by
            simpa [hbits] using itype_read_mod_eq ty 4294967296 x (by rw [hw32]; rfl)
          cases hva : a.evalVal env M₀ with
          | none => simp [SymTerm.evalVal, hva] at hev
          | some va =>
            cases hvb : b.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva, hvb] at hev
            | some vb =>
              obtain ⟨za, rfl⟩ := evalVal_isIntExpr hintEnv hia hva
              obtain ⟨zb, rfl⟩ := evalVal_isIntExpr hintEnv hib hvb
              simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                IBin.eval, Option.map_some, Option.some.injEq] at hev
              subst hev
              cases hea : extractAdd32Child pred a with
              | some pa =>
                rcases pa with ⟨a', p'⟩
                rw [hea] at hex; injection hex with hp; injection hp with hr hp'; subst hr; subst hp'
                obtain ⟨hpr, za', zp, ha', hpv, hzaEq⟩ := iha hea hva
                injection hzaEq with hza; subst hza
                have hrestEv : (SymTerm.app2 (.ibin .add ty) a' b).evalVal env M₀ =
                    some (.int ((ty.read za' + ty.read zb) % 4294967296)) := by
                  simp only [SymTerm.evalVal, ha', hvb, Option.bind_eq_bind, Option.bind_some,
                    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                    IBin.eval, Option.map_some, hbits]
                refine ⟨hpr, (ty.read za' + ty.read zb) % 4294967296, zp, hrestEv, hpv, ?_⟩
                congr 1
                rw [hbits, Int.add_emod, hread, hread, Int.add_emod ((ty.read za' + ty.read zb) % 4294967296),
                  Int.emod_emod, Int.add_emod (ty.read za'), hread, hread]
                omega
              | none =>
                rw [hea] at hex; dsimp only at hex
                cases heb : extractAdd32Child pred b with
                | none => rw [heb] at hex; cases hex
                | some pb =>
                  rcases pb with ⟨b', p'⟩
                  rw [heb] at hex; injection hex with hp; injection hp with hr hp'; subst hr; subst hp'
                  obtain ⟨hpr, zb', zp, hb', hpv, hzbEq⟩ := ihb heb hvb
                  injection hzbEq with hzb; subst hzb
                  have hrestEv : (SymTerm.app2 (.ibin .add ty) a b').evalVal env M₀ =
                      some (.int ((ty.read za + ty.read zb') % 4294967296)) := by
                    simp only [SymTerm.evalVal, hva, hb', Option.bind_eq_bind, Option.bind_some,
                      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                      IBin.eval, Option.map_some, hbits]
                  refine ⟨hpr, (ty.read za + ty.read zb') % 4294967296, zp, hrestEv, hpv, ?_⟩
                  congr 1
                  rw [hbits, Int.add_emod, hread, hread, Int.add_emod ((ty.read za + ty.read zb') % 4294967296),
                    Int.emod_emod, Int.add_emod (ty.read za), hread, hread]
                  omega
      | _ => cases hex
    | _ => cases hex
  | _ => intro _ _ _ hex _; cases hex

/-- Match `.app3 .selp _ (.const a) (.const b)` with `0 ≤ a, b < 2^32`, `min a b = lo`, `max a b = hi`. -/
def isSelpConstBounds (lo hi : Nat) : SymTerm → Bool
  | .app3 .selp _ (.const a) (.const b) =>
    decide (0 ≤ a ∧ a < 4294967296 ∧ 0 ≤ b ∧ b < 4294967296) &&
    min a.toNat b.toNat == lo && max a.toNat b.toNat == hi
  | _ => false

/-- Structural guide for bottom-up 32-bit interval composition over `const`, `selp`, `add_w32`,
`shl_w32` (by small constant), and pre-verified `BoundsTree` DAG leaves. -/
inductive IvGuide where
  | dag (root : Nat)
  | const
  | selp (a b : IvGuide)
  | add32 (a b : IvGuide)
  | shl32 (a : IvGuide)
  | add32SplitSelpConst (lo hi : Nat) (rest : IvGuide)
  deriving Repr, BEq, DecidableEq

/-- Bottom-up 32-bit modular interval evaluation guided by `IvGuide`, using O(1) `BoundsTree` +
`TermMap` lookup at `.dag` leaves. Returns `some (lo, hi)` with `0 ≤ lo ≤ hi < 4294967296`. -/
def evalTermBounds32 (dagSize : Nat) (tm : SymDag.TermMap) (bt : BoundsTree) :
    SymTerm → IvGuide → Option (Nat × Nat)
  | e, .dag r =>
    match btGet 12 bt r r with
    | some (loR, hiR) =>
      if symTermEq e (SymDag.termMapGet dagSize tm r) then some (loR, hiR) else none
    | none => none
  | .const z, .const =>
    if decide (0 ≤ z) && decide (z < 4294967296) then some (z.toNat, z.toNat) else none
  | .app3 .selp _ a b, .selp ga gb =>
    match evalTermBounds32 dagSize tm bt a ga, evalTermBounds32 dagSize tm bt b gb with
    | some (loA, hiA), some (loB, hiB) => some (min loA loB, max hiA hiB)
    | _, _ => none
  | .app2 (.ibin .add ty) a b, .add32 ga gb =>
    if ty.width == .w32 then
      match evalTermBounds32 dagSize tm bt a ga, evalTermBounds32 dagSize tm bt b gb with
      | some (loA, hiA), some (loB, hiB) =>
        if Nat.ble (hiA + hiB + 1) 4294967296 then some (loA + loB, hiA + hiB) else none
      | _, _ => none
    else none
  | .app2 (.shl ty) a (.const k), .shl32 ga =>
    if ty.width == .w32 && decide (0 ≤ k) && decide (k < 32) then
      match evalTermBounds32 dagSize tm bt a ga with
      | some (loA, hiA) =>
        let sc := 2 ^ k.toNat
        if Nat.ble (hiA * sc + 1) 4294967296 then some (loA * sc, hiA * sc) else none
      | none => none
    else none
  | e, .add32SplitSelpConst lo hi gRest =>
    match extractAdd32Child (isSelpConstBounds lo hi) e with
    | some (rest, _) =>
      match evalTermBounds32 dagSize tm bt rest gRest with
      | some (loR, hiR) =>
        if Nat.ble (hiR + hi + 1) 4294967296 then some (loR + lo, hiR + hi) else none
      | none => none
    | none => none
  | _, _ => none

private theorem evalTermBounds32_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dagSize : Nat} {tm : SymDag.TermMap} {bt : BoundsTree}
    (hintEnv : ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart → ∀ u, env v = some u → ∃ z, u = .int z)
    (hbtInv : BtInv (fun dagRoot loR hiR =>
      hiR < 4294967296 ∧
      ∃ n : Nat, evalInt env M₀ (SymDag.termMapGet dagSize tm dagRoot) = some (n : ℤ) ∧ loR ≤ n ∧ n ≤ hiR) bt) :
    ∀ {g : IvGuide} {e : SymTerm} {lo hi : Nat} {v : Val 𝕜},
      evalTermBounds32 dagSize tm bt e g = some (lo, hi) →
      e.evalVal env M₀ = some v →
      ∃ addr : ℤ, v = .int addr ∧ (lo : ℤ) ≤ addr % 4294967296 ∧ addr % 4294967296 ≤ (hi : ℤ)
  | .dag r, e, lo, hi, v, hchk, hev => by
    unfold evalTermBounds32 at hchk
    cases hbt : btGet 12 bt r r with
    | none => rw [hbt] at hchk; cases hchk
    | some lh =>
      rcases lh with ⟨loR, hiR⟩
      rw [hbt] at hchk
      dsimp only at hchk
      split_ifs at hchk with heq
      injection hchk with hp; injection hp with h1 h2; subst h1; subst h2
      have hcoreEq : e = SymDag.termMapGet dagSize tm r := (symTermEq_iff _ _).mp heq
      obtain ⟨hhiLt, n, hEvInt, hloN, hhiN⟩ := btGet_of_BtInv hbtInv hbt
      rw [← hcoreEq] at hEvInt
      unfold evalInt at hEvInt; rw [hev] at hEvInt
      cases v with
      | int addr =>
        simp only [Option.some.injEq] at hEvInt; subst hEvInt
        refine ⟨(n : ℤ), rfl, ?_, ?_⟩ <;> rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
      | _ => simp at hEvInt
  | .const, e, lo, hi, v, hchk, hev => by
    cases e with
    | const z =>
      unfold evalTermBounds32 at hchk
      split_ifs at hchk with hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hchk with hp; injection hp with h1 h2; subst h1; subst h2
      simp only [SymTerm.evalVal, Option.some.injEq] at hev
      subst hev
      refine ⟨z, rfl, ?_, ?_⟩ <;> rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
    | _ => cases hchk
  | .selp ga gb, e, lo, hi, v, hchk, hev => by
    cases e with
    | app3 f cond a b =>
      cases f with
      | selp =>
        unfold evalTermBounds32 at hchk
        cases ha : evalTermBounds32 dagSize tm bt a ga with
        | none => rw [ha] at hchk; cases hchk
        | some pa =>
          rcases pa with ⟨loA, hiA⟩
          cases hb : evalTermBounds32 dagSize tm bt b gb with
          | none => rw [ha, hb] at hchk; cases hchk
          | some pb =>
            rcases pb with ⟨loB, hiB⟩
            rw [ha, hb] at hchk
            injection hchk with hp; injection hp with h1 h2; subst h1; subst h2
            cases hvc : cond.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hvc] at hev
            | some vc =>
              simp only [SymTerm.evalVal, hvc, Option.bind_eq_bind, Option.bind_some] at hev
              split_ifs at hev with h1
              · obtain ⟨addr, rfl, hA1, hA2⟩ := evalTermBounds32_sound hintEnv hbtInv ha hev
                exact ⟨addr, rfl, by omega, by omega⟩
              · obtain ⟨addr, rfl, hB1, hB2⟩ := evalTermBounds32_sound hintEnv hbtInv hb hev
                exact ⟨addr, rfl, by omega, by omega⟩
      | _ => cases hchk
    | _ => cases hchk
  | .add32 ga gb, e, lo, hi, v, hchk, hev => by
    cases e with
    | app2 f a b =>
      cases f with
      | ibin op ty =>
        cases op with
        | add =>
          unfold evalTermBounds32 at hchk
          split_ifs at hchk with hw
          have hw32 : ty.width = .w32 := beq_iff_eq.mp hw
          have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
          have hdvd : (2 ^ ty.width.bits : Nat) % 4294967296 = 0 := by rw [hw32]; rfl
          have hread : ∀ x : ℤ, ty.read x % 4294967296 = x % 4294967296 := fun x => by
            simpa using itype_read_mod_eq ty 4294967296 x hdvd
          cases ha : evalTermBounds32 dagSize tm bt a ga with
          | none => rw [ha] at hchk; cases hchk
          | some pa =>
            rcases pa with ⟨loA, hiA⟩
            cases hb : evalTermBounds32 dagSize tm bt b gb with
            | none => rw [ha, hb] at hchk; cases hchk
            | some pb =>
              rcases pb with ⟨loB, hiB⟩
              rw [ha, hb] at hchk; dsimp only at hchk
              split_ifs at hchk with hsum
              injection hchk with hp; injection hp with h1 h2; subst h1; subst h2
              have hsumLt : hiA + hiB < 4294967296 := Nat.le_of_ble_eq_true hsum
              cases hva : a.evalVal env M₀ with
              | none => simp [SymTerm.evalVal, hva] at hev
              | some va =>
                cases hvb : b.evalVal env M₀ with
                | none => simp [SymTerm.evalVal, hva, hvb] at hev
                | some vb =>
                  obtain ⟨xa, rfl, hA1, hA2⟩ := evalTermBounds32_sound hintEnv hbtInv ha hva
                  obtain ⟨xb, rfl, hB1, hB2⟩ := evalTermBounds32_sound hintEnv hbtInv hb hvb
                  simp only [SymTerm.evalVal, hva, hvb, Option.bind_eq_bind, Option.bind_some,
                    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                    IBin.eval, Option.map_some, Option.some.injEq] at hev
                  subst hev
                  refine ⟨(ty.read xa + ty.read xb) % 2 ^ ty.width.bits, rfl, ?_, ?_⟩ <;>
                  · rw [hbits, Int.emod_emod, Int.add_emod, hread xa, hread xb,
                      Int.emod_eq_of_lt (by omega) (by omega)]
                    omega
        | _ => cases hchk
      | _ => cases hchk
    | _ => cases hchk
  | .shl32 ga, e, lo, hi, v, hchk, hev => by
    cases e with
    | app2 f a b =>
      cases f with
      | shl ty =>
        cases b with
        | const k =>
          unfold evalTermBounds32 at hchk
          split_ifs at hchk with hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨hw32, hk0⟩, hk32⟩ := hcond
          cases ha : evalTermBounds32 dagSize tm bt a ga with
          | none => rw [ha] at hchk; cases hchk
          | some pa =>
            rcases pa with ⟨loA, hiA⟩
            rw [ha] at hchk; dsimp only at hchk
            split_ifs at hchk with hsc
            injection hchk with hp; injection hp with h1 h2; subst h1; subst h2
            have hscLt : hiA * 2 ^ k.toNat < 4294967296 := Nat.le_of_ble_eq_true hsc
            cases hva : a.evalVal env M₀ with
            | none => simp [SymTerm.evalVal, hva] at hev
            | some va =>
              obtain ⟨xa, rfl, hA1, hA2⟩ := evalTermBounds32_sound hintEnv hbtInv ha hva
              simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
                Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_some, Option.some.injEq] at hev
              subst hev
              have hbits : (2 : ℤ) ^ ty.width.bits = 4294967296 := by rw [hw32]; rfl
              have hmin : min k.toNat ty.width.bits = k.toNat := by
                rw [hw32]; show min k.toNat 32 = k.toNat; omega
              have hpowPos : (0 : ℤ) < (2 : ℤ) ^ k.toNat := by positivity
              have hprodLo : ((loA * 2 ^ k.toNat : Nat) : ℤ) ≤ (xa % 4294967296) * (2 : ℤ) ^ k.toNat := by
                push_cast; exact mul_le_mul_of_nonneg_right hA1 (le_of_lt hpowPos)
              have hprodHi : (xa % 4294967296) * (2 : ℤ) ^ k.toNat ≤ ((hiA * 2 ^ k.toNat : Nat) : ℤ) := by
                push_cast; exact mul_le_mul_of_nonneg_right hA2 (le_of_lt hpowPos)
              have hmul : (xa * (2 : ℤ) ^ k.toNat) % 4294967296 = ((xa % 4294967296) * (2 : ℤ) ^ k.toNat) % 4294967296 := by
                simp [Int.mul_emod]
              refine ⟨xa * 2 ^ min k.toNat ty.width.bits % 2 ^ ty.width.bits, rfl, ?_, ?_⟩ <;>
              · rw [hbits, hmin, Int.emod_emod, hmul, Int.emod_eq_of_lt (by omega) (by omega)]
                omega
        | _ => cases hchk
      | _ => cases hchk
    | _ => cases hchk
  | .add32SplitSelpConst lo hi gRest, e, loO, hiO, v, hchk, hev => by
    unfold evalTermBounds32 at hchk
    cases hex : extractAdd32Child (isSelpConstBounds lo hi) e with
    | none => rw [hex] at hchk; cases hchk
    | some rp =>
      rcases rp with ⟨rest, p⟩
      rw [hex] at hchk; dsimp only at hchk
      cases hr : evalTermBounds32 dagSize tm bt rest gRest with
      | none => rw [hr] at hchk; cases hchk
      | some pr =>
        rcases pr with ⟨loR, hiR⟩
        rw [hr] at hchk; dsimp only at hchk
        split_ifs at hchk with hsum
        injection hchk with hp; injection hp with h1 h2; subst h1; subst h2
        have hsumLt : hiR + hi < 4294967296 := Nat.le_of_ble_eq_true hsum
        obtain ⟨hpred, zr, zp, hrestEv, hpEv, hvEq⟩ := extractAdd32Child_sound hintEnv hex hev
        subst hvEq
        obtain ⟨zr', hzrEq, hR1, hR2⟩ := evalTermBounds32_sound hintEnv hbtInv hr hrestEv
        injection hzrEq with hzr'; subst hzr'
        have hpBd : (lo : ℤ) ≤ zp % 4294967296 ∧ zp % 4294967296 ≤ (hi : ℤ) := by
          cases p with
          | app3 f c a b =>
            cases f <;> try (simp [isSelpConstBounds] at hpred)
            cases a <;> try (simp [isSelpConstBounds] at hpred)
            cases b <;> try (simp [isSelpConstBounds] at hpred)
            rename_i ca cb
            obtain ⟨⟨⟨hca0, hcaH, hcb0, hcbH⟩, hmin⟩, hmax⟩ := hpred
            simp only [SymTerm.evalVal] at hpEv
            cases hcv : c.evalVal env M₀ with
            | none => rw [hcv] at hpEv; cases hpEv
            | some vc =>
              rw [hcv] at hpEv; simp only [Option.bind_eq_bind, Option.bind_some] at hpEv
              split_ifs at hpEv
              · injection hpEv with hze; injection hze with hze'; subst hze'
                rw [Int.emod_eq_of_lt hca0 hcaH]; omega
              · injection hpEv with hze; injection hze with hze'; subst hze'
                rw [Int.emod_eq_of_lt hcb0 hcbH]; omega
          | _ => simp [isSelpConstBounds] at hpred
        refine ⟨(zr + zp) % 4294967296, rfl, ?_, ?_⟩ <;>
        · rw [Int.emod_emod, Int.add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
          omega

theorem getElem?_zip_eq {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β) (i : Nat) {x : α} {y : β},
      l₁[i]? = some x → l₂[i]? = some y → (List.zip l₁ l₂)[i]? = some (x, y)
  | [], _, _, _, _, h1, _ => by cases h1
  | _, [], _, _, _, _, h2 => by cases h2
  | a :: as, b :: bs, 0, _, _, h1, h2 => by
    injection h1 with e1; injection h2 with e2; subst e1; subst e2; rfl
  | _ :: as, _ :: bs, i + 1, _, _, h1, h2 => getElem?_zip_eq as bs i h1 h2

/-- Check precomputed address intervals `ivs` via O(|DAG|) shared part-free vectorized evaluation
over `dag` and bottom-up `IvGuide` interval composition (`const`, `selp`, `add32`, `shl32`, and O(1)
`BoundsTree` + `TermMap` lookup at `.dag` leaves), falling back to `accessInterval` when `g? = none`. -/
def checkPrecompIntervalsDag (S : DrfSummary) (dag : SymDag)
    (ivDagEntries : List (Nat × Nat × Nat))
    (ivGuides : List (Option IvGuide))
    (ivs : List (Option (ℤ × ℤ))) : Bool :=
  dag.wf && decide (dag.size ≤ 4096) &&
  dag.toList.all isPureTidPartDagNode &&
  ivs.length == S.sharedAccesses.length &&
  ivGuides.length == S.sharedAccesses.length &&
  SymDag.forceTermMapK dag.buildTermMap fun tm =>
  SymDag.forceNatListK (List.range S.ntid) fun tidVec =>
  SymDag.evalNDagVecSplitGoK tidVec S.ntid (SymDag.zipIdxDag dag.toList 0) .empty .empty [] fun nonPartTr _ =>
  buildBoundsTreeK S dag nonPartTr ivDagEntries .empty fun bt =>
    (List.zip S.sharedAccesses (List.zip ivs ivGuides)).all fun (a, (iv?, g?)) =>
      match iv? with
      | none => true
      | some (lo, hi) =>
        (match g? with
         | some g =>
           match evalTermBounds32 dag.size tm bt a.addr g with
           | some (loG, hiG) =>
             decide (lo ≤ (loG : ℤ)) && decide ((hiG : ℤ) ≤ hi) && decide (hi < 4294967296)
           | none => false
         | none => false) ||
        (accessInterval S a == some (lo, hi))

theorem intervalsSpec_of_checkDag {S : DrfSummary} {dag : SymDag}
    {ivDagEntries : List (Nat × Nat × Nat)} {ivGuides : List (Option IvGuide)}
    {ivs : List (Option (ℤ × ℤ))}
    (h : checkPrecompIntervalsDag S dag ivDagEntries ivGuides ivs = true) :
    IntervalsSpec (𝕜 := 𝕜) S ivs := by
  unfold checkPrecompIntervalsDag at h
  rw [SymDag.forceTermMapK_eq, SymDag.forceNatListK_eq, SymDag.evalNDagVecSplitGoK_eq] at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hwf, hsz⟩, hpureDag⟩, hlen⟩, hrlen⟩, hbtRun⟩ := h
  set splitRes := SymDag.evalNDagVecSplitGo (List.range S.ntid) S.ntid (SymDag.zipIdxDag dag.toList 0) .empty .empty []
  have hzipMem : ∀ p ∈ SymDag.zipIdxDag dag.toList 0, p.1 < 4096 ∧ dag[p.1]? = some p.2 :=
    SymDag.zipIdxDag_mem dag dag.toList 0 (fun k _ => by simp [Array.getElem?_toList]) (by simpa using hsz)
  have hsplitS := SymDag.evalNDagVecSplitGo_sound (ntid := S.ntid) hwf (SymDag.zipIdxDag dag.toList 0)
    .empty .empty [] hzipMem (fun _ hm => by cases hm)
    (fun r _ => by show (SymDag.NVecVal.none).wfLen S.ntid; trivial)
    (fun _ _ _ _ r _ => by show (SymDag.NVecVal.none).validAt _ _; trivial)
  refine buildBoundsTreeK_sound ivDagEntries .empty _ trivial ?_ hbtRun
  intro bt hbtInv hall
  refine ⟨hlen, ?_⟩
  intro i a lo hi ha hiv hlo0 hhiLt L cid M₀ cuts t p it hntid hcid hcuts hocc addr hev
  have hiLt : i < S.sharedAccesses.length := (List.getElem?_eq_some_iff.mp ha).1
  have hrLt : i < ivGuides.length := by omega
  have hzipIR : (List.zip ivs ivGuides)[i]? = some (some (lo, hi), ivGuides[i]'hrLt) :=
    getElem?_zip_eq ivs ivGuides i hiv (List.getElem?_eq_getElem hrLt)
  have hm := List.all_eq_true.mp hall (a, (some (lo, hi), ivGuides[i]'hrLt))
    (zip_mem_of_getElem? ha hzipIR)
  simp only [Bool.or_eq_true, beq_iff_eq] at hm
  have hvalAddr : a.addr.evalVal (accessValEnv cuts L cid t p it) M₀ = some (.int addr) := by
    unfold evalInt at hev
    cases hval : a.addr.evalVal (accessValEnv cuts L cid t p it) M₀ with
    | none => rw [hval] at hev; cases hev
    | some v => rw [hval] at hev; cases v with | int z => simp at hev; subst hev; rfl | _ => cases hev
  rcases hm with hdagB | hfb
  · cases hg : ivGuides[i]'hrLt with
    | none => rw [hg] at hdagB; cases hdagB
    | some g =>
      rw [hg] at hdagB; dsimp only at hdagB
      cases hevb : evalTermBounds32 dag.size dag.buildTermMap bt a.addr g with
      | none => rw [hevb] at hdagB; cases hdagB
      | some lh =>
        rcases lh with ⟨loG, hiG⟩
        rw [hevb] at hdagB
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdagB
        obtain ⟨⟨hloLe, hhiLe⟩, _⟩ := hdagB
        have hbtEval : BtInv (fun dagRoot loR hiR =>
            hiR < 4294967296 ∧
            ∃ n : Nat, evalInt (accessValEnv cuts L cid t p it) M₀ (SymDag.termMapGet dag.size dag.buildTermMap dagRoot) = some (n : ℤ) ∧
              loR ≤ n ∧ n ≤ hiR) bt := by
          refine hbtInv.mono fun dagRoot loR hiR ⟨hrootLt, hhiRLt, hbd⟩ => ?_
          obtain ⟨n, hatN, hloN, hhiN⟩ := checkNVecValBounds_atIdx hbd hocc.1
          have hvalid := hsplitS.2.2 p none t hocc.1 dagRoot (by omega)
          have hdagEval := (SymDag.NVecVal.validAt_atIdx hvalid hatN).2
          have hdagEval' : (dag.eval (tpIntEnv t p))[dagRoot]?.join = some (n : ℤ) := by
            convert hdagEval using 3
            congr 1; funext v; cases v <;> rfl
          rw [SymDag.eval_eq_symTerm_eval hwf (tpIntEnv t p) dagRoot hrootLt] at hdagEval'
          rw [SymDag.termMapGet_eq_termAt dag dagRoot]
          have hpureT := isPureTidPartTerm_of_dag hwf hpureDag hrootLt
          exact ⟨hhiRLt, n, evalInt_of_symTerm_eval_pure rfl rfl hpureT hdagEval', hloN, hhiN⟩
        obtain ⟨addr', hEqA, h1, h2⟩ := evalTermBounds32_sound (hintEnv_accessValEnv cuts L cid t p it) hbtEval hevb hvalAddr
        injection hEqA with hEqA'; subst hEqA'
        omega
  · have hgConjs := evalInt_guardConjuncts (by unfold evalInt; rw [hocc.2.2.2])
    obtain ⟨z, hz, h1, h2⟩ := evalIntervalGo_sound ⟨t, hocc.1, rfl⟩
      (hiterNn_accessValEnv cuts L cid t p it)
      (buildAccessBounds_valid hntid hcid hcuts hocc) hgConjs hfb hvalAddr
    injection hz with ez; subst ez
    have hmod : addr % 4294967296 = addr := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; exact ⟨h1, h2⟩

theorem disj_of_pureTidSplit {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    {diffOnly : Bool} {off₁ off₂ : ℤ} {core₁ core₂ : SymTerm} {vs₁ vs₂ : List (Nat × ℤ)}
    (_hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (_hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hne : diffOnly = true → t₁ * a₁.parts + p₁ ≠ t₂ * a₂.parts + p₂)
    (hsp₁ : splitOffset32 1 0 16 a₁.addr = (off₁, core₁))
    (hsp₂ : splitOffset32 1 0 16 a₂.addr = (off₂, core₂))
    (hm₁_ex : ∃ z₁, evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ core₁ = some z₁ ∧ (t₁ * a₁.parts + p₁, z₁) ∈ vs₁)
    (hm₂_ex : ∃ z₂, evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ core₂ = some z₂ ∧ (t₂ * a₂.parts + p₂, z₂) ∈ vs₂)
    (hchk : ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (diffOnly = true → k₁ ≠ k₂) →
      DisjointMod 4294967296 x₁ a₁.bytes
        (if ((off₂ - off₁) % 4294967296) == 0 then x₂ else (x₂ + (off₂ - off₁) % 4294967296) % 4294967296) a₂.bytes) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  intro addr₁ addr₂ ha1 ha2
  have hv₁ : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ = some (.int addr₁) := by
    unfold evalInt at ha1
    cases hv : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ with
    | none => rw [hv] at ha1; cases ha1
    | some v => rw [hv] at ha1; cases v with | int z => simp at ha1; subst ha1; rfl | _ => cases ha1
  have hv₂ : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ = some (.int addr₂) := by
    unfold evalInt at ha2
    cases hv : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ with
    | none => rw [hv] at ha2; cases ha2
    | some v => rw [hv] at ha2; cases v with | int z => simp at ha2; subst ha2; rfl | _ => cases ha2
  have hit₁ : ∀ u, accessValEnv cuts L cid t₁ p₁ it₁ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
    intro u hu; obtain ⟨k, rfl⟩ := hiterNn_accessValEnv cuts L cid t₁ p₁ it₁ 0 u hu; exact ⟨k, rfl, Nat.mod_one k⟩
  have hit₂ : ∀ u, accessValEnv cuts L cid t₂ p₂ it₂ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
    intro u hu; obtain ⟨k, rfl⟩ := hiterNn_accessValEnv cuts L cid t₂ p₂ it₂ 0 u hu; exact ⟨k, rfl, Nat.mod_one k⟩
  obtain ⟨x₁, hx₁, hmod₁⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hit₁ hsp₁ hv₁
  obtain ⟨x₂, hx₂, hmod₂⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hit₂ hsp₂ hv₂
  obtain ⟨z₁, hz₁, hm₁_raw⟩ := hm₁_ex
  obtain ⟨z₂, hz₂, hm₂_raw⟩ := hm₂_ex
  unfold evalInt at hz₁ hz₂; rw [hx₁] at hz₁; rw [hx₂] at hz₂
  injection hz₁ with ez₁; injection hz₂ with ez₂; subst ez₁; subst ez₂
  have hdisj := hchk (t₁ * a₁.parts + p₁) x₁ (t₂ * a₂.parts + p₂) x₂ hm₁_raw hm₂_raw hne
  exact disjointMod_shift_cancel hmod₁ hmod₂ rfl hdisj

theorem disj_of_pureTidModSplit {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ m : Nat} {it₁ it₂ : List (Nat × Nat)}
    {off₁ off₂ : ℤ} {core₁ core₂ : SymTerm} {vs₁ vs₂ : List (Nat × ℤ)}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hne : t₁ ≠ t₂) (hmPos : 0 < m) (hdvd : 4294967296 % m = 0)
    (hsp₁ : splitOffset32 1 0 16 a₁.addr = (off₁, core₁))
    (hsp₂ : splitOffset32 1 0 16 a₂.addr = (off₂, core₂))
    (hev₁ : evalTidList (fun t => (evalPureTidModGo 64 m t core₁).map fun r => (r + off₁ % (m : ℤ)) % (m : ℤ))
      (activeTids S.ntid a₁.guard) = some vs₁)
    (hev₂ : evalTidList (fun t => (evalPureTidModGo 64 m t core₂).map fun r => (r + off₂ % (m : ℤ)) % (m : ℤ))
      (activeTids S.ntid a₂.guard) = some vs₂)
    (hchk : checkPureTidModCached m (some vs₁) (some vs₂) a₁.bytes a₂.bytes = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  intro addr₁ addr₂ ha1 ha2
  have hv₁ : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ = some (.int addr₁) := by
    unfold evalInt at ha1
    cases hv : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ with
    | none => rw [hv] at ha1; cases ha1
    | some v => rw [hv] at ha1; cases v with | int z => simp at ha1; subst ha1; rfl | _ => cases ha1
  have hv₂ : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ = some (.int addr₂) := by
    unfold evalInt at ha2
    cases hv : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ with
    | none => rw [hv] at ha2; cases ha2
    | some v => rw [hv] at ha2; cases v with | int z => simp at ha2; subst ha2; rfl | _ => cases ha2
  have hit₁ : ∀ u, accessValEnv cuts L cid t₁ p₁ it₁ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
    intro u hu; obtain ⟨k, rfl⟩ := hiterNn_accessValEnv cuts L cid t₁ p₁ it₁ 0 u hu; exact ⟨k, rfl, Nat.mod_one k⟩
  have hit₂ : ∀ u, accessValEnv cuts L cid t₂ p₂ it₂ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
    intro u hu; obtain ⟨k, rfl⟩ := hiterNn_accessValEnv cuts L cid t₂ p₂ it₂ 0 u hu; exact ⟨k, rfl, Nat.mod_one k⟩
  obtain ⟨x₁, hx₁, hmod₁⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hit₁ hsp₁ hv₁
  obtain ⟨x₂, hx₂, hmod₂⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hit₂ hsp₂ hv₂
  obtain ⟨r₁, hp₁, hm₁⟩ := evalTidList_mem hev₁ t₁ (mem_activeTids_of_active hocc₁)
  obtain ⟨r₂, hp₂, hm₂⟩ := evalTidList_mem hev₂ t₂ (mem_activeTids_of_active hocc₂)
  simp only [Option.map_eq_some_iff] at hp₁ hp₂
  obtain ⟨rc₁, hpc₁, hr1Eq⟩ := hp₁
  obtain ⟨rc₂, hpc₂, hr2Eq⟩ := hp₂
  obtain ⟨z₁, hz₁, hrc₁⟩ := evalPureTidModGo_sound (m := m) rfl (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hpc₁ hx₁
  obtain ⟨z₂, hz₂, hrc₂⟩ := evalPureTidModGo_sound (m := m) rfl (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hpc₂ hx₂
  injection hz₁ with ez₁; subst ez₁
  injection hz₂ with ez₂; subst ez₂
  have hdvdZ : (m : ℤ) ∣ 4294967296 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hdvd
  have ha1Mod : addr₁ % (m : ℤ) = r₁ := by
    calc addr₁ % (m : ℤ) = (addr₁ % 4294967296) % (m : ℤ) := (Int.emod_emod_of_dvd _ hdvdZ).symm
      _ = ((x₁ + off₁) % 4294967296) % (m : ℤ) := by rw [hmod₁]
      _ = (x₁ + off₁) % (m : ℤ) := Int.emod_emod_of_dvd _ hdvdZ
      _ = (x₁ % (m : ℤ) + off₁ % (m : ℤ)) % (m : ℤ) := Int.add_emod _ _ _
      _ = (rc₁ + off₁ % (m : ℤ)) % (m : ℤ) := by rw [hrc₁]
      _ = r₁ := hr1Eq
  have ha2Mod : addr₂ % (m : ℤ) = r₂ := by
    calc addr₂ % (m : ℤ) = (addr₂ % 4294967296) % (m : ℤ) := (Int.emod_emod_of_dvd _ hdvdZ).symm
      _ = ((x₂ + off₂) % 4294967296) % (m : ℤ) := by rw [hmod₂]
      _ = (x₂ + off₂) % (m : ℤ) := Int.emod_emod_of_dvd _ hdvdZ
      _ = (x₂ % (m : ℤ) + off₂ % (m : ℤ)) % (m : ℤ) := Int.add_emod _ _ _
      _ = (rc₂ + off₂ % (m : ℤ)) % (m : ℤ) := by rw [hrc₂]
      _ = r₂ := hr2Eq
  unfold checkPureTidModCached at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hchk
  rcases hchk.2 with hsw | hq
  · exact sweepDisjMod_sound hsw t₁ r₁ t₂ r₂ hm₁ hm₂ (fun _ => hne) addr₁ addr₂
      (by rw [← ha1Mod, Int.emod_emod]) (by rw [← ha2Mod, Int.emod_emod])
  · have h1 := List.all_eq_true.mp hq (t₁, r₁) hm₁
    have h2 := List.all_eq_true.mp h1 (t₂, r₂) hm₂
    have hbf : (t₁ == t₂) = false := beq_false_of_ne hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h2
    exact bytesDisjMod_sound h2 ha1Mod ha2Mod

theorem disj_of_pureTidModAllSplit {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ m : Nat} {it₁ it₂ : List (Nat × Nat)}
    {off₁ off₂ : ℤ} {core₁ core₂ : SymTerm} {vs₁ vs₂ : List (Nat × ℤ)}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hmPos : 0 < m) (hdvd : 4294967296 % m = 0)
    (hsp₁ : splitOffset32 1 0 16 a₁.addr = (off₁, core₁))
    (hsp₂ : splitOffset32 1 0 16 a₂.addr = (off₂, core₂))
    (hev₁ : evalTidList (fun t => (evalPureTidModGo 64 m t core₁).map fun r => (r + off₁ % (m : ℤ)) % (m : ℤ))
      (activeTids S.ntid a₁.guard) = some vs₁)
    (hev₂ : evalTidList (fun t => (evalPureTidModGo 64 m t core₂).map fun r => (r + off₂ % (m : ℤ)) % (m : ℤ))
      (activeTids S.ntid a₂.guard) = some vs₂)
    (hchk : checkPureTidModAllCached m (some vs₁) (some vs₂) a₁.bytes a₂.bytes = true) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  intro addr₁ addr₂ ha1 ha2
  have hv₁ : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ = some (.int addr₁) := by
    unfold evalInt at ha1
    cases hv : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ with
    | none => rw [hv] at ha1; cases ha1
    | some v => rw [hv] at ha1; cases v with | int z => simp at ha1; subst ha1; rfl | _ => cases ha1
  have hv₂ : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ = some (.int addr₂) := by
    unfold evalInt at ha2
    cases hv : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ with
    | none => rw [hv] at ha2; cases ha2
    | some v => rw [hv] at ha2; cases v with | int z => simp at ha2; subst ha2; rfl | _ => cases ha2
  have hit₁ : ∀ u, accessValEnv cuts L cid t₁ p₁ it₁ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
    intro u hu; obtain ⟨k, rfl⟩ := hiterNn_accessValEnv cuts L cid t₁ p₁ it₁ 0 u hu; exact ⟨k, rfl, Nat.mod_one k⟩
  have hit₂ : ∀ u, accessValEnv cuts L cid t₂ p₂ it₂ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
    intro u hu; obtain ⟨k, rfl⟩ := hiterNn_accessValEnv cuts L cid t₂ p₂ it₂ 0 u hu; exact ⟨k, rfl, Nat.mod_one k⟩
  obtain ⟨x₁, hx₁, hmod₁⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hit₁ hsp₁ hv₁
  obtain ⟨x₂, hx₂, hmod₂⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hit₂ hsp₂ hv₂
  obtain ⟨r₁, hp₁, hm₁⟩ := evalTidList_mem hev₁ t₁ (mem_activeTids_of_active hocc₁)
  obtain ⟨r₂, hp₂, hm₂⟩ := evalTidList_mem hev₂ t₂ (mem_activeTids_of_active hocc₂)
  simp only [Option.map_eq_some_iff] at hp₁ hp₂
  obtain ⟨rc₁, hpc₁, hr1Eq⟩ := hp₁
  obtain ⟨rc₂, hpc₂, hr2Eq⟩ := hp₂
  obtain ⟨z₁, hz₁, hrc₁⟩ := evalPureTidModGo_sound (m := m) rfl (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hpc₁ hx₁
  obtain ⟨z₂, hz₂, hrc₂⟩ := evalPureTidModGo_sound (m := m) rfl (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hpc₂ hx₂
  injection hz₁ with ez₁; subst ez₁
  injection hz₂ with ez₂; subst ez₂
  have hdvdZ : (m : ℤ) ∣ 4294967296 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hdvd
  have ha1Mod : addr₁ % (m : ℤ) = r₁ := by
    calc addr₁ % (m : ℤ) = (addr₁ % 4294967296) % (m : ℤ) := (Int.emod_emod_of_dvd _ hdvdZ).symm
      _ = ((x₁ + off₁) % 4294967296) % (m : ℤ) := by rw [hmod₁]
      _ = (x₁ + off₁) % (m : ℤ) := Int.emod_emod_of_dvd _ hdvdZ
      _ = (x₁ % (m : ℤ) + off₁ % (m : ℤ)) % (m : ℤ) := Int.add_emod _ _ _
      _ = (rc₁ + off₁ % (m : ℤ)) % (m : ℤ) := by rw [hrc₁]
      _ = r₁ := hr1Eq
  have ha2Mod : addr₂ % (m : ℤ) = r₂ := by
    calc addr₂ % (m : ℤ) = (addr₂ % 4294967296) % (m : ℤ) := (Int.emod_emod_of_dvd _ hdvdZ).symm
      _ = ((x₂ + off₂) % 4294967296) % (m : ℤ) := by rw [hmod₂]
      _ = (x₂ + off₂) % (m : ℤ) := Int.emod_emod_of_dvd _ hdvdZ
      _ = (x₂ % (m : ℤ) + off₂ % (m : ℤ)) % (m : ℤ) := Int.add_emod _ _ _
      _ = (rc₂ + off₂ % (m : ℤ)) % (m : ℤ) := by rw [hrc₂]
      _ = r₂ := hr2Eq
  unfold checkPureTidModAllCached at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hchk
  rcases hchk.2 with hsw | hq
  · exact sweepDisjMod_sound hsw t₁ r₁ t₂ r₂ hm₁ hm₂ (fun h => by cases h) addr₁ addr₂
      (by rw [← ha1Mod, Int.emod_emod]) (by rw [← ha2Mod, Int.emod_emod])
  · have h1 := List.all_eq_true.mp hq (t₁, r₁) hm₁
    have h2 := List.all_eq_true.mp h1 (t₂, r₂) hm₂
    exact bytesDisjMod_sound h2 ha1Mod ha2Mod

theorem checkPureTidModCached_sound {m b₁ b₂ : Nat} {vs₁ vs₂ : List (Nat × ℤ)}
    (h : checkPureTidModCached m (some vs₁) (some vs₂) b₁ b₂ = true) :
    ∀ t₁ r₁ t₂ r₂, (t₁, r₁) ∈ vs₁ → (t₂, r₂) ∈ vs₂ → (true = true → t₁ ≠ t₂) →
      ∀ a b : ℤ, a % (m : ℤ) = r₁ → b % (m : ℤ) = r₂ →
      DisjointMod 4294967296 a b₁ b b₂ := by
  unfold checkPureTidModCached at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  intro t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b ha hb
  rcases h.2 with hsw | hq
  · exact sweepDisjMod_sound hsw t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b
      (by rw [← ha, Int.emod_emod]) (by rw [← hb, Int.emod_emod])
  · have h1 := List.all_eq_true.mp hq (t₁, r₁) hm₁
    have h2 := List.all_eq_true.mp h1 (t₂, r₂) hm₂
    have hbf : (t₁ == t₂) = false := beq_false_of_ne (hne rfl)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h2
    exact bytesDisjMod_sound h2 ha hb

theorem checkPureTidModAllCached_sound {m b₁ b₂ : Nat} {vs₁ vs₂ : List (Nat × ℤ)}
    (h : checkPureTidModAllCached m (some vs₁) (some vs₂) b₁ b₂ = true) :
    ∀ t₁ r₁ t₂ r₂, (t₁, r₁) ∈ vs₁ → (t₂, r₂) ∈ vs₂ → (false = true → t₁ ≠ t₂) →
      ∀ a b : ℤ, a % (m : ℤ) = r₁ → b % (m : ℤ) = r₂ →
      DisjointMod 4294967296 a b₁ b b₂ := by
  unfold checkPureTidModAllCached at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  intro t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b ha hb
  rcases h.2 with hsw | hq
  · exact sweepDisjMod_sound hsw t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b
      (by rw [← ha, Int.emod_emod]) (by rw [← hb, Int.emod_emod])
  · have h1 := List.all_eq_true.mp hq (t₁, r₁) hm₁
    have h2 := List.all_eq_true.mp h1 (t₂, r₂) hm₂
    exact bytesDisjMod_sound h2 ha hb

theorem disj_of_pureTidModSplit_sem {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ m : Nat} {it₁ it₂ : List (Nat × Nat)}
    {off₁ off₂ : ℤ} {core₁ core₂ : SymTerm} {vs₁ vs₂ : List (Nat × ℤ)} {diffOnly : Bool}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ it₂)
    (hne : diffOnly = true → t₁ ≠ t₂) (hmPos : 0 < m) (hdvd : 4294967296 % m = 0)
    (hsp₁ : splitOffset32 1 0 16 a₁.addr = (off₁, core₁))
    (hsp₂ : splitOffset32 1 0 16 a₂.addr = (off₂, core₂))
    (hev₁ : evalTidList (fun t => (evalPureTidModGo 64 m t core₁).map fun r => (r + off₁ % (m : ℤ)) % (m : ℤ))
      (activeTids S.ntid a₁.guard) = some vs₁)
    (hev₂ : evalTidList (fun t => (evalPureTidModGo 64 m t core₂).map fun r => (r + off₂ % (m : ℤ)) % (m : ℤ))
      (activeTids S.ntid a₂.guard) = some vs₂)
    (hsem : ∀ t₁ r₁ t₂ r₂, (t₁, r₁) ∈ vs₁ → (t₂, r₂) ∈ vs₂ → (diffOnly = true → t₁ ≠ t₂) →
      ∀ a b : ℤ, a % (m : ℤ) = r₁ → b % (m : ℤ) = r₂ →
      DisjointMod 4294967296 a a₁.bytes b a₂.bytes) :
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes := by
  intro addr₁ addr₂ ha1 ha2
  have hv₁ : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ = some (.int addr₁) := by
    unfold evalInt at ha1
    cases hv : a₁.addr.evalVal (accessValEnv cuts L cid t₁ p₁ it₁) M₀ with
    | none => rw [hv] at ha1; cases ha1
    | some v => rw [hv] at ha1; cases v with | int z => simp at ha1; subst ha1; rfl | _ => cases ha1
  have hv₂ : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ = some (.int addr₂) := by
    unfold evalInt at ha2
    cases hv : a₂.addr.evalVal (accessValEnv cuts L cid t₂ p₂ it₂) M₀ with
    | none => rw [hv] at ha2; cases ha2
    | some v => rw [hv] at ha2; cases v with | int z => simp at ha2; subst ha2; rfl | _ => cases ha2
  have hit₁ : ∀ u, accessValEnv cuts L cid t₁ p₁ it₁ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
    intro u hu; obtain ⟨k, rfl⟩ := hiterNn_accessValEnv cuts L cid t₁ p₁ it₁ 0 u hu; exact ⟨k, rfl, Nat.mod_one k⟩
  have hit₂ : ∀ u, accessValEnv cuts L cid t₂ p₂ it₂ (.iter 0) = some u → ∃ k : Nat, u = .int k ∧ k % 1 = 0 % 1 := by
    intro u hu; obtain ⟨k, rfl⟩ := hiterNn_accessValEnv cuts L cid t₂ p₂ it₂ 0 u hu; exact ⟨k, rfl, Nat.mod_one k⟩
  obtain ⟨x₁, hx₁, hmod₁⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hit₁ hsp₁ hv₁
  obtain ⟨x₂, hx₂, hmod₂⟩ := splitOffset32_sound (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hit₂ hsp₂ hv₂
  obtain ⟨r₁, hp₁, hm₁⟩ := evalTidList_mem hev₁ t₁ (mem_activeTids_of_active hocc₁)
  obtain ⟨r₂, hp₂, hm₂⟩ := evalTidList_mem hev₂ t₂ (mem_activeTids_of_active hocc₂)
  simp only [Option.map_eq_some_iff] at hp₁ hp₂
  obtain ⟨rc₁, hpc₁, hr1Eq⟩ := hp₁
  obtain ⟨rc₂, hpc₂, hr2Eq⟩ := hp₂
  obtain ⟨z₁, hz₁, hrc₁⟩ := evalPureTidModGo_sound (m := m) rfl (hintEnv_accessValEnv cuts L cid t₁ p₁ it₁) hpc₁ hx₁
  obtain ⟨z₂, hz₂, hrc₂⟩ := evalPureTidModGo_sound (m := m) rfl (hintEnv_accessValEnv cuts L cid t₂ p₂ it₂) hpc₂ hx₂
  injection hz₁ with ez₁; subst ez₁
  injection hz₂ with ez₂; subst ez₂
  have hdvdZ : (m : ℤ) ∣ 4294967296 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hdvd
  have ha1Mod : addr₁ % (m : ℤ) = r₁ := by
    calc addr₁ % (m : ℤ) = (addr₁ % 4294967296) % (m : ℤ) := (Int.emod_emod_of_dvd _ hdvdZ).symm
      _ = ((x₁ + off₁) % 4294967296) % (m : ℤ) := by rw [hmod₁]
      _ = (x₁ + off₁) % (m : ℤ) := Int.emod_emod_of_dvd _ hdvdZ
      _ = (x₁ % (m : ℤ) + off₁ % (m : ℤ)) % (m : ℤ) := Int.add_emod _ _ _
      _ = (rc₁ + off₁ % (m : ℤ)) % (m : ℤ) := by rw [hrc₁]
      _ = r₁ := hr1Eq
  have ha2Mod : addr₂ % (m : ℤ) = r₂ := by
    calc addr₂ % (m : ℤ) = (addr₂ % 4294967296) % (m : ℤ) := (Int.emod_emod_of_dvd _ hdvdZ).symm
      _ = ((x₂ + off₂) % 4294967296) % (m : ℤ) := by rw [hmod₂]
      _ = (x₂ + off₂) % (m : ℤ) := Int.emod_emod_of_dvd _ hdvdZ
      _ = (x₂ % (m : ℤ) + off₂ % (m : ℤ)) % (m : ℤ) := Int.add_emod _ _ _
      _ = (rc₂ + off₂ % (m : ℤ)) % (m : ℤ) := by rw [hrc₂]
      _ = r₂ := hr2Eq
  exact hsem t₁ r₁ t₂ r₂ hm₁ hm₂ hne addr₁ addr₂ ha1Mod ha2Mod

/-- Check top-level `bar.sync 0` rule using pre-verified barrier item indices `barIdxs` (O(1)). -/
def checkTopBar0RuleWithBarIdxs (S : DrfSummary) (barIdxs : List (Option (List Nat)))
    (a₁ a₂ : SharedAccessSummary) (barIdx : Nat) : Bool :=
  !a₁.engine && (a₁.async || !a₂.async) &&
  match S.sync.groups[a₁.group]?, barIdxs[a₁.group]?, S.sync.groups[a₂.group]?, barIdxs[a₂.group]? with
  | some grp₁, some (some idxs₁), some grp₂, some (some idxs₂) =>
    let sk₁ := skelFromIdxs grp₁.items idxs₁
    let sk₂ := skelFromIdxs grp₂.items idxs₂
    match sk₁[barIdx]?, sk₂[barIdx]? with
    | some (bp₁, gb₁), some (bp₂, gb₂) =>
      symTermEq gb₁ gb₂ &&
      isUniformTerm gb₁ &&
      guardPrefixEq barIdx sk₁ sk₂ &&
      (guardImplies a₁.guard gb₁ || guardImplies a₂.guard gb₁) &&
      checkSyncPathLeBar a₁.syncPath bp₁ &&
      checkBarLtSyncPath bp₂ a₂.syncPath
    | _, _ => false
  | _, _, _, _ => false

private theorem checkTopBar0Rule_of_barIdxs {S : DrfSummary} {barIdxs : List (Option (List Nat))}
    (hbar : checkPrecompBarIdxs S barIdxs = true) {a₁ a₂ : SharedAccessSummary} {barIdx : Nat}
    (h : checkTopBar0RuleWithBarIdxs S barIdxs a₁ a₂ barIdx = true) :
    checkTopBar0Rule S a₁ a₂ barIdx = true := by
  unfold checkTopBar0RuleWithBarIdxs at h
  unfold checkTopBar0Rule
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hb := h.2
  cases hg₁ : S.sync.groups[a₁.group]? with
  | none => rw [hg₁] at hb; cases hb
  | some grp₁ =>
    cases hi₁ : barIdxs[a₁.group]? with
    | none => rw [hg₁, hi₁] at hb; cases hb
    | some o₁ =>
      cases o₁ with
      | none => rw [hg₁, hi₁] at hb; cases hb
      | some idxs₁ =>
        cases hg₂ : S.sync.groups[a₂.group]? with
        | none => rw [hg₁, hi₁, hg₂] at hb; cases hb
        | some grp₂ =>
          cases hi₂ : barIdxs[a₂.group]? with
          | none => rw [hg₁, hi₁, hg₂, hi₂] at hb; cases hb
          | some o₂ =>
            cases o₂ with
            | none => rw [hg₁, hi₁, hg₂, hi₂] at hb; cases hb
            | some idxs₂ =>
              rw [hg₁, hi₁, hg₂, hi₂] at hb
              simp only [precompBarIdxs_get hbar hg₁ hi₁, precompBarIdxs_get hbar hg₂ hi₂]
              exact hb

/-- Check 2-hop `cp.async` → `bar.sync 0` rule using pre-verified barrier item indices `barIdxs`. -/
def checkCpTopBar0RuleWithBarIdxs (S : DrfSummary) (barIdxs : List (Option (List Nat)))
    (a₁ a₂ : SharedAccessSummary) (barIdx : Nat) : Bool :=
  a₁.engine && a₁.iters.isEmpty && (a₁.async || !a₂.async) &&
  match a₁.syncPath, S.sync.groups[a₁.group]?, barIdxs[a₁.group]?, S.sync.groups[a₂.group]?, barIdxs[a₂.group]? with
  | [pIss], some grp₁, some (some idxs₁), some grp₂, some (some idxs₂) =>
    let sk₁ := skelFromIdxs grp₁.items idxs₁
    let sk₂ := skelFromIdxs grp₂.items idxs₂
    match sk₁[barIdx]?, sk₂[barIdx]? with
    | some (_, gb₁), some (bp₂, gb₂) =>
      symTermEq gb₁ gb₂ &&
      isUniformTerm gb₁ &&
      guardPrefixEq barIdx sk₁ sk₂ &&
      (guardImplies a₁.guard gb₁ || guardImplies a₂.guard gb₁) &&
      checkBarLtSyncPath bp₂ a₂.syncPath &&
      grp₁.items.any (fun item =>
        match item with
        | .op _ p' gIss (.cpIssue sl sl') _ =>
          p' == pIss && symTermEq sl sl' && noIterOrPartVar gIss && guardImplies a₁.guard gIss &&
          grp₁.items.any (fun witem =>
            match witem with
            | .op _ pWt gWt (.cpWait gr) _ =>
              symTermEq gr sl && noIterOrPartVar gWt && guardImplies a₁.guard gWt &&
              hasTopCpWaitBeforeBar0 pWt gWt sl barIdx grp₁.items
            | _ => false)
        | _ => false)
    | _, _ => false
  | _, _, _, _, _ => false

private theorem checkCpTopBar0Rule_of_barIdxs {S : DrfSummary} {barIdxs : List (Option (List Nat))}
    (hbar : checkPrecompBarIdxs S barIdxs = true) {a₁ a₂ : SharedAccessSummary} {barIdx : Nat}
    (h : checkCpTopBar0RuleWithBarIdxs S barIdxs a₁ a₂ barIdx = true) :
    checkCpTopBar0Rule S a₁ a₂ barIdx = true := by
  unfold checkCpTopBar0RuleWithBarIdxs at h
  unfold checkCpTopBar0Rule
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hb := h.2
  cases hsp : a₁.syncPath with
  | nil => rw [hsp] at hb; cases hb
  | cons pIss rest =>
    cases rest with
    | cons _ _ => rw [hsp] at hb; cases hb
    | nil =>
      cases hg₁ : S.sync.groups[a₁.group]? with
      | none => rw [hsp, hg₁] at hb; cases hb
      | some grp₁ =>
        cases hi₁ : barIdxs[a₁.group]? with
        | none => rw [hsp, hg₁, hi₁] at hb; cases hb
        | some o₁ =>
          cases o₁ with
          | none => rw [hsp, hg₁, hi₁] at hb; cases hb
          | some idxs₁ =>
            cases hg₂ : S.sync.groups[a₂.group]? with
            | none => rw [hsp, hg₁, hi₁, hg₂] at hb; cases hb
            | some grp₂ =>
              cases hi₂ : barIdxs[a₂.group]? with
              | none => rw [hsp, hg₁, hi₁, hg₂, hi₂] at hb; cases hb
              | some o₂ =>
                cases o₂ with
                | none => rw [hsp, hg₁, hi₁, hg₂, hi₂] at hb; cases hb
                | some idxs₂ =>
                  rw [hsp, hg₁, hi₁, hg₂, hi₂] at hb
                  simp only [precompBarIdxs_get hbar hg₁ hi₁, precompBarIdxs_get hbar hg₂ hi₂]
                  exact hb

private theorem checkTopBar0Rule_of_barTable {S : DrfSummary}
    {barIdxs : List (Option (List Nat))} {a₁ a₂ : SharedAccessSummary} {barIdx : Nat} {imp₁ imp₂ : Bool}
    (hbar : checkPrecompBarIdxs S barIdxs = true)
    (hpair : checkBarPairWithIdxs S barIdxs a₁.group a₂.group barIdx = true)
    (hbef : checkAccBeforeBar0 S barIdxs a₁ barIdx imp₁ = true)
    (haft : checkAccAfterBar0 S barIdxs a₂ barIdx imp₂ = true)
    (himp : (imp₁ || imp₂) = true) (heng : a₁.engine = false)
    (hproxy : (a₁.async || !a₂.async) = true) :
    checkTopBar0Rule S a₁ a₂ barIdx = true := by
  apply checkTopBar0Rule_of_barIdxs hbar
  unfold checkBarPairWithIdxs at hpair
  unfold checkAccBeforeBar0 at hbef
  unfold checkAccAfterBar0 at haft
  unfold checkTopBar0RuleWithBarIdxs
  cases hg₁ : S.sync.groups[a₁.group]? with
  | none => rw [hg₁] at hpair; cases hpair
  | some grp₁ =>
    cases hi₁ : barIdxs[a₁.group]? with
    | none => rw [hg₁, hi₁] at hpair; cases hpair
    | some o₁ =>
      cases o₁ with
      | none => rw [hg₁, hi₁] at hpair; cases hpair
      | some idxs₁ =>
        cases hg₂ : S.sync.groups[a₂.group]? with
        | none => rw [hg₁, hi₁, hg₂] at hpair; cases hpair
        | some grp₂ =>
          cases hi₂ : barIdxs[a₂.group]? with
          | none => rw [hg₁, hi₁, hg₂, hi₂] at hpair; cases hpair
          | some o₂ =>
            cases o₂ with
            | none => rw [hg₁, hi₁, hg₂, hi₂] at hpair; cases hpair
            | some idxs₂ =>
              rw [hg₁, hi₁, hg₂, hi₂] at hpair
              rw [hg₁, hi₁] at hbef
              rw [hg₂, hi₂] at haft
              dsimp only at hpair hbef haft
              cases hsk₁ : (skelFromIdxs grp₁.items idxs₁)[barIdx]? with
              | none => rw [hsk₁] at hpair; cases hpair
              | some p₁ =>
                cases hsk₂ : (skelFromIdxs grp₂.items idxs₂)[barIdx]? with
                | none => rw [hsk₁, hsk₂] at hpair; cases hpair
                | some p₂ =>
                  rcases p₁ with ⟨bp₁, gb₁⟩; rcases p₂ with ⟨bp₂, gb₂⟩
                  rw [hsk₁, hsk₂] at hpair; rw [hsk₁] at hbef; rw [hsk₂] at haft
                  simp only [Bool.and_eq_true, Bool.or_eq_true, heng, Bool.not_false, ↓reduceIte] at hpair hbef haft himp ⊢
                  have hgbEq : gb₁ = gb₂ := (symTermEq_iff _ _).mp hpair.1.1
                  have hor : guardImplies a₁.guard gb₁ = true ∨ guardImplies a₂.guard gb₁ = true := by
                    rcases himp with rfl | rfl
                    · left; simpa using hbef.1
                    · right; rw [hgbEq]; simpa using haft.1
                  simp only [hproxy, hg₁, hi₁, hg₂, hi₂, hsk₁, hsk₂, hpair.1.1, hpair.1.2, hpair.2, hbef.2, haft.2,
                    Bool.and_eq_true, Bool.or_eq_true, and_true, true_and]
                  exact ⟨by simpa [Bool.or_eq_true] using hproxy, hor⟩

private theorem checkCpTopBar0Rule_of_barTable {S : DrfSummary}
    {barIdxs : List (Option (List Nat))} {a₁ a₂ : SharedAccessSummary} {barIdx : Nat} {imp₁ imp₂ : Bool}
    (hbar : checkPrecompBarIdxs S barIdxs = true)
    (hpair : checkBarPairWithIdxs S barIdxs a₁.group a₂.group barIdx = true)
    (hbef : checkAccBeforeBar0 S barIdxs a₁ barIdx imp₁ = true)
    (haft : checkAccAfterBar0 S barIdxs a₂ barIdx imp₂ = true)
    (himp : (imp₁ || imp₂) = true) (heng : a₁.engine = true)
    (hproxy : (a₁.async || !a₂.async) = true) :
    checkCpTopBar0Rule S a₁ a₂ barIdx = true := by
  apply checkCpTopBar0Rule_of_barIdxs hbar
  unfold checkBarPairWithIdxs at hpair
  unfold checkAccBeforeBar0 at hbef
  unfold checkAccAfterBar0 at haft
  unfold checkCpTopBar0RuleWithBarIdxs
  cases hg₁ : S.sync.groups[a₁.group]? with
  | none => rw [hg₁] at hpair; cases hpair
  | some grp₁ =>
    cases hi₁ : barIdxs[a₁.group]? with
    | none => rw [hg₁, hi₁] at hpair; cases hpair
    | some o₁ =>
      cases o₁ with
      | none => rw [hg₁, hi₁] at hpair; cases hpair
      | some idxs₁ =>
        cases hg₂ : S.sync.groups[a₂.group]? with
        | none => rw [hg₁, hi₁, hg₂] at hpair; cases hpair
        | some grp₂ =>
          cases hi₂ : barIdxs[a₂.group]? with
          | none => rw [hg₁, hi₁, hg₂, hi₂] at hpair; cases hpair
          | some o₂ =>
            cases o₂ with
            | none => rw [hg₁, hi₁, hg₂, hi₂] at hpair; cases hpair
            | some idxs₂ =>
              rw [hg₁, hi₁, hg₂, hi₂] at hpair
              rw [hg₁, hi₁] at hbef
              rw [hg₂, hi₂] at haft
              dsimp only at hpair hbef haft
              cases hsk₁ : (skelFromIdxs grp₁.items idxs₁)[barIdx]? with
              | none => rw [hsk₁] at hpair; cases hpair
              | some p₁ =>
                cases hsk₂ : (skelFromIdxs grp₂.items idxs₂)[barIdx]? with
                | none => rw [hsk₁, hsk₂] at hpair; cases hpair
                | some p₂ =>
                  rcases p₁ with ⟨bp₁, gb₁⟩; rcases p₂ with ⟨bp₂, gb₂⟩
                  rw [hsk₁, hsk₂] at hpair; rw [hsk₁] at hbef; rw [hsk₂] at haft
                  simp only [Bool.and_eq_true, Bool.or_eq_true, heng, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair hbef haft himp ⊢
                  cases hsp : a₁.syncPath with
                  | nil => rw [hsp] at hbef; cases hbef.2.2
                  | cons pIss rest =>
                    cases rest with
                    | cons _ _ => rw [hsp] at hbef; cases hbef.2.2
                    | nil =>
                      rw [hsp] at hbef
                      have hgbEq : gb₁ = gb₂ := (symTermEq_iff _ _).mp hpair.1.1
                      have hor : guardImplies a₁.guard gb₁ = true ∨ guardImplies a₂.guard gb₁ = true := by
                        rcases himp with rfl | rfl
                        · left; simpa using hbef.1
                        · right; rw [hgbEq]; simpa using haft.1
                      simp only [hbef.2.1, hg₁, hi₁, hg₂, hi₂, hsk₁, hsk₂, hpair.1.1, hpair.1.2, hpair.2,
                        haft.2, hbef.2.2, Bool.and_eq_true, Bool.or_eq_true, and_true, true_and]
                      exact ⟨by simpa [Bool.or_eq_true] using hproxy, hor⟩

/-- Bundled per-access row for zero-indexing sequential upper-triangular replay. -/
structure AccessRow where
  acc : SharedAccessSummary
  barBefore : List (Nat × Bool)
  barAfter : List (Nat × Bool)
  iv? : Option (ℤ × ℤ)
  pureRef? : Option (ℤ × Nat)
  modIdxs : List (Nat × Nat)

def zipAccessRows : List SharedAccessSummary →
    List (List (Nat × Bool) × List (Nat × Bool)) →
    List (Option (ℤ × ℤ)) →
    List (Option (ℤ × Nat)) → List (List (Nat × Nat)) → List AccessRow
  | a :: as, (bef, aft) :: bs, iv :: ivs, p :: ps, m :: ms =>
    { acc := a, barBefore := bef, barAfter := aft, iv? := iv, pureRef? := p, modIdxs := m } ::
      zipAccessRows as bs ivs ps ms
  | _, _, _, _, _ => []

private theorem zipAccessRows_getElem? :
    ∀ {accs : List SharedAccessSummary}
      {bs : List (List (Nat × Bool) × List (Nat × Bool))}
      {ivs : List (Option (ℤ × ℤ))}
      {ps : List (Option (ℤ × Nat))} {ms : List (List (Nat × Nat))}
      {i : Nat} {a : SharedAccessSummary},
      bs.length = accs.length → ivs.length = accs.length → ps.length = accs.length → ms.length = accs.length →
      accs[i]? = some a →
      ∃ row, (zipAccessRows accs bs ivs ps ms)[i]? = some row ∧
        row.acc = a ∧ bs[i]? = some (row.barBefore, row.barAfter) ∧
        ivs[i]? = some row.iv? ∧ ps[i]? = some row.pureRef? ∧ ms[i]? = some row.modIdxs
  | [], _, _, _, _, _, _, _, _, _, _, ha => by simp at ha
  | a₀ :: as, bs, ivs, ps, ms, i, a, hbs, hiv, hp, hm, ha => by
    cases bs with
    | nil => simp at hbs
    | cons b₀ bs' =>
      rcases b₀ with ⟨bef₀, aft₀⟩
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
              exact ⟨{ acc := a₀, barBefore := bef₀, barAfter := aft₀, iv? := iv₀, pureRef? := p₀, modIdxs := m₀ },
                rfl, rfl, rfl, rfl, rfl, rfl⟩
            | succ i' =>
              simp only [List.length_cons, Nat.succ.injEq] at hbs hiv hp hm
              simp only [zipAccessRows, List.getElem?_cons_succ] at ha ⊢
              exact zipAccessRows_getElem? hbs hiv hp hm ha

/-- Pure `O(1)`-per-pair structural upper-triangular walk (zero `getElem?`, zero `upperPairIdx`). -/
def checkRow {α : Type} (f : α → α → TrackedPairRule → Bool) (x : α) :
    List α → List TrackedPairRule → Bool
  | [], [] => true
  | y :: ys, r :: rs => f x y r && checkRow f x ys rs
  | _, _ => false

def checkUpperRows {α : Type} (f : Bool → α → α → TrackedPairRule → Bool) :
    List α → List (List TrackedPairRule) → Bool
  | [], [] => true
  | x :: xs, (r0 :: rs) :: rows =>
    f true x x r0 && checkRow (f false) x xs rs && checkUpperRows f xs rows
  | _, _ => false

private theorem checkRow_sound {α : Type} {f : α → α → TrackedPairRule → Bool} {x : α} :
    ∀ {ys : List α} {rs : List TrackedPairRule},
      checkRow f x ys rs = true →
      ∀ {k : Nat} {y : α}, ys[k]? = some y → ∃ r, f x y r = true
  | [], [], _, _, _, hy => by simp at hy
  | [], _ :: _, h, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _ => by cases h
  | y₀ :: ys, r₀ :: rs, h, k, y, hy => by
    simp only [checkRow, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy
      exact ⟨r₀, h.1⟩
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hy
      exact checkRow_sound h.2 hy

private theorem checkUpperRows_sound {α : Type} {f : Bool → α → α → TrackedPairRule → Bool} :
    ∀ {xs : List α} {rows : List (List TrackedPairRule)},
      checkUpperRows f xs rows = true →
      ∀ {i j : Nat} {x y : α}, i ≤ j → xs[i]? = some x → xs[j]? = some y →
        ∃ r, f (i == j) x y r = true
  | [], [], _, _, _, _, _, _, hx, _ => by simp at hx
  | [], _ :: _, h, _, _, _, _, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _, _, _, _, _ => by cases h
  | _ :: _, [] :: _, h, _, _, _, _, _, _, _ => by cases h
  | x₀ :: xs, (r₀ :: rs) :: rows, h, i, j, x, y, hij, hx, hy => by
    simp only [checkUpperRows, Bool.and_eq_true] at h
    obtain ⟨⟨hdiag, hrow⟩, hrest⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy
        exact ⟨r₀, hdiag⟩
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hy
        exact checkRow_sound hrow hy
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hx hy
        have hbeq : ((i' + 1) == (j' + 1)) = (i' == j') := by by_cases h : i' = j' <;> simp [h]
        rw [hbeq]
        exact checkUpperRows_sound hrest (by omega) hx hy

/-- Check one pair `(x, y)` in O(1) directly on bundled `AccessRow`s using pre-verified tables. -/
def checkTrackedPairRowRule (S : DrfSummary)
    (barPairs : List (Nat × Nat × Nat))
    (pool : List (List (Nat × ℤ)))
    (disjs : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ))
    (isSame : Bool) (x y : AccessRow) : TrackedPairRule → Bool
  | .readOnly => !(x.acc.write || y.acc.write)
  | .benignSameAddr => checkBenignSameAddr x.acc y.acc
  | .topBar0 true barIdx =>
    !x.acc.engine && (x.acc.async || !y.acc.async) && barPairs.contains (x.acc.group, y.acc.group, barIdx) &&
    match x.barBefore.find? (·.1 == barIdx), y.barAfter.find? (·.1 == barIdx) with
    | some (_, imp₁), some (_, imp₂) => imp₁ || imp₂
    | _, _ => false
  | .topBar0 false barIdx =>
    !y.acc.engine && (y.acc.async || !x.acc.async) && barPairs.contains (y.acc.group, x.acc.group, barIdx) &&
    match y.barBefore.find? (·.1 == barIdx), x.barAfter.find? (·.1 == barIdx) with
    | some (_, imp₁), some (_, imp₂) => imp₁ || imp₂
    | _, _ => false
  | .cpTopBar0 true barIdx =>
    x.acc.engine && (x.acc.async || !y.acc.async) && barPairs.contains (x.acc.group, y.acc.group, barIdx) &&
    match x.barBefore.find? (·.1 == barIdx), y.barAfter.find? (·.1 == barIdx) with
    | some (_, imp₁), some (_, imp₂) => imp₁ || imp₂
    | _, _ => false
  | .cpTopBar0 false barIdx =>
    y.acc.engine && (y.acc.async || !x.acc.async) && barPairs.contains (y.acc.group, x.acc.group, barIdx) &&
    match y.barBefore.find? (·.1 == barIdx), x.barAfter.find? (·.1 == barIdx) with
    | some (_, imp₁), some (_, imp₂) => imp₁ || imp₂
    | _, _ => false
  | .topOneHop true s d => checkTopExplicitOneHop S x.acc y.acc s d
  | .topOneHop false s d => checkTopExplicitOneHop S y.acc x.acc s d
  | .intervalDisj =>
    match x.iv?, y.iv? with
    | some iv₁, some iv₂ => checkIntervalDisjCached (some iv₁) (some iv₂) x.acc.bytes y.acc.bytes
    | _, _ => false
  | .pureTidAll =>
    match x.pureRef?, y.pureRef? with
    | some (o₁, idx₁), some (o₂, idx₂) =>
      disjs.contains (0, false, idx₁, x.acc.bytes, idx₂, y.acc.bytes, (o₂ - o₁) % 4294967296)
    | _, _ => false
  | .pureTidSelf =>
    isSame && x.acc.iters.isEmpty &&
    match x.pureRef? with
    | some (_, idx₁) => disjs.contains (0, true, idx₁, x.acc.bytes, idx₁, x.acc.bytes, 0)
    | none => false
  | .splitTid diff same =>
    match diff with
    | .pureTid =>
      (x.acc.parts == 1) && (y.acc.parts == 1) &&
      match x.pureRef?, y.pureRef? with
      | some (o₁, idx₁), some (o₂, idx₂) =>
        disjs.contains (0, true, idx₁, x.acc.bytes, idx₂, y.acc.bytes, (o₂ - o₁) % 4294967296) &&
        (match same with
         | .diffGroups =>
           match pool[idx₁]? with
           | some vs₁ => vs₁.all (fun p => !pureTidAllowed y.acc.guard p.1)
           | none => false
         | _ => checkSameTidRule S isSame x.acc y.acc same)
      | _, _ => false
    | .pureTidMod m =>
      decide (0 < m) &&
      match x.modIdxs.find? (·.1 == m), y.modIdxs.find? (·.1 == m) with
      | some (_, idx₁), some (_, idx₂) =>
        disjs.contains (m, true, idx₁, x.acc.bytes, idx₂, y.acc.bytes, 0) &&
        (match same with
         | .diffGroups =>
           match pool[idx₁]? with
           | some vs₁ => vs₁.all (fun p => !pureTidAllowed y.acc.guard p.1)
           | none => false
         | _ => checkSameTidRule S isSame x.acc y.acc same)
      | _, _ => false

/-- Check every upper-triangular pair via zero-indexing `checkUpperRows` on pre-verified tables. -/
def DrfSummary.checkTrackedPairRows (S : DrfSummary)
    (barPairs : List (Nat × Nat × Nat))
    (barAccs : List (List (Nat × Bool) × List (Nat × Bool)))
    (ivs : List (Option (ℤ × ℤ)))
    (pool : List (List (Nat × ℤ)))
    (pureRefs : List (Option (ℤ × Nat)))
    (modIdxs : List (List (Nat × Nat)))
    (disjs : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ))
    (ruleRows : List (List TrackedPairRule)) : Bool :=
  checkGroupPartition S &&
  checkUpperRows (checkTrackedPairRowRule S barPairs pool disjs)
    (zipAccessRows S.sharedAccesses barAccs ivs pureRefs modIdxs) ruleRows

theorem diffGroups_of_evalTidList {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t p₁ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    {f : Nat → Option ℤ} {vs₁ : List (Nat × ℤ)}
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t p₁ it₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t p₂ it₂)
    (hev : evalTidList f (activeTids S.ntid a₁.guard) = some vs₁)
    (hall : vs₁.all (fun p => !pureTidAllowed a₂.guard p.1) = true) : False := by
  obtain ⟨z, _, hm⟩ := evalTidList_mem hev t (mem_activeTids_of_active hocc₁)
  have ha₂p : pureTidAllowed a₂.guard t = true := (List.mem_filter.mp (mem_activeTids_of_active hocc₂)).2
  have hnot := List.all_eq_true.mp hall (t, z) hm
  simp [ha₂p] at hnot

/-- Generic proof-tracked shared-memory DRF theorem parameterized by any `PureAddrsSpec`. -/
private theorem DrfSummary.trackedSharedDRF_of_rows_gen {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {barIdxs : List (Option (List Nat))}
    {barPairs : List (Nat × Nat × Nat)}
    {barAccs : List (List (Nat × Bool) × List (Nat × Bool))}
    {ivs : List (Option (ℤ × ℤ))}
    {pool : List (List (Nat × ℤ))}
    {pureRefs : List (Option (ℤ × Nat))}
    {modReps : List (Nat × ℤ × Nat × Nat)}
    {modIdxs : List (List (Nat × Nat))}
    {disjs : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ)}
    {ruleRows : List (List TrackedPairRule)}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hbar : checkPrecompBarTable S barIdxs barPairs barAccs = true)
    (hiv : checkPrecompIntervals S ivs = true)
    (hpure : PureAddrsSpec (𝕜 := 𝕜) S pool pureRefs)
    (hmod : checkPrecompModAddrs S pool modReps modIdxs = true)
    (hdisj : checkPrecompDisj pool disjs = true)
    (hchk : S.checkTrackedPairRows barPairs barAccs ivs pool pureRefs modIdxs disjs ruleRows = true) :
    S.TrackedSharedDRF ms params binding Safe := by
  unfold DrfSummary.checkTrackedPairRows at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hpart, hrows⟩ := hchk
  unfold checkPrecompBarTable at hbar
  simp only [Bool.and_eq_true, beq_iff_eq] at hbar
  obtain ⟨⟨⟨hbarIdxs, hbarPairs⟩, hbarLen⟩, hbarAccs⟩ := hbar
  have hntid : S.ntid = S.sync.ntid := by
    unfold checkGroupPartition at hpart; simp only [Bool.and_eq_true, beq_iff_eq] at hpart; exact hpart.1.1.1
  have hivLen : ivs.length = S.sharedAccesses.length := by
    unfold checkPrecompIntervals at hiv; simp only [Bool.and_eq_true, beq_iff_eq] at hiv; exact hiv.1
  have hpLen : pureRefs.length = S.sharedAccesses.length := hpure.1
  have hmLen : modIdxs.length = S.sharedAccesses.length := by
    unfold checkPrecompModAddrs at hmod; simp only [Bool.and_eq_true, beq_iff_eq] at hmod; exact hmod.1.2
  apply DrfSummary.trackedSharedDRF_of_upper
  intro i hi j hj hij
  unfold DrfSummary.TrackedPairSafe
  have hnoExt := (dynamicCopyWg_false_of_checkGroupPartition hpart).2
  simp only [hnoExt, Bool.false_eq_true, ↓reduceIte]
  cases ha₁ : S.sharedAccesses[i]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp ha₁; omega
  | some a₁ =>
    cases ha₂ : S.sharedAccesses[j]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp ha₂; omega
    | some a₂ =>
      obtain ⟨row₁, hrow₁, hacc₁, hb₁g, hiv₁g, hp₁g, hm₁g⟩ := zipAccessRows_getElem? hbarLen hivLen hpLen hmLen ha₁
      obtain ⟨row₂, hrow₂, hacc₂, hb₂g, hiv₂g, hp₂g, hm₂g⟩ := zipAccessRows_getElem? hbarLen hivLen hpLen hmLen ha₂
      obtain ⟨rule, h2⟩ := checkUpperRows_sound hrows hij hrow₁ hrow₂
      have ha₁Mem : a₁ ∈ S.sharedAccesses := List.mem_of_getElem? ha₁
      have ha₂Mem : a₂ ∈ S.sharedAccesses := List.mem_of_getElem? ha₂
      have hba₁ := List.all_eq_true.mp hbarAccs (a₁, row₁.barBefore, row₁.barAfter) (zip_mem_of_getElem? ha₁ hb₁g)
      have hba₂ := List.all_eq_true.mp hbarAccs (a₂, row₂.barBefore, row₂.barAfter) (zip_mem_of_getElem? ha₂ hb₂g)
      simp only [Bool.and_eq_true] at hba₁ hba₂
      have hsame : i = j → a₁ = a₂ := fun heq => by
        subst heq; rw [ha₁] at ha₂; exact Option.some.inj ha₂
      intro hw L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
      obtain ⟨hE, hN, hG1, _⟩ := hdlf L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
      have handleSame : ∀ (same : SameTidRule), t₁ = t₂ →
          checkSameTidRule S (i == j) a₁ a₂ same = true →
          S.SyncHbOrdered L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ ∨
          ∀ addr₁ addr₂,
            evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
            evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
            DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
            BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
              (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
        intro same hteq hsameChk
        subst hteq
        cases same with
        | diffGroups =>
          have hm₁ := mem_activeTids_of_active hocc₁
          have ha₂p : pureTidAllowed a₂.guard t₁ = true := (List.mem_filter.mp (mem_activeTids_of_active hocc₂)).2
          have hnot := List.all_eq_true.mp hsameChk t₁ hm₁
          simp [ha₂p] at hnot
        | guardContra =>
          exact absurd (guardsContradictSameTid_sound hsameChk hocc₁.2.2.2 hocc₂.2.2.2) id
        | progOrder =>
          exact Or.inl (syncHbOrdered_of_progOrder hsame hocc₁ hocc₂ hne hsameChk)
        | pureTid =>
          right; intro addr₁ addr₂ hev₁ hev₂
          exact Or.inl (disj_of_checkPureTidPairs hocc₁ hocc₂ (Or.inr (Or.inr ⟨rfl, rfl⟩)) hsameChk addr₁ addr₂ hev₁ hev₂)
        | cpTopWait dir =>
          cases dir
          · exact Or.inl (Or.inr (syncBefore_of_checkCpTopWaitRule hpart ha₂Mem hocc₂ hsameChk hE hN hG1))
          · exact Or.inl (Or.inl (syncBefore_of_checkCpTopWaitRule hpart ha₁Mem hocc₁ hsameChk hE hN hG1))
        | cpTopToLoop dir kWt P =>
          cases dir
          · rcases safe_of_checkCpTopToLoopRule hpart ha₂Mem hocc₂ hocc₁ hsameChk hE hN hG1 with hb | hd
            · exact Or.inl (Or.inr hb)
            · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (disjointMod_symm (hd addr₂ addr₁ hev₂ hev₁))
          · rcases safe_of_checkCpTopToLoopRule hpart ha₁Mem hocc₁ hocc₂ hsameChk hE hN hG1 with hb | hd
            · exact Or.inl (Or.inl hb)
            · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (hd addr₁ addr₂ hev₁ hev₂)
        | cpSameLoop dir d P =>
          cases dir
          · dsimp only [checkSameTidRule] at hsameChk
            have hjiEq : (j == i) = (i == j) := by by_cases h : i = j <;> simp [h, Ne.symm]
            have hsame' : j = i → a₂ = a₁ := fun h => (hsame h.symm).symm
            rcases safe_of_checkCpSameLoopRule hpart hsame' ha₂Mem hocc₂ hocc₁ hne.symm (by simpa [hjiEq] using hsameChk) hE hN hG1 with hb | hd
            · exact Or.inl hb.symm
            · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (disjointMod_symm (hd addr₂ addr₁ hev₂ hev₁))
          · rcases safe_of_checkCpSameLoopRule hpart hsame ha₁Mem hocc₁ hocc₂ hne hsameChk hE hN hG1 with hb | hd
            · exact Or.inl hb
            · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (hd addr₁ addr₂ hev₁ hev₂)
        | cpLoopSelfToAfter dir =>
          cases dir
          · exact Or.inl (Or.inr (syncBefore_of_checkCpLoopSelfToAfterRule hpart ha₂Mem hocc₂ hsameChk hE hN hG1))
          · exact Or.inl (Or.inl (syncBefore_of_checkCpLoopSelfToAfterRule hpart ha₁Mem hocc₁ hsameChk hE hN hG1))
        | cpPrevLoopToNextLoop dir kWt P =>
          cases dir
          · rcases safe_of_checkCpPrevLoopToNextLoopRule hpart ha₂Mem hocc₂ hocc₁ hsameChk hE hN hG1 with hb | hd
            · exact Or.inl (Or.inr hb)
            · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (disjointMod_symm (hd addr₂ addr₁ hev₂ hev₁))
          · rcases safe_of_checkCpPrevLoopToNextLoopRule hpart ha₁Mem hocc₁ hocc₂ hsameChk hE hN hG1 with hb | hd
            · exact Or.inl (Or.inl hb)
            · right; intro addr₁ addr₂ hev₁ hev₂; exact Or.inl (hd addr₁ addr₂ hev₁ hev₂)
      cases rule with
      | readOnly =>
        simp only [checkTrackedPairRowRule, hacc₁, hacc₂, Bool.not_eq_true', Bool.or_eq_false_iff] at h2
        rcases hw with h | h <;> simp [h] at h2
      | benignSameAddr =>
        simp only [checkTrackedPairRowRule, hacc₁, hacc₂] at h2
        right; intro addr₁ addr₂ hev₁ hev₂
        exact Or.inr (benign_of_checkBenignSameAddr h2 addr₁ addr₂ hev₁ hev₂)
      | topBar0 dir barIdx =>
        cases dir
        · simp only [checkTrackedPairRowRule, hacc₁, hacc₂, Bool.and_eq_true, Bool.not_eq_true'] at h2
          obtain ⟨⟨⟨heng, hproxy⟩, hbp⟩, hmatch⟩ := h2
          cases hf1 : row₂.barBefore.find? (·.1 == barIdx) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some p1 =>
            cases hf2 : row₁.barAfter.find? (·.1 == barIdx) with
            | none => rw [hf1, hf2] at hmatch; cases hmatch
            | some p2 =>
              rw [hf1, hf2] at hmatch
              have he1 : p1.1 = barIdx := beq_iff_eq.mp (by simpa using List.find?_some hf1)
              have he2 : p2.1 = barIdx := beq_iff_eq.mp (by simpa using List.find?_some hf2)
              have hm1 := List.all_eq_true.mp hba₂.1 p1 (List.mem_of_find?_eq_some hf1)
              have hm2 := List.all_eq_true.mp hba₁.2 p2 (List.mem_of_find?_eq_some hf2)
              rcases p1 with ⟨b1, imp1⟩; rcases p2 with ⟨b2, imp2⟩
              simp only at he1 he2; subst he1; subst he2
              have hpOk := List.all_eq_true.mp hbarPairs _ (List.contains_iff_mem.mp hbp)
              exact Or.inl (Or.inr (syncBefore_of_checkTopBar0Rule hpart ha₂Mem ha₁Mem hocc₂ hocc₁
                (checkTopBar0Rule_of_barTable hbarIdxs hpOk hm1 hm2 hmatch heng hproxy) hE hN hG1))
        · simp only [checkTrackedPairRowRule, hacc₁, hacc₂, Bool.and_eq_true, Bool.not_eq_true'] at h2
          obtain ⟨⟨⟨heng, hproxy⟩, hbp⟩, hmatch⟩ := h2
          cases hf1 : row₁.barBefore.find? (·.1 == barIdx) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some p1 =>
            cases hf2 : row₂.barAfter.find? (·.1 == barIdx) with
            | none => rw [hf1, hf2] at hmatch; cases hmatch
            | some p2 =>
              rw [hf1, hf2] at hmatch
              have he1 : p1.1 = barIdx := beq_iff_eq.mp (by simpa using List.find?_some hf1)
              have he2 : p2.1 = barIdx := beq_iff_eq.mp (by simpa using List.find?_some hf2)
              have hm1 := List.all_eq_true.mp hba₁.1 p1 (List.mem_of_find?_eq_some hf1)
              have hm2 := List.all_eq_true.mp hba₂.2 p2 (List.mem_of_find?_eq_some hf2)
              rcases p1 with ⟨b1, imp1⟩; rcases p2 with ⟨b2, imp2⟩
              simp only at he1 he2; subst he1; subst he2
              have hpOk := List.all_eq_true.mp hbarPairs _ (List.contains_iff_mem.mp hbp)
              exact Or.inl (Or.inl (syncBefore_of_checkTopBar0Rule hpart ha₁Mem ha₂Mem hocc₁ hocc₂
                (checkTopBar0Rule_of_barTable hbarIdxs hpOk hm1 hm2 hmatch heng hproxy) hE hN hG1))
      | cpTopBar0 dir barIdx =>
        cases dir
        · simp only [checkTrackedPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨heng, hproxy⟩, hbp⟩, hmatch⟩ := h2
          cases hf1 : row₂.barBefore.find? (·.1 == barIdx) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some p1 =>
            cases hf2 : row₁.barAfter.find? (·.1 == barIdx) with
            | none => rw [hf1, hf2] at hmatch; cases hmatch
            | some p2 =>
              rw [hf1, hf2] at hmatch
              have he1 : p1.1 = barIdx := beq_iff_eq.mp (by simpa using List.find?_some hf1)
              have he2 : p2.1 = barIdx := beq_iff_eq.mp (by simpa using List.find?_some hf2)
              have hm1 := List.all_eq_true.mp hba₂.1 p1 (List.mem_of_find?_eq_some hf1)
              have hm2 := List.all_eq_true.mp hba₁.2 p2 (List.mem_of_find?_eq_some hf2)
              rcases p1 with ⟨b1, imp1⟩; rcases p2 with ⟨b2, imp2⟩
              simp only at he1 he2; subst he1; subst he2
              have hpOk := List.all_eq_true.mp hbarPairs _ (List.contains_iff_mem.mp hbp)
              exact Or.inl (Or.inr (syncBefore_of_checkCpTopBar0Rule hpart ha₂Mem ha₁Mem hocc₂ hocc₁
                (checkCpTopBar0Rule_of_barTable hbarIdxs hpOk hm1 hm2 hmatch heng hproxy) hE hN hG1))
        · simp only [checkTrackedPairRowRule, hacc₁, hacc₂, Bool.and_eq_true] at h2
          obtain ⟨⟨⟨heng, hproxy⟩, hbp⟩, hmatch⟩ := h2
          cases hf1 : row₁.barBefore.find? (·.1 == barIdx) with
          | none => rw [hf1] at hmatch; cases hmatch
          | some p1 =>
            cases hf2 : row₂.barAfter.find? (·.1 == barIdx) with
            | none => rw [hf1, hf2] at hmatch; cases hmatch
            | some p2 =>
              rw [hf1, hf2] at hmatch
              have he1 : p1.1 = barIdx := beq_iff_eq.mp (by simpa using List.find?_some hf1)
              have he2 : p2.1 = barIdx := beq_iff_eq.mp (by simpa using List.find?_some hf2)
              have hm1 := List.all_eq_true.mp hba₁.1 p1 (List.mem_of_find?_eq_some hf1)
              have hm2 := List.all_eq_true.mp hba₂.2 p2 (List.mem_of_find?_eq_some hf2)
              rcases p1 with ⟨b1, imp1⟩; rcases p2 with ⟨b2, imp2⟩
              simp only at he1 he2; subst he1; subst he2
              have hpOk := List.all_eq_true.mp hbarPairs _ (List.contains_iff_mem.mp hbp)
              exact Or.inl (Or.inl (syncBefore_of_checkCpTopBar0Rule hpart ha₁Mem ha₂Mem hocc₁ hocc₂
                (checkCpTopBar0Rule_of_barTable hbarIdxs hpOk hm1 hm2 hmatch heng hproxy) hE hN hG1))
      | topOneHop dir s d =>
        cases dir
        · simp only [checkTrackedPairRowRule, hacc₁, hacc₂] at h2
          exact Or.inl (Or.inr (syncBefore_of_checkTopExplicitOneHop hpart ha₂Mem ha₁Mem hocc₂ hocc₁ h2 hE hN hG1))
        · simp only [checkTrackedPairRowRule, hacc₁, hacc₂] at h2
          exact Or.inl (Or.inl (syncBefore_of_checkTopExplicitOneHop hpart ha₁Mem ha₂Mem hocc₁ hocc₂ h2 hE hN hG1))
      | intervalDisj =>
        simp only [checkTrackedPairRowRule, hacc₁, hacc₂] at h2
        cases ho₁ : row₁.iv? with
        | none => rw [ho₁] at h2; cases h2
        | some iv₁ =>
          cases ho₂ : row₂.iv? with
          | none => rw [ho₁, ho₂] at h2; cases h2
          | some iv₂ =>
            rw [ho₁, ho₂] at h2; dsimp only at h2
            rw [ho₁] at hiv₁g; rw [ho₂] at hiv₂g
            have hRule : checkIntervalDisjRule S a₁ a₂ = true := by
              rw [← checkIntervalDisjCached_eq,
                  precompIntervals_get hiv ha₁ hiv₁g, precompIntervals_get hiv ha₂ hiv₂g]
              exact h2
            right; intro addr₁ addr₂ hev₁ hev₂
            exact Or.inl (disj_of_checkIntervalDisjRule hntid hcid hcuts hocc₁ hocc₂ hRule addr₁ addr₂ hev₁ hev₂)
      | pureTidAll =>
        simp only [checkTrackedPairRowRule, hacc₁, hacc₂] at h2
        cases ho₁ : row₁.pureRef? with
        | none => rw [ho₁] at h2; cases h2
        | some p1 =>
          cases ho₂ : row₂.pureRef? with
          | none => rw [ho₁, ho₂] at h2; cases h2
          | some p2 =>
            rcases p1 with ⟨o₁, idx₁⟩; rcases p2 with ⟨o₂, idx₂⟩
            rw [ho₁, ho₂] at h2; dsimp only at h2
            rw [ho₁] at hp₁g; rw [ho₂] at hp₂g
            obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpure.2 ha₁ hp₁g
            obtain ⟨core₂, vs₂, hsp₂, hpool₂, hev₂⟩ := hpure.2 ha₂ hp₂g
            have hcached := precompDisj_pure_get hdisj (List.contains_iff_mem.mp h2) hpool₁ hpool₂
            right; intro addr₁ addr₂ he1 he2
            exact Or.inl (disj_of_pureTidSplit (diffOnly := false) hocc₁ hocc₂ (fun h => by cases h)
              hsp₁ hsp₂ (hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁) (hev₂ L cid M₀ cuts t₂ p₂ it₂ hocc₂) hcached addr₁ addr₂ he1 he2)
      | pureTidSelf =>
        simp only [checkTrackedPairRowRule, hacc₁, hacc₂, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
        obtain ⟨⟨heqij, hnil⟩, hrest⟩ := h2
        have haeq : a₁ = a₂ := hsame heqij
        subst heqij; subst haeq
        cases ho₁ : row₁.pureRef? with
        | none => rw [ho₁] at hrest; cases hrest
        | some pr1 =>
          rcases pr1 with ⟨o₁, idx₁⟩
          rw [ho₁] at hrest hp₁g
          obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpure.2 ha₁ hp₁g
          have hcached := precompDisj_pure_get hdisj (List.contains_iff_mem.mp hrest) hpool₁ hpool₁
          have hdelta0 : (o₁ - o₁) % 4294967296 = 0 := by simp
          have hit1 : it₁ = [] := validIters_nil_eq (by have hv := hocc₁.2.2.1; rwa [hnil] at hv)
          have hit2 : it₂ = [] := validIters_nil_eq (by have hv := hocc₂.2.2.1; rwa [hnil] at hv)
          have hkeyNe : t₁ * a₁.parts + p₁ ≠ t₂ * a₁.parts + p₂ := by
            intro heq
            have hp1Lt : p₁ < a₁.parts := hocc₁.2.1
            have hp2Lt : p₂ < a₁.parts := hocc₂.2.1
            have hpos : 0 < a₁.parts := by omega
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
            hsp₁ hsp₁ (hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁) (hev₁ L cid M₀ cuts t₂ p₂ it₂ hocc₂) (by rwa [hdelta0]) addr₁ addr₂ he1 he2)
      | splitTid diff same =>
        simp only [checkTrackedPairRowRule, hacc₁, hacc₂] at h2
        cases diff with
        | pureTid =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨⟨hp1Eq, hp2Eq⟩, h2⟩ := h2
          cases ho₁ : row₁.pureRef? with
          | none => rw [ho₁] at h2; cases h2
          | some p1 =>
            cases ho₂ : row₂.pureRef? with
            | none => rw [ho₁, ho₂] at h2; cases h2
            | some p2 =>
              rcases p1 with ⟨o₁, idx₁⟩; rcases p2 with ⟨o₂, idx₂⟩
              rw [ho₁, ho₂] at h2; simp only [Bool.and_eq_true] at h2
              obtain ⟨hdiff, hsameChk⟩ := h2
              rw [ho₁] at hp₁g; rw [ho₂] at hp₂g
              obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpure.2 ha₁ hp₁g
              obtain ⟨core₂, vs₂, hsp₂, hpool₂, hev₂⟩ := hpure.2 ha₂ hp₂g
              by_cases hteq : t₁ = t₂
              · cases same with
                | diffGroups =>
                  subst hteq
                  rw [hpool₁] at hsameChk
                  obtain ⟨z₁, _, hm₁⟩ := hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁
                  have hp1_0 : p₁ = 0 := by have := hocc₁.2.1; omega
                  rw [hp1Eq, hp1_0, Nat.mul_one, Nat.add_zero] at hm₁
                  have ha₂p : pureTidAllowed a₂.guard t₁ = true := (List.mem_filter.mp (mem_activeTids_of_active hocc₂)).2
                  have hnot := List.all_eq_true.mp hsameChk (t₁, z₁) hm₁
                  simp [ha₂p] at hnot
                | _ => exact handleSame _ hteq hsameChk
              · have hcached := precompDisj_pure_get hdisj (List.contains_iff_mem.mp hdiff) hpool₁ hpool₂
                have hkeyNe : t₁ * a₁.parts + p₁ ≠ t₂ * a₂.parts + p₂ := by
                  have h1 : p₁ = 0 := by have := hocc₁.2.1; omega
                  have h2 : p₂ = 0 := by have := hocc₂.2.1; omega
                  rw [hp1Eq, hp2Eq, h1, h2]; omega
                right; intro addr₁ addr₂ he1 he2
                exact Or.inl (disj_of_pureTidSplit hocc₁ hocc₂ (fun _ => hkeyNe)
                  hsp₁ hsp₂ (hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁) (hev₂ L cid M₀ cuts t₂ p₂ it₂ hocc₂) hcached addr₁ addr₂ he1 he2)
        | pureTidMod m =>
          dsimp only at h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          obtain ⟨hmPos, h2⟩ := h2
          cases hf₁ : row₁.modIdxs.find? (·.1 == m) with
          | none => rw [hf₁] at h2; cases h2
          | some p₁m =>
            cases hf₂ : row₂.modIdxs.find? (·.1 == m) with
            | none => rw [hf₁, hf₂] at h2; cases h2
            | some p₂m =>
              rw [hf₁, hf₂] at h2
              have hm₁Mem : p₁m ∈ row₁.modIdxs := List.mem_of_find?_eq_some hf₁
              have hm₂Mem : p₂m ∈ row₂.modIdxs := List.mem_of_find?_eq_some hf₂
              have hm₁Eq : p₁m.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf₁)
              have hm₂Eq : p₂m.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf₂)
              rcases p₁m with ⟨m₁, idx₁⟩; rcases p₂m with ⟨m₂, idx₂⟩
              simp only at hm₁Eq hm₂Eq; subst hm₁Eq; subst hm₂Eq
              simp only [Bool.and_eq_true] at h2
              obtain ⟨hdiff, hsameChk⟩ := h2
              obtain ⟨off₁, core₁, vs₁, hm1Pos, hdvd, hsp₁, hpool₁, hev₁⟩ := precompModAddrs_get hmod ha₁ hm₁g hm₁Mem
              obtain ⟨off₂, core₂, vs₂, _, _, hsp₂, hpool₂, hev₂⟩ := precompModAddrs_get hmod ha₂ hm₂g hm₂Mem
              by_cases hteq : t₁ = t₂
              · cases same with
                | diffGroups =>
                  subst hteq
                  rw [hpool₁] at hsameChk
                  exact absurd (diffGroups_of_evalTidList hocc₁ hocc₂ hev₁ hsameChk) id
                | _ => exact handleSame _ hteq hsameChk
              · have hcached := precompDisj_mod_get hdisj (by omega) (List.contains_iff_mem.mp hdiff) hpool₁ hpool₂
                right; intro addr₁ addr₂ he1 he2
                exact Or.inl (disj_of_pureTidModSplit hocc₁ hocc₂ hteq hm1Pos hdvd
                  hsp₁ hsp₂ hev₁ hev₂ hcached addr₁ addr₂ he1 he2)

/-- Master Proof-Tracked Shared-Memory DRF Theorem with zero-indexing O(1) row replay & factored tables. -/
theorem DrfSummary.trackedSharedDRF_of_rows {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {barIdxs : List (Option (List Nat))}
    {barPairs : List (Nat × Nat × Nat)}
    {barAccs : List (List (Nat × Bool) × List (Nat × Bool))}
    {ivs : List (Option (ℤ × ℤ))}
    {pool : List (List (Nat × ℤ))}
    {pureReps : List (Nat × Nat)}
    {pureRefs : List (Option (ℤ × Nat))}
    {modReps : List (Nat × ℤ × Nat × Nat)}
    {modIdxs : List (List (Nat × Nat))}
    {disjs : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ)}
    {ruleRows : List (List TrackedPairRule)}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hbar : checkPrecompBarTable S barIdxs barPairs barAccs = true)
    (hiv : checkPrecompIntervals S ivs = true)
    (hpure : checkPrecompPureAddrs S pool pureReps pureRefs = true)
    (hmod : checkPrecompModAddrs S pool modReps modIdxs = true)
    (hdisj : checkPrecompDisj pool disjs = true)
    (hchk : S.checkTrackedPairRows barPairs barAccs ivs pool pureRefs modIdxs disjs ruleRows = true) :
    S.TrackedSharedDRF ms params binding Safe :=
  DrfSummary.trackedSharedDRF_of_rows_gen hdlf hbar hiv (pureAddrsSpec_of_check hpure) hmod hdisj hchk

/-- Master Proof-Tracked Shared-Memory DRF Theorem with shared-`SymDag` pure address replay. -/
theorem DrfSummary.trackedSharedDRF_of_rows_dag {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding} {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {barIdxs : List (Option (List Nat))}
    {barPairs : List (Nat × Nat × Nat)}
    {barAccs : List (List (Nat × Bool) × List (Nat × Bool))}
    {ivs : List (Option (ℤ × ℤ))}
    {dag : SymDag}
    {pool : List (List (Nat × ℤ))}
    {dagGroups : List (Nat × List (Nat × Nat × Nat))}
    {pureReps : List (Nat × Nat)}
    {pureRefs : List (Option (ℤ × Nat))}
    {modReps : List (Nat × ℤ × Nat × Nat)}
    {modIdxs : List (List (Nat × Nat))}
    {disjs : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ)}
    {ruleRows : List (List TrackedPairRule)}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hbar : checkPrecompBarTable S barIdxs barPairs barAccs = true)
    (hiv : checkPrecompIntervals S ivs = true)
    (hpureDag : checkPrecompPureAddrsDag S dag pool dagGroups pureReps pureRefs = true)
    (hmod : checkPrecompModAddrs S pool modReps modIdxs = true)
    (hdisj : checkPrecompDisj pool disjs = true)
    (hchk : S.checkTrackedPairRows barPairs barAccs ivs pool pureRefs modIdxs disjs ruleRows = true) :
    S.TrackedSharedDRF ms params binding Safe :=
  DrfSummary.trackedSharedDRF_of_rows_gen hdlf hbar hiv (pureAddrsSpec_of_checkDag hpureDag) hmod hdisj hchk

end TrackedDrfCore
end PtxSem.Symbolic.Reconstruct.DlfDrf


