import PtxSem.Semantics.Structured.CTAStep

/-! Fair runs and termination of a CTA. A step is taken by an agent: a thread, a barrier whose round
completes, the in-flight operation at a place of the list, or a warp collective. A run is (weakly)
fair when no agent stays able to step from some point on without stepping after it: a thread
spinning on `mbarrier.try_wait` cannot keep the scheduler from the thread it waits for, nor from a
copy in flight. Termination: no fair run goes on forever, and a run that cannot go on has finished
(or something undefined is about to happen). -/

namespace PtxSem.Semantics

/-- What takes a CTA's steps (a cluster's: its CTAs' barriers by rank, and the cluster's barrier); a
pair allocator operation's early return (`pairEarly`) is the hardware's choice, not the scheduler's. -/
inductive SCTAAgent (n : Nat) where
  | thread (i : Fin n)
  | bar (key : Nat × BarId)
  | cluster
  | async (j : Nat)
  | warp (t₀ : Nat)
  | early (t₀ : Nat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {n : Nat}

namespace SCTAAgent

/-- Agent `g` takes `s` to `s'` (as the steps of `SCTAStep`). -/
def Acts (L : Launch 𝕜) (s s' : SCTAConfig 𝕜 n) : SCTAAgent n → Prop
  | .thread i => ∃ t sh, s.step? L i = some (.next t sh) ∧ s' = { threads := upd s.threads i t, sh := sh }
  | .bar key => s.barDone L key ∧ s' = s.releaseBar L key
  | .cluster => s.clusterDone ∧ s' = s.releaseCluster
  | .async j => ∃ op rs sh, s.sh.inflight[j]? = some op ∧ op.ready s.sh.inflight ∧
      performAsync op s.regs? { s.sh with inflight := s.sh.inflight.eraseIdx j } = .ok (rs, sh) ∧
      s' = { threads := s.setRegs rs, sh := sh }
  | .warp t₀ => ∃ ws ths sh, group s.laneState t₀ = .ok (some ws) ∧ s.early L ws = false ∧
      execWarp L ws s.sh = .ok (ths, sh) ∧
      s' = { threads := fun i => match ths.lookup i.val with
                         | some th => { th := th, cont := (s.threads i).cont.tail }
                         | none => s.threads i
             sh := sh }
  | .early t₀ => ∃ ws sh, group s.laneState t₀ = .ok (some ws) ∧ Semantics.pairEarly L ws s.sh = some sh ∧
      s' = { threads := fun i => if ws.any (·.1 = i.val) then
                         { th := (s.threads i).th.next, cont := (s.threads i).cont.tail } else s.threads i
             sh := sh }

/-- The scheduler owes the agent its steps: every agent but an early return. -/
def Fair : SCTAAgent n → Prop
  | .early _ => False
  | _ => True

/-- Agent `g` can step in `s`. -/
def Enabled (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) (g : SCTAAgent n) : Prop := ∃ s', g.Acts L s s'

end SCTAAgent

/-- The CTA's steps are its agents' steps. -/
theorem sctaStep_iff_agent {L : Launch 𝕜} {s s' : SCTAConfig 𝕜 n} :
    SCTAStep L s s' ↔ ∃ g : SCTAAgent n, g.Acts L s s' := by
  constructor
  · intro h
    cases h with
    | thread h => exact ⟨.thread _, _, _, h, rfl⟩
    | barFire h => exact ⟨.bar _, h, rfl⟩
    | clusterFire h => exact ⟨.cluster, h, rfl⟩
    | pairEarly h1 h2 => exact ⟨.early _, _, _, h1, h2, rfl⟩
    | asyncComplete h1 h2 h3 => exact ⟨.async _, _, _, _, h1, h2, h3, rfl⟩
    | warp h1 h2 h3 => exact ⟨.warp _, _, _, _, h1, h2, h3, rfl⟩
  · rintro ⟨g, hg⟩
    cases g with
    | thread i => obtain ⟨t, sh, h, rfl⟩ := hg; exact .thread h
    | bar a => obtain ⟨h, rfl⟩ := hg; exact .barFire h
    | cluster => obtain ⟨h, rfl⟩ := hg; exact .clusterFire h
    | early t₀ => obtain ⟨ws, sh, h1, h2, rfl⟩ := hg; exact .pairEarly h1 h2
    | async j => obtain ⟨op, rs, sh, h1, h2, h3, rfl⟩ := hg; exact .asyncComplete h1 h2 h3
    | warp t₀ => obtain ⟨ws, ths, sh, h1, h2, h3, rfl⟩ := hg; exact .warp h1 h2 h3

/-- A run is fair: an agent the scheduler owes steps (`SCTAAgent.Fair`) that can step from some point
on steps after it. -/
def SCTAFair (L : Launch 𝕜) (f : ℕ → SCTAConfig 𝕜 n) : Prop :=
  ∀ g : SCTAAgent n, g.Fair → ∀ k₀, (∀ k, k₀ ≤ k → g.Enabled L (f k)) → ∃ k, k₀ ≤ k ∧ g.Acts L (f k) (f (k + 1))

/-- Termination from `s₀`: no fair run goes on forever, and a run that cannot go on has finished (or
something undefined is about to happen). -/
def SCTATerminates (L : Launch 𝕜) (s₀ : SCTAConfig 𝕜 n) : Prop :=
  (¬ ∃ f : ℕ → SCTAConfig 𝕜 n, f 0 = s₀ ∧ (∀ k, SCTAStep L (f k) (f (k + 1))) ∧ SCTAFair L f) ∧
  ∀ s, Relation.ReflTransGen (SCTAStep L) s₀ s → (∀ s', ¬ SCTAStep L s s') →
    SCTAGoesWrong L s ∨ ∀ i, s.exited i

/-- In a deadlock-free CTA, a run that cannot go on has finished (or goes wrong). -/
theorem SCTADeadlockFree.final {L : Launch 𝕜} {s₀ s : SCTAConfig 𝕜 n} (h : SCTADeadlockFree L s₀)
    (hr : Relation.ReflTransGen (SCTAStep L) s₀ s) (hno : ∀ s', ¬ SCTAStep L s s') :
    SCTAGoesWrong L s ∨ ∀ i, s.exited i := by
  by_cases hall : ∀ i, s.exited i
  · exact Or.inr hall
  · by_cases hw : SCTAGoesWrong L s
    · exact Or.inl hw
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      exact absurd ⟨⟨i, hi⟩, hno, hw⟩ (h.not_stuck hr)

end PtxSem.Semantics
