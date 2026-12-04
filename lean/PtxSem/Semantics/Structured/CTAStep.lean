import PtxSem.Semantics.Structured.ThreadStep
import PtxSem.Semantics.CTAStep

/-! CTA-level interleaving semantics of structured code. -/

namespace PtxSem.Semantics

structure SCTAConfig (𝕜 : Type) (n : Nat) where
  threads : Fin n → SThread 𝕜
  sh      : CTAShared 𝕜

/-- A CTA at launch running `body`: as `CTAConfig.init`, each thread's continuation `body`. -/
def SCTAConfig.init {𝕜 : Type} {n : Nat} (body : Stmt) (L : Launch 𝕜) (regs : Fin n → RegFile 𝕜) (gm : Mem 𝕜) :
    SCTAConfig 𝕜 n :=
  { threads := fun i => ⟨(CTAConfig.init L regs gm).threads i, [body]⟩, sh := (CTAConfig.init L regs gm).sh }

namespace SCTAConfig
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {n : Nat}

/-- The next step of thread `i`, if it is running. -/
def step? (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) (i : Fin n) : Option (SOutcome 𝕜) :=
  if (s.threads i).th.status = .running then sexec L i.val (s.threads i) s.sh else none

/-- Exited by `ret`, or finished its continuation. -/
abbrev exited (s : SCTAConfig 𝕜 n) (i : Fin n) : Prop :=
  (s.threads i).th.status = .exited ∨ (s.threads i).cont = []

/-- Lane `t` as warp collectives see it: waiting when running with a collective at the head of its
continuation (its guard true); the instance is the instruction's flat index. -/
def laneState (s : SCTAConfig 𝕜 n) (t : Nat) : LaneState 𝕜 :=
  if h : t < n then
    let st := s.threads ⟨t, h⟩
    if st.th.status = .exited ∨ st.cont.isEmpty then .exited
    else match st.cont with
      | .instr g :: _ =>
        if st.th.status = .running ∧ g.instr.collective?.isSome ∧ g.guard.all (·.holds st.th.regs) then
          .waiting ⟨st.th, g.instr, g.site⟩
        else .busy
      | _ => .busy
  else .absent

def setStatus (t : SThread 𝕜) (st : Status) : SThread 𝕜 := { t with th := { t.th with status := st } }

/-- Barrier `a` of the CTA of rank `r`: its round is complete, as for `CTAConfig.barDone`. -/
def barDone (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) (key : Nat × BarId) : Bool :=
  let r := s.sh.bars key
  !r.warps.isEmpty && match r.count with
    | some c => c ≤ 32 * r.warps.length
    | none => (List.finRange n).all fun i => L.rankOf i.val ≠ key.1 || decide (s.exited i) || r.warps.contains (i.val / 32)

/-- The cluster barrier's round is complete, as for `CTAConfig.clusterDone`. -/
def clusterDone (s : SCTAConfig 𝕜 n) : Bool :=
  !s.sh.clusterWarps.isEmpty && (List.finRange n).all fun i => decide (s.exited i) || s.sh.clusterWarps.contains (i.val / 32)

/-- The lanes `ws` cannot perform their collective yet: they would arrive at a barrier whose round
is complete but not yet reset, they wait at `wgmma.wait_group` for a wgmma in flight, at a tcgen05
wait, allocation or register (`tcBlocked`), or at the cluster's barrier (`clusterBlocked`). -/
def early (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) (ws : List (Nat × Waiting 𝕜)) : Bool :=
  match ws.head?, ws.head?.bind (·.2.barId?) with
  | some (t₀, _), some a => s.barDone L (L.rankOf t₀, a)
  | _, _ => wgWaitBlocked s.sh.inflight ws || tcBlocked L s.sh ws || clusterBlocked s.sh ws

/-- Complete barrier `a`'s round of the CTA of rank `r`: its waiting threads resume, and it resets. -/
def releaseBar (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) (key : Nat × BarId) : SCTAConfig 𝕜 n :=
  { threads := fun j => if (s.threads j).th.status = .atBar key.2 ∧ L.rankOf j.val = key.1 then
      setStatus (s.threads j) .running else s.threads j
    sh := { s.sh with bars := upd s.sh.bars key {} } }

/-- Complete the cluster barrier's round. -/
def releaseCluster (s : SCTAConfig 𝕜 n) : SCTAConfig 𝕜 n :=
  { s with sh := { s.sh with clusterGen := s.sh.clusterGen + 1, clusterWarps := [] } }

/-- Thread `t`'s registers, if there is a thread `t`. -/
def regs? (s : SCTAConfig 𝕜 n) (t : Nat) : Option (RegFile 𝕜) :=
  if h : t < n then some (s.threads ⟨t, h⟩).th.regs else none

/-- The threads, with the register files listed in `rs` replaced. -/
def setRegs (s : SCTAConfig 𝕜 n) (rs : List (Nat × RegFile 𝕜)) : Fin n → SThread 𝕜 :=
  fun i => match rs.lookup i.val with
    | some rf => { s.threads i with th := { (s.threads i).th with regs := rf } }
    | none => s.threads i

end SCTAConfig

inductive SCTAStep {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {n : Nat} (L : Launch 𝕜) : SCTAConfig 𝕜 n → SCTAConfig 𝕜 n → Prop where
  /-- One thread takes one step. -/
  | thread {s : SCTAConfig 𝕜 n} {i : Fin n} {t : SThread 𝕜} {sh : CTAShared 𝕜} :
      s.step? L i = some (.next t sh) →
      SCTAStep L s { threads := upd s.threads i t, sh := sh }
  /-- Barrier `a`'s round of the CTA of rank `r` completes. -/
  | barFire {s : SCTAConfig 𝕜 n} {key : Nat × BarId} : s.barDone L key → SCTAStep L s (s.releaseBar L key)
  /-- The cluster barrier's round completes. -/
  | clusterFire {s : SCTAConfig 𝕜 n} : s.clusterDone → SCTAStep L s s.releaseCluster
  /-- An async agent performs the `j`-th in-flight operation, possibly writing threads' registers. -/
  | asyncComplete {s : SCTAConfig 𝕜 n} {j : Nat} {op : AsyncOp} {rs : List (Nat × RegFile 𝕜)}
      {sh : CTAShared 𝕜} :
      s.sh.inflight[j]? = some op → op.ready s.sh.inflight →
      performAsync op s.regs? { s.sh with inflight := s.sh.inflight.eraseIdx j } = .ok (rs, sh) →
      SCTAStep L s { threads := s.setRegs rs, sh := sh }
  /-- The lanes of a warp collective, all waiting at it, perform it together and move on (a barrier
  takes no arrival between its round's completion and its reset). -/
  | warp {s : SCTAConfig 𝕜 n} {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)} {ths : List (Nat × Thread 𝕜)}
      {sh : CTAShared 𝕜} :
      group s.laneState t₀ = .ok (some ws) → s.early L ws = false → execWarp L ws s.sh = .ok (ths, sh) →
      SCTAStep L s { threads := fun i => match ths.lookup i.val with
                       | some th => { th := th, cont := (s.threads i).cont.tail }
                       | none => s.threads i
                     sh := sh }
  /-- The lanes of a warp whose half of a pair allocator operation waits for the peer go on before it
  comes (`pairEarly`). -/
  | pairEarly {s : SCTAConfig 𝕜 n} {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)} {sh : CTAShared 𝕜} :
      group s.laneState t₀ = .ok (some ws) → Semantics.pairEarly L ws s.sh = some sh →
      SCTAStep L s { threads := fun i => if ws.any (·.1 = i.val) then
                       { th := (s.threads i).th.next, cont := (s.threads i).cont.tail } else s.threads i
                     sh := sh }

/-- Some thread, async operation or warp collective is about to do something undefined. -/
def SCTAGoesWrong {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {n : Nat} (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) : Prop :=
  (∃ i why, s.step? L i = some (.wrong why)) ∨
  (∃ j op why, s.sh.inflight[j]? = some op ∧ op.ready s.sh.inflight ∧
    performAsync op s.regs? { s.sh with inflight := s.sh.inflight.eraseIdx j } = .error why) ∨
  (∃ t₀ why, group s.laneState t₀ = .error why) ∨
  (∃ t₀ ws why, group s.laneState t₀ = .ok (some ws) ∧ s.early L ws = false ∧ execWarp L ws s.sh = .error why)

/-- Stuck: a thread has not finished, yet nothing can happen and nothing undefined is about to (as
`CTAStuck`). -/
def SCTAStuck {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {n : Nat} (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) : Prop :=
  (∃ i, ¬ s.exited i) ∧ (∀ s', ¬ SCTAStep L s s') ∧ ¬ SCTAGoesWrong L s

/-- Deadlock freedom from `s₀`: from every state the CTA can reach, it can still reach one where
every thread has finished (or one about to do something undefined). No thread is ever blocked for
good, at a barrier or spinning on `mbarrier.try_wait` for a phase that never completes, and no run is
bound to go on forever; but a schedule may still avoid finishing (termination, under a fair
scheduler, is the stronger property). -/
def SCTADeadlockFree {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {n : Nat} (L : Launch 𝕜) (s₀ : SCTAConfig 𝕜 n) : Prop :=
  ∀ s, Relation.ReflTransGen (SCTAStep L) s₀ s →
    ∃ s', Relation.ReflTransGen (SCTAStep L) s s' ∧ (SCTAGoesWrong L s' ∨ ∀ i, s'.exited i)

/-- A deadlock-free CTA never gets stuck. -/
theorem SCTADeadlockFree.not_stuck {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {n : Nat} {L : Launch 𝕜} {s₀ s : SCTAConfig 𝕜 n}
    (h : SCTADeadlockFree L s₀) (hr : Relation.ReflTransGen (SCTAStep L) s₀ s) : ¬ SCTAStuck L s := by
  rintro ⟨⟨i, hi⟩, hstuck, hwrong⟩
  obtain ⟨s', hs', hend⟩ := h s hr
  rcases hs'.cases_head with rfl | ⟨c, hc, -⟩
  · rcases hend with hw | hall
    · exact hwrong hw
    · exact hi (hall i)
  · exact hstuck c hc

end PtxSem.Semantics
