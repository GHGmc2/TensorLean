import PtxSem.Semantics.WarpStep

/-! CTA-level interleaving semantics and undefined behavior. -/

namespace PtxSem.Semantics

/-- One cluster of `n` threads (one CTA's, in a cluster of one CTA; `Launch.rankOf` gives each thread's
CTA). -/
structure CTAConfig (𝕜 : Type) (n : Nat) where
  threads : Fin n → Thread 𝕜
  sh      : CTAShared 𝕜

/-- A CTA at launch `L`: thread `i` at the start with registers `regs i` (arbitrary: a kernel must not
depend on them) and its CTA's shared address (`Launch.sharedBase`); shared memory unwritten, no
mbarriers, nothing in flight; global memory `gm`. -/
def CTAConfig.init {𝕜 : Type} {n : Nat} (L : Launch 𝕜) (regs : Fin n → RegFile 𝕜) (gm : Mem 𝕜) : CTAConfig 𝕜 n :=
  { threads := fun i => { pc := 0, regs := regs i, status := .running, sharedBase := L.sharedBase i }
    sh := { global := gm, shared := Mem.empty, mbar := fun _ => none } }

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {n : Nat}

namespace CTAConfig

def fetch (prog : Program) (s : CTAConfig 𝕜 n) (i : Fin n) : Option GInstr :=
  if (s.threads i).status = .running then prog[(s.threads i).pc]? else none

/-- Exited by `ret`, or ran off the end of the program. -/
abbrev exited (prog : Program) (s : CTAConfig 𝕜 n) (i : Fin n) : Prop :=
  (s.threads i).status = .exited ∨ prog.size ≤ (s.threads i).pc

/-- Lane `t` as warp collectives see it: waiting when running with a collective next (its guard true). -/
def laneState (prog : Program) (s : CTAConfig 𝕜 n) (t : Nat) : LaneState 𝕜 :=
  if h : t < n then
    let th := s.threads ⟨t, h⟩
    match prog[th.pc]? with
    | none => .exited
    | some g =>
      if th.status = .exited then .exited
      else if th.status = .running ∧ g.instr.collective?.isSome ∧ g.guard.all (·.holds th.regs) then
        .waiting ⟨th, g.instr, th.pc⟩
      else .busy
  else .absent

/-- Barrier `a` of the CTA of rank `r`: its round is complete: as many warps arrived as its thread
count needs, or (without a count) every warp of the CTA with a non-exited thread. -/
def barDone (L : Launch 𝕜) (prog : Program) (s : CTAConfig 𝕜 n) (key : Nat × BarId) : Bool :=
  let r := s.sh.bars key
  !r.warps.isEmpty && match r.count with
    | some c => c ≤ 32 * r.warps.length
    | none => (List.finRange n).all fun i =>
      L.rankOf i.val ≠ key.1 || decide (s.exited prog i) || r.warps.contains (i.val / 32)

/-- The cluster barrier's round is complete: every warp with a non-exited thread arrived. -/
def clusterDone (prog : Program) (s : CTAConfig 𝕜 n) : Bool :=
  !s.sh.clusterWarps.isEmpty &&
    (List.finRange n).all fun i => decide (s.exited prog i) || s.sh.clusterWarps.contains (i.val / 32)

/-- The lanes `ws` cannot perform their collective yet: they would arrive at a barrier whose round
is complete but not yet reset, they wait at `wgmma.wait_group` for a wgmma in flight, or at a
tcgen05 wait, allocation or register (`tcBlocked`). -/
def early (L : Launch 𝕜) (prog : Program) (s : CTAConfig 𝕜 n) (ws : List (Nat × Waiting 𝕜)) : Bool :=
  match ws.head?, ws.head?.bind (·.2.barId?) with
  | some (t₀, _), some a => s.barDone L prog (L.rankOf t₀, a)
  | _, _ => wgWaitBlocked s.sh.inflight ws || tcBlocked L s.sh ws || clusterBlocked s.sh ws

/-- Complete barrier `a`'s round of the CTA of rank `r`: its waiting threads resume, and it resets. -/
def releaseBar (L : Launch 𝕜) (s : CTAConfig 𝕜 n) (key : Nat × BarId) : CTAConfig 𝕜 n :=
  { threads := fun j => if (s.threads j).status = .atBar key.2 ∧ L.rankOf j.val = key.1 then
      { s.threads j with status := .running } else s.threads j
    sh := { s.sh with bars := upd s.sh.bars key {} } }

/-- Complete the cluster barrier's round: a new round begins. -/
def releaseCluster (s : CTAConfig 𝕜 n) : CTAConfig 𝕜 n :=
  { s with sh := { s.sh with clusterGen := s.sh.clusterGen + 1, clusterWarps := [] } }

/-- Thread `t`'s registers, if there is a thread `t`. -/
def regs? (s : CTAConfig 𝕜 n) (t : Nat) : Option (RegFile 𝕜) :=
  if h : t < n then some (s.threads ⟨t, h⟩).regs else none

/-- The threads, with the register files listed in `rs` replaced. -/
def setRegs (s : CTAConfig 𝕜 n) (rs : List (Nat × RegFile 𝕜)) : Fin n → Thread 𝕜 :=
  fun i => match rs.lookup i.val with
    | some rf => { s.threads i with regs := rf }
    | none => s.threads i

end CTAConfig

inductive CTAStep (L : Launch 𝕜) (prog : Program) : CTAConfig 𝕜 n → CTAConfig 𝕜 n → Prop where
  /-- One thread executes one instruction. -/
  | thread {s : CTAConfig 𝕜 n} {i : Fin n} {g : GInstr} {t : Thread 𝕜} {sh : CTAShared 𝕜} :
      s.fetch prog i = some g → execG L i.val g (s.threads i) s.sh = .next t sh →
      CTAStep L prog s { threads := upd s.threads i t, sh := sh }
  /-- Barrier `a`'s round of the CTA of rank `r` completes. -/
  | barFire {s : CTAConfig 𝕜 n} {key : Nat × BarId} :
      s.barDone L prog key → CTAStep L prog s (s.releaseBar L key)
  /-- The cluster barrier's round completes. -/
  | clusterFire {s : CTAConfig 𝕜 n} :
      s.clusterDone prog → CTAStep L prog s s.releaseCluster
  /-- An async agent performs the `j`-th in-flight operation, possibly writing threads' registers. -/
  | asyncComplete {s : CTAConfig 𝕜 n} {j : Nat} {op : AsyncOp} {rs : List (Nat × RegFile 𝕜)}
      {sh : CTAShared 𝕜} :
      s.sh.inflight[j]? = some op → op.ready s.sh.inflight →
      performAsync op s.regs? { s.sh with inflight := s.sh.inflight.eraseIdx j } = .ok (rs, sh) →
      CTAStep L prog s { threads := s.setRegs rs, sh := sh }
  /-- The lanes of a warp collective, all waiting at it, perform it together and move on (a barrier
  takes no arrival between its round's completion and its reset). -/
  | warp {s : CTAConfig 𝕜 n} {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)} {ths : List (Nat × Thread 𝕜)}
      {sh : CTAShared 𝕜} :
      group (s.laneState prog) t₀ = .ok (some ws) → s.early L prog ws = false → execWarp L ws s.sh = .ok (ths, sh) →
      CTAStep L prog s { threads := fun i => ((ths.lookup i.val).map Thread.next).getD (s.threads i), sh := sh }
  /-- The lanes of a warp whose half of a pair allocator operation waits for the peer CTA's warp go on
  before it comes (`pairEarly`). -/
  | pairEarly {s : CTAConfig 𝕜 n} {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)} {sh : CTAShared 𝕜} :
      group (s.laneState prog) t₀ = .ok (some ws) → Semantics.pairEarly L ws s.sh = some sh →
      CTAStep L prog s { threads := fun i => if ws.any (·.1 = i.val) then (s.threads i).next else s.threads i, sh := sh }

/-- Some thread, async operation or warp collective is about to do something undefined. -/
def CTAGoesWrong (L : Launch 𝕜) (prog : Program) (s : CTAConfig 𝕜 n) : Prop :=
  (∃ i g why, s.fetch prog i = some g ∧ execG L i.val g (s.threads i) s.sh = .wrong why) ∨
  (∃ j op why, s.sh.inflight[j]? = some op ∧ op.ready s.sh.inflight ∧
    performAsync op s.regs? { s.sh with inflight := s.sh.inflight.eraseIdx j } = .error why) ∨
  (∃ t₀ why, group (s.laneState prog) t₀ = .error why) ∨
  (∃ t₀ ws why, group (s.laneState prog) t₀ = .ok (some ws) ∧ s.early L prog ws = false ∧
    execWarp L ws s.sh = .error why)

/-- Stuck: a thread has not finished, yet nothing can happen and nothing undefined is about to (a
deadlock at a blocking operation; a thread spinning on `mbarrier.try_wait` is never stuck). -/
def CTAStuck (L : Launch 𝕜) (prog : Program) (s : CTAConfig 𝕜 n) : Prop :=
  (∃ i, ¬ s.exited prog i) ∧ (∀ s', ¬ CTAStep L prog s s') ∧ ¬ CTAGoesWrong L prog s

end PtxSem.Semantics
