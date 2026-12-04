import PtxSem.Semantics.GridStep
import PtxSem.Semantics.Structured.CTAStep

/-! Grid-level semantics of structured code: as `GridStep`, over structured CTAs. -/

namespace PtxSem.Semantics

/-- A CTA of a grid running structured code (see `GridCTA`). -/
structure SGridCTA (𝕜 : Type) (n : Nat) where
  threads : Fin n → SThread 𝕜
  sh      : CTALocal 𝕜
  phase   : LaunchPhase := .pending

/-- A launch of `m` CTAs of `n` threads running structured code (see `GridConfig`). -/
structure SGridConfig (𝕜 : Type) (m n : Nat) where
  global : Mem 𝕜
  ctas   : Fin m → SGridCTA 𝕜 n

namespace SGridConfig
variable {𝕜 : Type} {m n : Nat}

/-- CTA `c` as it steps, with the grid's global memory. -/
def cta (g : SGridConfig 𝕜 m n) (c : Fin m) : SCTAConfig 𝕜 n :=
  { threads := (g.ctas c).threads, sh := { toCTALocal := (g.ctas c).sh, global := g.global } }

/-- CTA `c` replaced by `s`: its global memory becomes the grid's, the rest CTA `c`'s. -/
def set (g : SGridConfig 𝕜 m n) (c : Fin m) (s : SCTAConfig 𝕜 n) : SGridConfig 𝕜 m n :=
  { global := s.sh.global, ctas := upd g.ctas c ⟨s.threads, s.sh.toCTALocal, (g.ctas c).phase⟩ }

/-- CTA `c` in phase `p` (see `GridConfig.setPhase`). -/
def setPhase (g : SGridConfig 𝕜 m n) (c : Fin m) (p : LaunchPhase) : SGridConfig 𝕜 m n :=
  { g with ctas := upd g.ctas c { g.ctas c with phase := p } }

/-- The `try_cancel` answered by canceling CTA `c'`, or failing (see `GridConfig.cancel`). -/
def cancel (g : SGridConfig 𝕜 m n) : Option (Fin m) → SGridConfig 𝕜 m n
  | some c' => g.setPhase c' .canceled
  | none => g

/-- A grid at launch running `body` (see `GridConfig.init`). -/
def init (body : Stmt) (L : Launch 𝕜) (regs : Fin m → Fin n → RegFile 𝕜) (gm : Mem 𝕜) : SGridConfig 𝕜 m n :=
  { global := gm, ctas := fun c => { threads := (SCTAConfig.init body L (regs c) gm).threads, sh := (SCTAConfig.init body L (regs c) gm).sh.toCTALocal } }

end SGridConfig

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {m n : Nat}

inductive SGridStep (L : Launch 𝕜) : SGridConfig 𝕜 m n → SGridConfig 𝕜 m n → Prop where
  /-- CTA `c`, not canceled, takes one step, as the launch's `c`-th CTA: it has started. -/
  | cta {g : SGridConfig 𝕜 m n} {c : Fin m} {s : SCTAConfig 𝕜 n} :
      (g.ctas c).phase ≠ .canceled → SCTAStep (L.cta c) (g.cta c) s → SGridStep L g ((g.set c s).setPhase c .running)
  /-- An async agent performs CTA `c`'s `j`-th in-flight operation, a `try_cancel` (as `GridStep.clc`). -/
  | clc {g : SGridConfig 𝕜 m n} {c : Fin m} {j rank : Nat} {targets : List (Addr × Addr)} {multicast : Bool}
      {victim : Option (Fin m)} {sh : CTAShared 𝕜} :
      (g.ctas c).sh.inflight[j]? = some (.clcCancel rank targets multicast) →
      (∀ c', victim = some c' → (g.ctas c').phase = .pending) →
      performClc (L.clcResponse (victim.map fun c' => (L.cta c'.val).ctaid)) targets
        { (g.cta c).sh with inflight := (g.cta c).sh.inflight.eraseIdx j } = .ok sh →
      SGridStep L g ((g.set c { threads := (g.ctas c).threads, sh := sh }).cancel victim)

/-- Some CTA, not canceled, is about to do something undefined; or a multicast `try_cancel` is in
flight while a CTA of its cluster has exited (as `GridGoesWrong`). -/
def SGridGoesWrong (L : Launch 𝕜) (g : SGridConfig 𝕜 m n) : Prop :=
  (∃ c : Fin m, (g.ctas c).phase ≠ .canceled ∧ SCTAGoesWrong (L.cta c) (g.cta c)) ∨
  (∃ (c : Fin m) (j rank : Nat) (targets : List (Addr × Addr)) (r : Nat),
    (g.ctas c).sh.inflight[j]? = some (.clcCancel rank targets true) ∧ r < L.cluster.size ∧
    (∃ i : Fin n, L.rankOf i.val = r) ∧ ∀ i : Fin n, L.rankOf i.val = r → (g.cta c).exited i)

/-- Some CTA, not canceled, is stuck, with no `try_cancel` in flight (as for `GridStuck`). -/
def SGridStuck (L : Launch 𝕜) (g : SGridConfig 𝕜 m n) : Prop :=
  ∃ c : Fin m, (g.ctas c).phase ≠ .canceled ∧ (∀ op ∈ (g.ctas c).sh.inflight, (op matches .clcCancel ..) = false) ∧
    SCTAStuck (L.cta c) (g.cta c)

/-- Every thread of every CTA but the canceled ones (which never run) has finished. -/
def SGridConfig.Finished (g : SGridConfig 𝕜 m n) : Prop := ∀ c i, (g.ctas c).phase ≠ .canceled → (g.cta c).exited i

/-- Deadlock freedom of a grid from `g₀`, as `SCTADeadlockFree`: from every state it can reach, it can
still reach one where every thread has finished (or one about to do something undefined). -/
def SGridDeadlockFree (L : Launch 𝕜) (g₀ : SGridConfig 𝕜 m n) : Prop :=
  ∀ g, Relation.ReflTransGen (SGridStep L) g₀ g →
    ∃ g', Relation.ReflTransGen (SGridStep L) g g' ∧ (SGridGoesWrong L g' ∨ g'.Finished)

end PtxSem.Semantics
