import PtxSem.Semantics.CTAStep

/-! Grid-level semantics: the CTAs of a launch share global memory and interleave. -/

namespace PtxSem.Semantics

/-- Whether a CTA of a grid (a unit: a cluster of more than one CTA runs as one) has run: one that has
taken no step has not started, and a `clusterlaunchcontrol.try_cancel` may cancel its launch
(§9.7.15.18), so that it never runs. -/
inductive LaunchPhase | pending | running | canceled
  deriving Repr, DecidableEq

/-- A CTA of a grid: its threads and what they share among themselves (global memory is the
grid's), and whether it has run. -/
structure GridCTA (𝕜 : Type) (n : Nat) where
  threads : Fin n → Thread 𝕜
  sh      : CTALocal 𝕜
  phase   : LaunchPhase := .pending

/-- A launch of `m` CTAs (`L.nctaid.size`) of `n` threads: its one global memory, and each CTA. -/
structure GridConfig (𝕜 : Type) (m n : Nat) where
  global : Mem 𝕜
  ctas   : Fin m → GridCTA 𝕜 n

namespace GridConfig
variable {𝕜 : Type} {m n : Nat}

/-- CTA `c` as it steps: its threads and its own part, with the grid's global memory. -/
def cta (g : GridConfig 𝕜 m n) (c : Fin m) : CTAConfig 𝕜 n :=
  { threads := (g.ctas c).threads, sh := { toCTALocal := (g.ctas c).sh, global := g.global } }

/-- CTA `c` replaced by `s`: its global memory becomes the grid's, the rest CTA `c`'s. -/
def set (g : GridConfig 𝕜 m n) (c : Fin m) (s : CTAConfig 𝕜 n) : GridConfig 𝕜 m n :=
  { global := s.sh.global, ctas := upd g.ctas c ⟨s.threads, s.sh.toCTALocal, (g.ctas c).phase⟩ }

/-- CTA `c` in phase `p`. -/
def setPhase (g : GridConfig 𝕜 m n) (c : Fin m) (p : LaunchPhase) : GridConfig 𝕜 m n :=
  { g with ctas := upd g.ctas c { g.ctas c with phase := p } }

/-- The `try_cancel` answered by canceling CTA `c'` (`some c'`), or failing (`none`). -/
def cancel (g : GridConfig 𝕜 m n) : Option (Fin m) → GridConfig 𝕜 m n
  | some c' => g.setPhase c' .canceled
  | none => g

/-- A grid at launch: global memory `gm`, every CTA at its start (thread `i` of CTA `c` with
registers `regs c i`). -/
def init (L : Launch 𝕜) (regs : Fin m → Fin n → RegFile 𝕜) (gm : Mem 𝕜) : GridConfig 𝕜 m n :=
  { global := gm, ctas := fun c => { threads := (CTAConfig.init L (regs c) gm).threads, sh := (CTAConfig.init L (regs c) gm).sh.toCTALocal } }

end GridConfig

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {m n : Nat}

inductive GridStep (L : Launch 𝕜) (prog : Program) : GridConfig 𝕜 m n → GridConfig 𝕜 m n → Prop where
  /-- CTA `c`, not canceled, takes one step, as the launch's `c`-th CTA: it has started. -/
  | cta {g : GridConfig 𝕜 m n} {c : Fin m} {s : CTAConfig 𝕜 n} :
      (g.ctas c).phase ≠ .canceled → CTAStep (L.cta c) prog (g.cta c) s →
      GridStep L prog g ((g.set c s).setPhase c .running)
  /-- An async agent performs CTA `c`'s `j`-th in-flight operation, a `clusterlaunchcontrol.try_cancel`
  (§9.7.15.18): atomically, it cancels the launch of a CTA `c'` that has not started (`victim = some
  c'`; its response names `c'`'s first CTA), or it fails (`none`); each target gets the response. -/
  | clc {g : GridConfig 𝕜 m n} {c : Fin m} {j rank : Nat} {targets : List (Addr × Addr)} {multicast : Bool}
      {victim : Option (Fin m)} {sh : CTAShared 𝕜} :
      (g.ctas c).sh.inflight[j]? = some (.clcCancel rank targets multicast) →
      (∀ c', victim = some c' → (g.ctas c').phase = .pending) →
      performClc (L.clcResponse (victim.map fun c' => (L.cta c'.val).ctaid)) targets
        { (g.cta c).sh with inflight := (g.cta c).sh.inflight.eraseIdx j } = .ok sh →
      GridStep L prog g ((g.set c { threads := (g.ctas c).threads, sh := sh }).cancel victim)

/-- Some CTA, not canceled, is about to do something undefined; or a `try_cancel` with
`.multicast::cluster::all` is in flight while a CTA of its cluster has exited (§9.7.15.18). -/
def GridGoesWrong (L : Launch 𝕜) (prog : Program) (g : GridConfig 𝕜 m n) : Prop :=
  (∃ c : Fin m, (g.ctas c).phase ≠ .canceled ∧ CTAGoesWrong (L.cta c) prog (g.cta c)) ∨
  (∃ (c : Fin m) (j rank : Nat) (targets : List (Addr × Addr)) (r : Nat),
    (g.ctas c).sh.inflight[j]? = some (.clcCancel rank targets true) ∧ r < L.cluster.size ∧
    (∃ i : Fin n, L.rankOf i.val = r) ∧ ∀ i : Fin n, L.rankOf i.val = r → (g.cta c).exited prog i)

/-- Some CTA, not canceled, is stuck, with no `try_cancel` in flight. What blocks a CTA (barriers,
warp collectives, bulk waits) is its own state, so it stays stuck whatever the other CTAs do; but the
grid performs its `try_cancel`s (failing, if nothing else), so a CTA with one in flight is not stuck. -/
def GridStuck (L : Launch 𝕜) (prog : Program) (g : GridConfig 𝕜 m n) : Prop :=
  ∃ c : Fin m, (g.ctas c).phase ≠ .canceled ∧ (∀ op ∈ (g.ctas c).sh.inflight, (op matches .clcCancel ..) = false) ∧
    CTAStuck (L.cta c) prog (g.cta c)

end PtxSem.Semantics
