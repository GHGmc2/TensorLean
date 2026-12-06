import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Push
import PtxSem.Semantics.Structured.CTAStep

/-!
# Release-Clean CTA Deadlock-Freedom Model & Metatheory (`Reconstruct.DlfDrf.SyncModel`)

Public `ProofCore` metatheory for CTA synchronization, mbarrier/barrier phase plans, happens-before
ordering, deadlock freedom (`SCTADeadlockFree`), and termination (`SyncModel.Terminates`).

Zero imports from `Check.*`, `Smt`/`Cvc5`, `HB`, `DLF`, `DRF`, `Alias`, `ErrorBound`, or the
private symbolic-execution engine. Zero `sorryAx` and zero non-standard axioms. -/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics Relation Classical

/-! ## 1. Abstract CTA Synchronization Model -/

inductive SyncAct where
  /-- `amount` units to the current phase of object `o` (an arrive, a copy's completion, a barrier arrival) -/
  | contrib (o amount : Nat)
  /-- until a phase of parity `p` of `o` has completed -/
  | waitParity (o p : Nat)
  /-- until the round of the thread's last contribution (on `o`) has completed -/
  | waitRound (o : Nat)
  deriving DecidableEq, Inhabited, Repr

/-- Each thread's actions, and the units each phase of each object needs (`need o J`: phase `J` of `o`). -/
structure SyncModel (T : Nat) where
  prog : Fin T → List SyncAct
  need : Nat → Nat → Nat

/-- An object: its completed phases, and the units its current phase has. -/
structure SyncObj where
  done : Nat
  got  : Nat

/-- Each thread's position, the objects, and the phase each thread's last contribution went to. -/
structure SyncState (T : Nat) where
  pc        : Fin T → Nat
  obj       : Nat → SyncObj
  lastPhase : Fin T → Nat

def SyncState.init (T : Nat) : SyncState T := ⟨fun _ => 0, fun _ => ⟨0, 0⟩, fun _ => 0⟩

/-- An action occurrence: its thread and its index in that thread's action list. -/
abbrev SyncEv (T : Nat) := Fin T × Nat

/-- Planned occurrence numbering: each action's phase/round number, and each object's completed phase count. -/
structure SyncPlan (T : Nat) where
  num    : SyncEv T → ℤ
  phases : Nat → Nat

namespace SyncModel
variable {T : Nat}

/-- Thread `t`'s `i`-th action. -/
def act (M : SyncModel T) (t : Fin T) (i : Nat) : Option SyncAct := (M.prog t)[i]?

/-- `a` units to `o`'s current phase: it completes when it has what it needs. -/
def addTo (M : SyncModel T) (o a : Nat) (st : SyncObj) : SyncObj :=
  if M.need o st.done ≤ st.got + a then ⟨st.done + 1, 0⟩ else ⟨st.done, st.got + a⟩

/-- The positions with thread `t` one action on. -/
def advance (s : SyncState T) (t : Fin T) : Fin T → Nat := Function.update s.pc t (s.pc t + 1)

inductive Step (M : SyncModel T) : SyncState T → SyncState T → Prop where
  | contrib {s : SyncState T} {t : Fin T} {o a : Nat} :
      M.act t (s.pc t) = some (.contrib o a) →
      Step M s ⟨advance s t, Function.update s.obj o (M.addTo o a (s.obj o)),
        Function.update s.lastPhase t (s.obj o).done⟩
  | waitParity {s : SyncState T} {t : Fin T} {o p : Nat} :
      M.act t (s.pc t) = some (.waitParity o p) → (s.obj o).done % 2 ≠ p →
      Step M s ⟨advance s t, s.obj, s.lastPhase⟩
  | waitRound {s : SyncState T} {t : Fin T} {o : Nat} :
      M.act t (s.pc t) = some (.waitRound o) → s.lastPhase t < (s.obj o).done →
      Step M s ⟨advance s t, s.obj, s.lastPhase⟩

/-- Every thread has run all its actions. -/
def Finished (M : SyncModel T) (s : SyncState T) : Prop := ∀ t, (M.prog t).length ≤ s.pc t

/-- Deadlock freedom: from every reachable state, all threads can still finish. -/
def DeadlockFree (M : SyncModel T) : Prop :=
  ∀ s, ReflTransGen M.Step (SyncState.init T) s →
    ∃ s', ReflTransGen M.Step s s' ∧ M.Finished s'

/-- Termination: no infinite execution, and every stuck reachable state is finished. -/
def Terminates (M : SyncModel T) : Prop :=
  (¬ ∃ f : ℕ → SyncState T, f 0 = SyncState.init T ∧ ∀ i, M.Step (f i) (f (i + 1))) ∧
  ∀ s, ReflTransGen M.Step (SyncState.init T) s → (∀ s', ¬ M.Step s s') → M.Finished s

/-! ## 2. Conditions (E, N, G1, G2, O, WellNumbered) -/

section Conditions
variable (M : SyncModel T) (P : SyncPlan T)

def actAt (e : SyncEv T) : Option SyncAct := M.act e.1 e.2

def contribObj? (e : SyncEv T) : Option Nat :=
  match M.actAt e with | some (.contrib o _) => some o | _ => none

def waitObj? (e : SyncEv T) : Option Nat :=
  match M.actAt e with | some (.waitParity o _) => some o | some (.waitRound o) => some o | _ => none

def amount (e : SyncEv T) : Nat :=
  match M.actAt e with | some (.contrib _ a) => a | _ => 0

def events : Finset (SyncEv T) :=
  Finset.univ.biUnion fun t => (Finset.range (M.prog t).length).image fun i => (t, i)

inductive Edge : SyncEv T → SyncEv T → Prop
  | prog {t : Fin T} {i : Nat} : i + 1 < (M.prog t).length → Edge (t, i) (t, i + 1)
  | phase {a b : SyncEv T} {o : Nat} :
      M.contribObj? a = some o → M.waitObj? b = some o → P.num a = P.num b → Edge a b

def Axioms (ts : SyncEv T → ℤ) : Prop := ∀ a b, M.Edge P a b → ts a < ts b

def Before (x y : SyncEv T) : Prop := ∀ ts, M.Axioms P ts → ts x < ts y

structure Exact : Prop where
  need_pos : ∀ o J, 0 < M.need o J
  contrib  : ∀ o e, M.contribObj? e = some o → 0 < M.amount e ∧ 0 ≤ P.num e ∧ P.num e ≤ P.phases o
  sum      : ∀ o (J : Nat), J < P.phases o →
    ∑ e ∈ M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = J), M.amount e = M.need o J
  rest     : ∀ o,
    ∑ e ∈ M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = P.phases o), M.amount e < M.need o (P.phases o)

def Enough : Prop := ∀ o e, M.waitObj? e = some o → P.num e < P.phases o

def NoEarlyArrival : Prop :=
  ∀ o x y, M.contribObj? x = some o → M.contribObj? y = some o → P.num y = P.num x + 1 → M.Before P x y

def NoLapping : Prop :=
  ∀ o w, M.waitObj? w = some o → P.num w + 1 < P.phases o →
    ∃ y, M.contribObj? y = some o ∧ P.num y = P.num w + 1 ∧ M.Before P w y

def NoCircularWait : Prop := ∃ rank : SyncEv T → Nat, ∀ a b, M.Edge P a b → rank a < rank b

structure WellNumbered : Prop where
  parity : ∀ t i o p, M.act t i = some (.waitParity o p) →
    (p : ℤ) = P.num (t, i) % 2 ∧
    (P.num (t, i) ≤ 0 ∨ ∃ i' < i, ∃ p', M.act t i' = some (.waitParity o p') ∧ P.num (t, i) ≤ P.num (t, i') + 1)
  round : ∀ t i o, M.act t i = some (.waitRound o) →
    ∃ a, 0 < i ∧ M.act t (i - 1) = some (.contrib o a) ∧ P.num (t, i - 1) = P.num (t, i)

/-- Generalized `WellNumbered`: a parity wait at phase `> 0` is preceded (via `ReflTransGen (M.Edge P)`,
either same-thread or cross-thread happens-before) by a parity wait on `o` at phase `≥ n - 1`
performed before `(t, i)`. Strictly generalizes `WellNumbered` (needed for Hopper ping-pong warpgroups
that skip intermediate pipeline stages via cross-warpgroup named barriers). -/
structure WellNumberedHB : Prop where
  parity : ∀ t i o p, M.act t i = some (.waitParity o p) →
    (p : ℤ) = P.num (t, i) % 2 ∧
    (P.num (t, i) ≤ 0 ∨
      ∃ j < i, ∃ e : SyncEv T, M.waitObj? e = some o ∧ P.num (t, i) ≤ P.num e + 1 ∧
        ReflTransGen (M.Edge P) e (t, j))
  round : ∀ t i o, M.act t i = some (.waitRound o) →
    ∃ a, 0 < i ∧ M.act t (i - 1) = some (.contrib o a) ∧ P.num (t, i - 1) = P.num (t, i)

theorem WellNumbered.toHB {M : SyncModel T} {P : SyncPlan T} (hW : M.WellNumbered P) :
    M.WellNumberedHB P where
  parity := fun t i o p ha => by
    obtain ⟨hp, hprev⟩ := hW.parity t i o p ha
    refine ⟨hp, hprev.imp id ?_⟩
    rintro ⟨i', hi', p', ha', hle⟩
    exact ⟨i', hi', (t, i'), by simp [waitObj?, actAt, ha'], hle, .refl⟩
  round := hW.round

end Conditions

/-! ## 3. Safety, Progress, Deadlock Freedom & Happens-Before -/

section Proofs
variable {M : SyncModel T} {P : SyncPlan T}

def Performed (s : SyncState T) (e : SyncEv T) : Prop := e.2 < s.pc e.1

theorem act_lt {t : Fin T} {i : Nat} {a : SyncAct} (h : M.act t i = some a) : i < (M.prog t).length := by
  unfold act at h
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem mem_events {e : SyncEv T} : e ∈ M.events ↔ e.2 < (M.prog e.1).length := by
  rcases e with ⟨t, i⟩
  simp [events]

theorem contribObj?_eq {e : SyncEv T} {o : Nat} :
    M.contribObj? e = some o ↔ ∃ a, M.actAt e = some (.contrib o a) := by
  unfold contribObj?
  rcases M.actAt e with _ | ⟨o', a⟩ | ⟨o', p⟩ | o' <;> simp

theorem waitObj?_eq {e : SyncEv T} {o : Nat} :
    M.waitObj? e = some o ↔ (∃ p, M.actAt e = some (.waitParity o p)) ∨ M.actAt e = some (.waitRound o) := by
  unfold waitObj?
  rcases M.actAt e with _ | ⟨o', a⟩ | ⟨o', p⟩ | o' <;> simp

theorem actAt_of_contrib {e : SyncEv T} {o : Nat} (h : M.contribObj? e = some o) :
    M.actAt e = some (.contrib o (M.amount e)) := by
  obtain ⟨a, ha⟩ := contribObj?_eq.1 h
  simp [amount, ha]

theorem waitObj?_of_contrib {e : SyncEv T} {o : Nat} (h : M.contribObj? e = some o) : M.waitObj? e = none := by
  obtain ⟨a, ha⟩ := contribObj?_eq.1 h
  simp [waitObj?, ha]

theorem contribObj?_of_wait {e : SyncEv T} {o : Nat} (h : M.waitObj? e = some o) : M.contribObj? e = none := by
  rcases waitObj?_eq.1 h with ⟨p, hp⟩ | hp <;> simp [contribObj?, hp]

theorem mem_events_of_contrib {c : SyncEv T} {o : Nat} (h : M.contribObj? c = some o) : c ∈ M.events := by
  obtain ⟨a, ha⟩ := contribObj?_eq.1 h; exact mem_events.2 (act_lt ha)

theorem edge_iff {a b : SyncEv T} : M.Edge P a b ↔
    (a.1 = b.1 ∧ b.2 = a.2 + 1 ∧ b.2 < (M.prog b.1).length) ∨
    (∃ o, M.contribObj? a = some o ∧ M.waitObj? b = some o ∧ P.num a = P.num b) := by
  constructor
  · rintro (h | ⟨ha, hb, hn⟩)
    · exact Or.inl ⟨rfl, rfl, h⟩
    · exact Or.inr ⟨_, ha, hb, hn⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨o, ha, hb, hn⟩)
    · obtain ⟨t, i⟩ := a
      obtain ⟨t', j⟩ := b
      simp only at h1 h2 h3
      subst h1 h2
      exact .prog h3
    · exact .phase ha hb hn

theorem edge_valid {a b : SyncEv T} (h : M.Edge P a b) :
    a.2 < (M.prog a.1).length ∧ b.2 < (M.prog b.1).length := by
  rcases edge_iff.1 h with ⟨h1, h2, h3⟩ | ⟨o, ha, hb, -⟩
  · rw [h1]; exact ⟨by omega, h3⟩
  · obtain ⟨x, hx⟩ := contribObj?_eq.1 ha
    refine ⟨act_lt hx, ?_⟩
    rcases waitObj?_eq.1 hb with ⟨p, hp⟩ | hp
    · exact act_lt hp
    · exact act_lt hp

theorem trans_lt {ts : SyncEv T → ℤ} (hts : M.Axioms P ts) {x y : SyncEv T}
    (h : TransGen (M.Edge P) x y) : ts x < ts y := by
  induction h with
  | single h => exact hts _ _ h
  | tail _ h ih => exact ih.trans (hts _ _ h)

noncomputable def tsOf (rank : SyncEv T → Nat) (R : ℤ) (perf : SyncEv T → Prop) (e : SyncEv T) : ℤ :=
  if perf e then rank e else R + rank e

noncomputable def bigR (M : SyncModel T) (rank : SyncEv T → Nat) : ℤ :=
  ((∑ e ∈ M.events, rank e : ℕ) : ℤ) + 1

theorem rank_lt_bigR (rank : SyncEv T → Nat) {e : SyncEv T} (h : e.2 < (M.prog e.1).length) :
    (rank e : ℤ) < M.bigR rank := by
  have : rank e ≤ ∑ e ∈ M.events, rank e :=
    Finset.single_le_sum (f := rank) (fun _ _ => Nat.zero_le _) (mem_events.2 h)
  unfold bigR; omega

theorem axioms_tsOf {rank : SyncEv T → Nat} (hrank : ∀ a b, M.Edge P a b → rank a < rank b)
    {perf : SyncEv T → Prop} (hclosed : ∀ a b, M.Edge P a b → perf b → perf a) :
    M.Axioms P (tsOf rank (M.bigR rank) perf) := by
  intro a b hab
  have hr := hrank a b hab
  have hRa := rank_lt_bigR (M := M) rank (edge_valid hab).1
  unfold tsOf
  by_cases pa : perf a
  · by_cases pb : perf b
    · simp only [pa, pb, ↓reduceIte]; exact_mod_cast hr
    · simp only [pa, pb, ↓reduceIte]; omega
  · by_cases pb : perf b
    · exact absurd (hclosed a b hab pb) pa
    · simp only [pa, pb, ↓reduceIte]
      have : (rank a : ℤ) < rank b := by exact_mod_cast hr
      omega

theorem Before.perf {rank : SyncEv T → Nat} (hrank : ∀ a b, M.Edge P a b → rank a < rank b)
    {perf : SyncEv T → Prop} (hclosed : ∀ a b, M.Edge P a b → perf b → perf a) {x y : SyncEv T}
    (hxy : M.Before P x y) (hy : perf y) (hyv : y.2 < (M.prog y.1).length) : perf x := by
  by_contra hx
  have h := hxy _ (axioms_tsOf hrank hclosed)
  have hR := rank_lt_bigR (M := M) rank hyv
  unfold tsOf at h
  simp only [hx, hy, ↓reduceIte] at h
  omega

structure Inv (M : SyncModel T) (P : SyncPlan T) (s : SyncState T) : Prop where
  pc_le   : ∀ t, s.pc t ≤ (M.prog t).length
  done_le : ∀ o, (s.obj o).done ≤ P.phases o
  perf_le : ∀ o c, M.contribObj? c = some o → Performed s c → P.num c ≤ (s.obj o).done
  lt_perf : ∀ o c, M.contribObj? c = some o → P.num c < (s.obj o).done → Performed s c
  got_eq  : ∀ o, (s.obj o).got = ∑ c ∈ M.events.filter
    (fun c => M.contribObj? c = some o ∧ P.num c = (s.obj o).done ∧ Performed s c), M.amount c
  got_lt  : ∀ o, (s.obj o).got < M.need o (s.obj o).done
  wait_le : ∀ o w, M.waitObj? w = some o → Performed s w → P.num w + 1 ≤ (s.obj o).done
  last_eq : ∀ t o, M.act t (s.pc t) = some (.waitRound o) → ((s.lastPhase t : ℕ) : ℤ) = P.num (t, s.pc t - 1)

theorem Inv.closed {s : SyncState T} (hI : Inv M P s) :
    ∀ a b, M.Edge P a b → Performed s b → Performed s a := by
  intro a b hab hb
  rcases edge_iff.1 hab with ⟨h1, h2, -⟩ | ⟨o, ha, hb', hn⟩
  · unfold Performed at *; rw [h1]; omega
  · have := hI.wait_le o b hb' hb
    exact hI.lt_perf o a ha (by omega)

theorem inv_init (hE : M.Exact P) (hW : M.WellNumbered P) : Inv M P (SyncState.init T) where
  pc_le _ := Nat.zero_le _
  done_le _ := Nat.zero_le _
  perf_le _ _ _ h := absurd h (Nat.not_lt_zero _)
  lt_perf o c hc h := absurd h (by have := (hE.contrib o c hc).2.1; simp [SyncState.init]; omega)
  got_eq o := by
    symm; apply Finset.sum_eq_zero
    intro c hc
    simp [Performed, SyncState.init] at hc
  got_lt o := hE.need_pos o 0
  wait_le _ _ _ h := absurd h (Nat.not_lt_zero _)
  last_eq t o h := by
    obtain ⟨a, h0, -⟩ := hW.round t 0 o h
    omega

theorem performed_advance {s : SyncState T} {t : Fin T} {obj : Nat → SyncObj} {lp : Fin T → Nat}
    {e : SyncEv T} : Performed ⟨advance s t, obj, lp⟩ e ↔ Performed s e ∨ e = (t, s.pc t) := by
  rcases e with ⟨t', i⟩
  unfold Performed advance
  by_cases h : t' = t
  · subst h; simp; omega
  · simp [h]

theorem batch_nonempty (hE : M.Exact P) {o J : Nat} (hJ : J < P.phases o) :
    ∃ y ∈ M.events, M.contribObj? y = some o ∧ P.num y = J := by
  have hne : (∑ e ∈ M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = J), M.amount e) ≠ 0 := by
    rw [hE.sum o J hJ]; exact (hE.need_pos o J).ne'
  obtain ⟨y, hy⟩ := Finset.nonempty_of_sum_ne_zero hne
  rw [Finset.mem_filter] at hy
  exact ⟨y, hy.1, hy.2⟩

theorem Inv.not_all_current (hE : M.Exact P) {s : SyncState T} (hI : Inv M P s) {o : Nat}
    (hd : (s.obj o).done < P.phases o)
    (hall : ∀ c, M.contribObj? c = some o → P.num c = (s.obj o).done → Performed s c) : False := by
  have hf : M.events.filter (fun c => M.contribObj? c = some o ∧ P.num c = (s.obj o).done ∧ Performed s c)
      = M.events.filter (fun c => M.contribObj? c = some o ∧ P.num c = (s.obj o).done) := by
    apply Finset.filter_congr
    intro c _
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hall c h1 h2⟩
  have := hI.got_lt o
  rw [hI.got_eq o, hf, hE.sum o _ hd] at this
  exact lt_irrefl _ this

theorem Inv.num_eq_done (hE : M.Exact P) (hG1 : M.NoEarlyArrival P) {rank : SyncEv T → Nat}
    (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s : SyncState T} (hI : Inv M P s) {t : Fin T}
    {o a : Nat} (hx : M.act t (s.pc t) = some (.contrib o a)) :
    P.num (t, s.pc t) = (s.obj o).done := by
  set x : SyncEv T := (t, s.pc t)
  have hxc : M.contribObj? x = some o := contribObj?_eq.2 ⟨a, hx⟩
  have hxv : x.2 < (M.prog x.1).length := act_lt hx
  have hxn : ¬ Performed s x := by simp [Performed, x]
  obtain ⟨-, hx0, hx1⟩ := hE.contrib o x hxc
  rcases lt_trichotomy (P.num x) (s.obj o).done with h | h | h
  · exact absurd (hI.lt_perf o x hxc h) hxn
  · exact h
  · exfalso
    let perf' : SyncEv T → Prop := fun e => Performed s e ∨ e = x
    have hclosed : ∀ a b, M.Edge P a b → perf' b → perf' a := by
      intro a b hab hb
      rcases hb with hb | rfl
      · exact Or.inl (hI.closed a b hab hb)
      · rcases edge_iff.1 hab with ⟨h1, h2, -⟩ | ⟨o', -, hb', -⟩
        · left; unfold Performed; rw [h1]; simp [x] at h2 ⊢; omega
        · rw [waitObj?_of_contrib hxc] at hb'; cases hb'
    have hchain : ∀ m : ℕ, ∀ c, M.contribObj? c = some o → P.num c + m + 1 = P.num x → perf' c := by
      intro m
      induction m with
      | zero =>
        intro c hc hcn
        exact Before.perf hrank hclosed (hG1 o c x hc hxc (by omega)) (Or.inr rfl) hxv
      | succ m ih =>
        intro c hc hcn
        have hc0 := (hE.contrib o c hc).2.1
        obtain ⟨y, hyv, hyc, hyn⟩ := batch_nonempty hE (o := o) (J := (P.num c + 1).toNat) (by omega)
        have hy := ih y hyc (by omega)
        exact Before.perf hrank hclosed (hG1 o c y hc hyc (by omega)) hy (mem_events.1 hyv)
    have hd := hI.done_le o
    apply hI.not_all_current hE (o := o) (by omega)
    intro c hc hcn
    rcases hchain ((P.num x - (s.obj o).done - 1).toNat) c hc (by omega) with h' | rfl
    · exact h'
    · omega

theorem advance_self (s : SyncState T) (t : Fin T) : advance s t t = s.pc t + 1 := by simp [advance]
theorem advance_ne (s : SyncState T) {t t' : Fin T} (h : t' ≠ t) : advance s t t' = s.pc t' := by
  simp [advance, Function.update_of_ne h]

theorem Inv.contrib (hE : M.Exact P) (hG1 : M.NoEarlyArrival P) {rank : SyncEv T → Nat}
    (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s : SyncState T} (hI : Inv M P s) {t : Fin T}
    {o a : Nat} (hx : M.act t (s.pc t) = some (.contrib o a)) :
    Inv M P ⟨advance s t, Function.update s.obj o (M.addTo o a (s.obj o)),
      Function.update s.lastPhase t (s.obj o).done⟩ := by
  set x : SyncEv T := (t, s.pc t)
  have hxc : M.contribObj? x = some o := contribObj?_eq.2 ⟨a, hx⟩
  have hamt : M.amount x = a := by simp [amount, actAt, x, hx]
  have hxn : ¬ Performed s x := by simp [Performed, x]
  have hxv : x.2 < (M.prog x.1).length := act_lt hx
  have hnum : P.num x = (s.obj o).done := hI.num_eq_done hE hG1 hrank hx
  obtain ⟨hapos, -, hxph⟩ := hE.contrib o x hxc
  have hdle : (s.obj o).done ≤ P.phases o := by omega
  set d := (s.obj o).done with hd
  set A := M.events.filter (fun c => M.contribObj? c = some o ∧ P.num c = d)
  set F := M.events.filter (fun c => M.contribObj? c = some o ∧ P.num c = d ∧ Performed s c)
  have hxA : x ∈ A := Finset.mem_filter.2 ⟨mem_events.2 hxv, hxc, hnum⟩
  have hxF : x ∉ F := fun h => hxn (Finset.mem_filter.1 h).2.2.2
  have hFA : F ⊆ A := fun c hc => by
    rw [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  have hsumF : (s.obj o).got = ∑ c ∈ F, M.amount c := hI.got_eq o
  have hins : ∑ c ∈ insert x F, M.amount c = (s.obj o).got + a := by
    rw [Finset.sum_insert hxF, hamt, hsumF]; omega
  have hsub : ∑ c ∈ insert x F, M.amount c ≤ ∑ c ∈ A, M.amount c :=
    Finset.sum_le_sum_of_subset (Finset.insert_subset hxA hFA)
  have hrest : d = P.phases o → ∑ c ∈ A, M.amount c < M.need o d := fun h => by
    have := hE.rest o; rw [← h] at this; exact this
  have hle : (s.obj o).got + a ≤ M.need o d := by
    rcases lt_or_eq_of_le hdle with h | h
    · rw [← hins, ← hE.sum o d h]; exact hsub
    · have := hrest h; omega
  have hperf : ∀ e, Performed (⟨advance s t, Function.update s.obj o (M.addTo o a (s.obj o)),
      Function.update s.lastPhase t (s.obj o).done⟩ : SyncState T) e ↔ Performed s e ∨ e = x :=
    fun _ => performed_advance
  have hother : ∀ o', o' ≠ o → Function.update s.obj o (M.addTo o a (s.obj o)) o' = s.obj o' :=
    fun o' h => Function.update_of_ne h _ _
  have hxo : ∀ o', M.contribObj? x = some o' → o' = o := fun o' h => by rw [hxc] at h; injection h.symm
  have hwx : ∀ w o', M.waitObj? w = some o' → w ≠ x := fun w o' hw h => by
    subst h; rw [waitObj?_of_contrib hxc] at hw; cases hw
  by_cases hcomp : M.need o d ≤ (s.obj o).got + a
  · have hdph : d < P.phases o := by
      rcases lt_or_eq_of_le hdle with h | h
      · exact h
      · have := hrest h; omega
    have hsumA : ∑ c ∈ A, M.amount c = M.need o d := hE.sum o d hdph
    have hnew : M.addTo o a (s.obj o) = ⟨d + 1, 0⟩ := by simp [addTo, hcomp, d]
    have hallA : ∀ c ∈ A, c ∈ insert x F := by
      intro c hcA
      by_contra hcn
      have hlt := Finset.sum_lt_sum_of_subset (f := M.amount) (Finset.insert_subset hxA hFA) hcA hcn
        (hE.contrib o c (Finset.mem_filter.1 hcA).2.1).1 (fun _ _ _ => Nat.zero_le _)
      rw [hins, hsumA] at hlt; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro t'; by_cases ht : t' = t
      · subst ht; rw [advance_self]; exact hxv
      · rw [advance_ne s ht]; exact hI.pc_le t'
    · intro o'; by_cases ho : o' = o
      · subst ho; simp [hnew]; omega
      · rw [hother o' ho]; exact hI.done_le o'
    · intro o' c hc hp
      rcases (hperf c).1 hp with hp0 | rfl
      · by_cases ho : o' = o
        · subst ho; simp only [Function.update_self, hnew]; have := hI.perf_le o' c hc hp0; push_cast; omega
        · rw [hother o' ho]; exact hI.perf_le o' c hc hp0
      · have := hxo o' hc; subst this; simp only [Function.update_self, hnew]; push_cast; omega
    · intro o' c hc hlt
      by_cases ho : o' = o
      · subst ho
        simp only [Function.update_self, hnew] at hlt
        rcases lt_or_eq_of_le (show P.num c ≤ d by push_cast at hlt; omega) with h | h
        · exact (hperf c).2 (Or.inl (hI.lt_perf o' c hc h))
        · rcases Finset.mem_insert.1 (hallA c (Finset.mem_filter.2 ⟨mem_events_of_contrib hc, hc, h⟩)) with rfl | hF
          · exact (hperf _).2 (Or.inr rfl)
          · exact (hperf c).2 (Or.inl (Finset.mem_filter.1 hF).2.2.2)
      · rw [hother o' ho] at hlt; exact (hperf c).2 (Or.inl (hI.lt_perf o' c hc hlt))
    · intro o'
      by_cases ho : o' = o
      · subst ho
        simp only [Function.update_self, hnew]
        symm; apply Finset.sum_eq_zero
        intro c hcm
        rw [Finset.mem_filter] at hcm
        obtain ⟨-, hc, hcn, hp⟩ := hcm
        exfalso
        rcases (hperf c).1 hp with hp0 | rfl
        · have := hI.perf_le o' c hc hp0; push_cast at hcn; omega
        · push_cast at hcn; omega
      · simp only [hother o' ho]
        rw [hI.got_eq o']
        apply Finset.sum_congr _ (fun _ _ => rfl)
        apply Finset.filter_congr
        intro c _
        constructor
        · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, (hperf c).2 (Or.inl h3)⟩
        · rintro ⟨h1, h2, h3⟩
          rcases (hperf c).1 h3 with h3 | rfl
          · exact ⟨h1, h2, h3⟩
          · exact absurd (hxo o' h1) ho
    · intro o'; by_cases ho : o' = o
      · subst ho; simp [hnew]; exact hE.need_pos o' _
      · rw [hother o' ho]; exact hI.got_lt o'
    · intro o' w hw hp
      rcases (hperf w).1 hp with hp0 | h
      · have := hI.wait_le o' w hw hp0
        by_cases ho : o' = o
        · subst ho; simp only [Function.update_self, hnew]; push_cast; omega
        · rw [hother o' ho]; exact this
      · exact absurd h (hwx w o' hw)
    · intro t' o' h
      by_cases ht : t' = t
      · subst ht
        simp only [advance_self] at h ⊢
        simp only [Function.update_self]
        simp only [Nat.add_sub_cancel]
        exact hnum.symm
      · simp only [advance_ne s ht, Function.update_of_ne ht] at h ⊢
        exact hI.last_eq t' o' h
  · have hnew : M.addTo o a (s.obj o) = ⟨d, (s.obj o).got + a⟩ := by simp [addTo, hcomp, d]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro t'; by_cases ht : t' = t
      · subst ht; rw [advance_self]; exact hxv
      · rw [advance_ne s ht]; exact hI.pc_le t'
    · intro o'; by_cases ho : o' = o
      · subst ho; simp [hnew]; omega
      · rw [hother o' ho]; exact hI.done_le o'
    · intro o' c hc hp
      rcases (hperf c).1 hp with hp0 | rfl
      · by_cases ho : o' = o
        · subst ho; simp only [Function.update_self, hnew]; exact hI.perf_le o' c hc hp0
        · rw [hother o' ho]; exact hI.perf_le o' c hc hp0
      · have := hxo o' hc; subst this; simp only [Function.update_self, hnew]; omega
    · intro o' c hc hlt
      by_cases ho : o' = o
      · subst ho; simp only [Function.update_self, hnew] at hlt
        exact (hperf c).2 (Or.inl (hI.lt_perf o' c hc hlt))
      · rw [hother o' ho] at hlt; exact (hperf c).2 (Or.inl (hI.lt_perf o' c hc hlt))
    · intro o'
      by_cases ho : o' = o
      · subst ho
        simp only [Function.update_self, hnew]
        rw [← hins]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext c
        simp only [Finset.mem_insert, Finset.mem_filter, F]
        constructor
        · rintro (rfl | ⟨h0, h1, h2, h3⟩)
          · exact ⟨mem_events.2 hxv, hxc, hnum, (hperf _).2 (Or.inr rfl)⟩
          · exact ⟨h0, h1, h2, (hperf c).2 (Or.inl h3)⟩
        · rintro ⟨h0, h1, h2, h3⟩
          rcases (hperf c).1 h3 with h3 | rfl
          · exact Or.inr ⟨h0, h1, h2, h3⟩
          · exact Or.inl rfl
      · simp only [hother o' ho]
        rw [hI.got_eq o']
        apply Finset.sum_congr _ (fun _ _ => rfl)
        apply Finset.filter_congr
        intro c _
        constructor
        · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, (hperf c).2 (Or.inl h3)⟩
        · rintro ⟨h1, h2, h3⟩
          rcases (hperf c).1 h3 with h3 | rfl
          · exact ⟨h1, h2, h3⟩
          · exact absurd (hxo o' h1) ho
    · intro o'; by_cases ho : o' = o
      · subst ho; simp [hnew]; omega
      · rw [hother o' ho]; exact hI.got_lt o'
    · intro o' w hw hp
      rcases (hperf w).1 hp with hp0 | h
      · have := hI.wait_le o' w hw hp0
        by_cases ho : o' = o
        · subst ho; simp only [Function.update_self, hnew]; exact this
        · rw [hother o' ho]; exact this
      · exact absurd h (hwx w o' hw)
    · intro t' o' h
      by_cases ht : t' = t
      · subst ht
        simp only [advance_self] at h ⊢
        simp only [Function.update_self]
        simp only [Nat.add_sub_cancel]
        exact hnum.symm
      · simp only [advance_ne s ht, Function.update_of_ne ht] at h ⊢
        exact hI.last_eq t' o' h

theorem Inv.wait (hW : M.WellNumbered P) {s : SyncState T} (hI : Inv M P s) {t : Fin T} {o : Nat}
    (hw : M.waitObj? (t, s.pc t) = some o) (hdone : P.num (t, s.pc t) + 1 ≤ (s.obj o).done) :
    Inv M P ⟨advance s t, s.obj, s.lastPhase⟩ := by
  set w : SyncEv T := (t, s.pc t)
  have hperf : ∀ e, Performed (⟨advance s t, s.obj, s.lastPhase⟩ : SyncState T) e ↔ Performed s e ∨ e = w :=
    fun _ => performed_advance
  have hwc : M.contribObj? w = none := contribObj?_of_wait hw
  have hwv : s.pc t < (M.prog t).length := by
    rcases waitObj?_eq.1 hw with ⟨p, hp⟩ | hp
    · exact act_lt hp
    · exact act_lt hp
  have hcw : ∀ c o', M.contribObj? c = some o' → c ≠ w := fun c o' hc h => by
    subst h; rw [hwc] at hc; cases hc
  refine ⟨?_, hI.done_le, ?_, ?_, ?_, hI.got_lt, ?_, ?_⟩ <;> dsimp only
  · intro t'; by_cases ht : t' = t
    · subst ht; rw [advance_self]; exact hwv
    · rw [advance_ne s ht]; exact hI.pc_le t'
  · intro o' c hc hp
    rcases (hperf c).1 hp with hp0 | h
    · exact hI.perf_le o' c hc hp0
    · exact absurd h (hcw c o' hc)
  · intro o' c hc hlt; exact (hperf c).2 (Or.inl (hI.lt_perf o' c hc hlt))
  · intro o'
    rw [hI.got_eq o']
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro c _
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hperf c).2 (Or.inl h3)⟩
    · rintro ⟨h1, h2, h3⟩
      rcases (hperf c).1 h3 with h3 | h
      · exact ⟨h1, h2, h3⟩
      · exact absurd h (hcw c o' h1)
  · intro o' w' hw' hp
    rcases (hperf w').1 hp with hp0 | rfl
    · exact hI.wait_le o' w' hw' hp0
    · rw [hw] at hw'; injection hw' with h; subst h; exact hdone
  · intro t' o' h
    by_cases ht : t' = t
    · subst ht
      rw [advance_self] at h
      obtain ⟨a, -, ha, -⟩ := hW.round t' _ o' h
      simp only [Nat.add_sub_cancel] at ha
      rcases waitObj?_eq.1 hw with ⟨p, hp⟩ | hp
      · simp [actAt, w] at hp; rw [hp] at ha; cases ha
      · simp [actAt, w] at hp; rw [hp] at ha; cases ha
    · rw [advance_ne s ht] at h ⊢; exact hI.last_eq t' o' h

theorem Inv.waitParity_done (hW : M.WellNumbered P) {s : SyncState T} (hI : Inv M P s) {t : Fin T}
    {o p : Nat} (hx : M.act t (s.pc t) = some (.waitParity o p)) (hen : (s.obj o).done % 2 ≠ p) :
    P.num (t, s.pc t) + 1 ≤ (s.obj o).done := by
  obtain ⟨hp, hprev⟩ := hW.parity t (s.pc t) o p hx
  have hge : P.num (t, s.pc t) ≤ (s.obj o).done := by
    rcases hprev with h | ⟨i', hi', p', hact', hle⟩
    · omega
    · have := hI.wait_le o (t, i') (by simp [waitObj?, actAt, hact']) (by simp [Performed]; exact hi')
      omega
  omega

theorem Inv.waitRound_done (hW : M.WellNumbered P) {s : SyncState T} (hI : Inv M P s) {t : Fin T}
    {o : Nat} (hx : M.act t (s.pc t) = some (.waitRound o)) (hen : s.lastPhase t < (s.obj o).done) :
    P.num (t, s.pc t) + 1 ≤ (s.obj o).done := by
  have h1 := hI.last_eq t o hx
  obtain ⟨a, -, -, h2⟩ := hW.round t (s.pc t) o hx
  omega

theorem Inv.step (hE : M.Exact P) (hG1 : M.NoEarlyArrival P) (hW : M.WellNumbered P) {rank : SyncEv T → Nat}
    (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s s' : SyncState T} (hI : Inv M P s)
    (hst : M.Step s s') : Inv M P s' := by
  cases hst with
  | contrib hx => exact hI.contrib hE hG1 hrank hx
  | waitParity hx hen =>
    exact hI.wait hW (by simp [waitObj?, actAt, hx]) (hI.waitParity_done hW hx hen)
  | waitRound hx hen =>
    exact hI.wait hW (by simp [waitObj?, actAt, hx]) (hI.waitRound_done hW hx hen)

theorem rank_mono {rank : SyncEv T → Nat} (hrank : ∀ a b, M.Edge P a b → rank a < rank b) (t : Fin T) :
    ∀ j i, i ≤ j → j < (M.prog t).length → rank (t, i) ≤ rank (t, j) := by
  intro j
  induction j with
  | zero => intro i hi _; rw [Nat.le_zero.1 hi]
  | succ j ih =>
    intro i hi hj
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have h1 := ih i (by omega) (by omega)
      have h2 := hrank (t, j) (t, j + 1) (.prog hj)
      omega
    · rw [show i = j + 1 by omega]

theorem Inv.done_gt (hE : M.Exact P) {s : SyncState T} (hI : Inv M P s) {o : Nat} {J : ℤ}
    (hJ : J < P.phases o) (hall : ∀ c, M.contribObj? c = some o → P.num c = J → Performed s c) :
    J + 1 ≤ (s.obj o).done := by
  by_contra h
  push Not at h
  rcases lt_or_eq_of_le (show ((s.obj o).done : ℤ) ≤ J by omega) with h' | h'
  · obtain ⟨y, -, hyc, hyn⟩ := batch_nonempty hE (o := o) (J := J.toNat) (by omega)
    have := hI.perf_le o y hyc (hall y hyc (by omega))
    omega
  · exact hI.not_all_current hE (o := o) (by omega) (fun c hc hcn => hall c hc (by omega))

theorem Inv.done_le_wait (hG2 : M.NoLapping P) {rank : SyncEv T → Nat}
    (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s : SyncState T} (hI : Inv M P s) {w : SyncEv T}
    {o : Nat} (hw : M.waitObj? w = some o) (hwn : ¬ Performed s w) :
    (s.obj o).done ≤ P.num w + 1 := by
  by_contra h
  push Not at h
  have hph := hI.done_le o
  obtain ⟨y, hyc, hyn, hb⟩ := hG2 o w hw (by omega)
  have hyp : Performed s y := hI.lt_perf o y hyc (by omega)
  exact hwn (Before.perf hrank hI.closed hb hyp (mem_events.1 (mem_events_of_contrib hyc)))

theorem Inv.progress (hE : M.Exact P) (hN : M.Enough P) (hG2 : M.NoLapping P) (hW : M.WellNumbered P)
    {rank : SyncEv T → Nat} (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s : SyncState T}
    (hI : Inv M P s) (hnf : ¬ M.Finished s) : ∃ s', M.Step s s' := by
  let F := Finset.univ.filter (fun t => s.pc t < (M.prog t).length)
  have hne : F.Nonempty := by
    unfold Finished at hnf; push Not at hnf
    obtain ⟨t, ht⟩ := hnf
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
  obtain ⟨t, htF, hmin⟩ := F.exists_min_image (fun t => rank (t, s.pc t)) hne
  have hlt : s.pc t < (M.prog t).length := (Finset.mem_filter.1 htF).2
  set w : SyncEv T := (t, s.pc t)
  have hwn : ¬ Performed s w := by simp [Performed, w]
  have hall : ∀ o c, M.waitObj? w = some o → M.contribObj? c = some o → P.num c = P.num w → Performed s c := by
    intro o c hw hc hcn
    by_contra hcp
    have hcv := mem_events.1 (mem_events_of_contrib hc)
    have hcF : c.1 ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold Performed at hcp; omega⟩
    have h1 := rank_mono hrank c.1 c.2 (s.pc c.1) (by unfold Performed at hcp; omega) hcv
    have h2 := hrank c w (.phase hc hw hcn)
    have h3 := hmin c.1 hcF
    have h1' : rank (c.1, s.pc c.1) ≤ rank c := h1
    omega
  obtain ⟨a, ha⟩ : ∃ a, M.act t (s.pc t) = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
  cases a with
  | contrib o x => exact ⟨_, .contrib ha⟩
  | waitParity o p =>
    have hw : M.waitObj? w = some o := by simp [waitObj?, actAt, w, ha]
    have hge := hI.done_gt hE (hN o w hw) (fun c hc hcn => hall o c hw hc hcn)
    have hle := hI.done_le_wait hG2 hrank hw hwn
    obtain ⟨hp, -⟩ := hW.parity t (s.pc t) o p ha
    have hp' : (p : ℤ) = P.num w % 2 := hp
    exact ⟨_, .waitParity ha (by omega)⟩
  | waitRound o =>
    have hw : M.waitObj? w = some o := by simp [waitObj?, actAt, w, ha]
    have hge := hI.done_gt hE (hN o w hw) (fun c hc hcn => hall o c hw hc hcn)
    have h1 := hI.last_eq t o ha
    obtain ⟨b, -, -, h2⟩ := hW.round t (s.pc t) o ha
    have h2' : P.num (t, s.pc t - 1) = P.num w := h2
    exact ⟨_, .waitRound ha (by omega)⟩

theorem step_advance {s s' : SyncState T} (hst : M.Step s s') :
    ∃ t, s'.pc = advance s t ∧ s.pc t < (M.prog t).length := by
  cases hst with
  | contrib hx => exact ⟨_, rfl, act_lt hx⟩
  | waitParity hx _ => exact ⟨_, rfl, act_lt hx⟩
  | waitRound hx _ => exact ⟨_, rfl, act_lt hx⟩

def remaining (M : SyncModel T) (s : SyncState T) : ℕ := ∑ t, ((M.prog t).length - s.pc t)

theorem remaining_lt {s s' : SyncState T} (hst : M.Step s s') : M.remaining s' < M.remaining s := by
  obtain ⟨t, hpc, hlt⟩ := step_advance hst
  apply Finset.sum_lt_sum
  · intro t' _
    rw [hpc]
    by_cases ht : t' = t
    · subst ht; rw [advance_self]; omega
    · rw [advance_ne s ht]
  · refine ⟨t, Finset.mem_univ _, ?_⟩
    rw [hpc, advance_self]; omega

theorem inv_reach (hE : M.Exact P) (hG1 : M.NoEarlyArrival P) (hW : M.WellNumbered P)
    {rank : SyncEv T → Nat} (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s : SyncState T}
    (hs : ReflTransGen M.Step (SyncState.init T) s) : Inv M P s := by
  induction hs with
  | refl => exact inv_init hE hW
  | tail _ hst ih => exact ih.step hE hG1 hW hrank hst

/-- Deadlock freedom of `SyncModel` under conditions (E, N, G1, G2, O, WellNumbered). -/
theorem deadlockFree (hE : M.Exact P) (hN : M.Enough P) (hG1 : M.NoEarlyArrival P)
    (hG2 : M.NoLapping P) (hO : M.NoCircularWait P) (hW : M.WellNumbered P) : M.DeadlockFree := by
  obtain ⟨rank, hrank⟩ := hO
  have key : ∀ m s, Inv M P s → M.remaining s ≤ m →
      ∃ s', ReflTransGen M.Step s s' ∧ M.Finished s' := by
    intro m
    induction m with
    | zero =>
      intro s _ hμ
      refine ⟨s, .refl, fun t => ?_⟩
      have := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hμ)) t (Finset.mem_univ _)
      omega
    | succ m ih =>
      intro s hI hμ
      by_cases hf : M.Finished s
      · exact ⟨s, .refl, hf⟩
      · obtain ⟨s', hst⟩ := hI.progress hE hN hG2 hW hrank hf
        obtain ⟨s'', h1, h2⟩ := ih s' (hI.step hE hG1 hW hrank hst) (by have := remaining_lt hst; omega)
        exact ⟨s'', .head hst h1, h2⟩
  intro s hs
  exact key _ s (inv_reach hE hG1 hW hrank hs) le_rfl

/-- Termination of `SyncModel` under conditions (E, N, G1, G2, O, WellNumbered). -/
theorem terminates (hE : M.Exact P) (hN : M.Enough P) (hG1 : M.NoEarlyArrival P)
    (hG2 : M.NoLapping P) (hO : M.NoCircularWait P) (hW : M.WellNumbered P) : M.Terminates := by
  obtain ⟨rank, hrank⟩ := hO
  refine ⟨?_, ?_⟩
  · rintro ⟨f, -, hf⟩
    have h : ∀ i, M.remaining (f i) + i ≤ M.remaining (f 0) := by
      intro i
      induction i with
      | zero => omega
      | succ i ih => have := remaining_lt (hf i); omega
    have := h (M.remaining (f 0) + 1)
    omega
  · intro s hs hno
    by_contra hnf
    obtain ⟨s', hst⟩ := (inv_reach hE hG1 hW hrank hs).progress hE hN hG2 hW hrank hnf
    exact hno s' hst

/-! ### Generalized `WellNumberedHB` Safety, Progress, Deadlock Freedom & Termination -/

theorem Inv.closed_rt {s : SyncState T} (hI : Inv M P s) {a b : SyncEv T}
    (hrt : ReflTransGen (M.Edge P) a b) (hb : Performed s b) : Performed s a := by
  induction hrt with
  | refl => exact hb
  | tail _ he ih => exact ih (hI.closed _ _ he hb)

theorem Inv.waitParity_done_hb (hW : M.WellNumberedHB P) {s : SyncState T} (hI : Inv M P s)
    {t : Fin T} {o p : Nat} (ha : M.act t (s.pc t) = some (.waitParity o p))
    (hne : (s.obj o).done % 2 ≠ p) : P.num (t, s.pc t) < (s.obj o).done := by
  obtain ⟨hp, hprev⟩ := hW.parity t (s.pc t) o p ha
  rcases hprev with hle0 | ⟨j, hj, e, hwe, hle, hrt⟩
  · by_cases h0 : P.num (t, s.pc t) = 0
    · rw [h0] at hp; omega
    · omega
  · have hperf_e : Performed s e := hI.closed_rt hrt hj
    have h1 := hI.wait_le o e hwe hperf_e
    by_cases heq : P.num (t, s.pc t) = (s.obj o).done
    · exfalso; rw [heq] at hp; omega
    · omega

theorem inv_init_hb (hE : M.Exact P) (hW : M.WellNumberedHB P) : Inv M P (SyncState.init T) := by
  refine ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h; exact absurd h (by simp [Performed, SyncState.init])
  · intro o c hc hlt
    have := (hE.contrib o c hc).2.1
    simp [SyncState.init] at hlt; omega
  · intro o; simp [SyncState.init]
    symm; apply Finset.sum_eq_zero; intro c hc
    rw [Finset.mem_filter] at hc; exact absurd hc.2.2.2 (by simp [Performed])
  · intro o; simp [SyncState.init]; exact hE.need_pos o 0
  · intro _ _ _ h; exact absurd h (by simp [Performed, SyncState.init])
  · intro t o ha; obtain ⟨_, hpos, _⟩ := hW.round t 0 o ha; omega

theorem Inv.wait_hb {s : SyncState T} (hI : Inv M P s) {t : Fin T} {o : Nat}
    (hw : M.waitObj? (t, s.pc t) = some o) (hlt : P.num (t, s.pc t) < (s.obj o).done)
    (hnext : ∀ o', M.act t (s.pc t + 1) ≠ some (.waitRound o')) :
    Inv M P ⟨advance s t, s.obj, s.lastPhase⟩ := by
  have hxv : s.pc t + 1 ≤ (M.prog t).length := by
    unfold waitObj? actAt at hw
    cases ha : M.act t (s.pc t) with
    | none => rw [ha] at hw; cases hw
    | some a => exact act_lt ha
  have hwx : M.contribObj? (t, s.pc t) = none := by
    rcases waitObj?_eq.mp hw with ⟨p, ha⟩ | ha <;> simp [contribObj?, ha]
  have hperf : ∀ e, Performed ⟨advance s t, s.obj, s.lastPhase⟩ e ↔ Performed s e ∨ e = (t, s.pc t) := by
    intro e; unfold Performed
    by_cases ht : e.1 = t
    · cases e; simp only at ht; subst ht; simp [advance_self]; omega
    · simp only [advance_ne s ht]; exact ⟨Or.inl, fun h => h.elim id (fun he => absurd (congrArg Prod.fst he) ht)⟩
  refine ⟨?_, hI.done_le, ?_, ?_, ?_, hI.got_lt, ?_, ?_⟩ <;> dsimp only
  · intro t'; by_cases ht : t' = t
    · subst ht; rw [advance_self]; exact hxv
    · rw [advance_ne s ht]; exact hI.pc_le t'
  · intro o' c hc hp
    rcases (hperf c).1 hp with hp0 | rfl
    · exact hI.perf_le o' c hc hp0
    · rw [hwx] at hc; cases hc
  · intro o' c hc hl; exact (hperf c).2 (Or.inl (hI.lt_perf o' c hc hl))
  · intro o'; rw [hI.got_eq o']; apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr; intro c _; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hperf c).2 (Or.inl h3)⟩
    · rintro ⟨h1, h2, h3⟩
      rcases (hperf c).1 h3 with h3 | rfl
      · exact ⟨h1, h2, h3⟩
      · rw [hwx] at h1; cases h1
  · intro o' w hwo hp
    rcases (hperf w).1 hp with hp0 | rfl
    · exact hI.wait_le o' w hwo hp0
    · rw [hw] at hwo; cases hwo; exact hlt
  · intro t' o' ha
    by_cases ht : t' = t
    · subst ht; rw [advance_self] at ha; exact absurd ha (hnext o')
    · rw [advance_ne s ht] at ha ⊢; exact hI.last_eq t' o' ha

theorem Inv.waitRound_done_hb (hW : M.WellNumberedHB P) {s : SyncState T} (hI : Inv M P s)
    {t : Fin T} {o : Nat} (ha : M.act t (s.pc t) = some (.waitRound o))
    (hlt : s.lastPhase t < (s.obj o).done) : P.num (t, s.pc t) < (s.obj o).done := by
  have h1 := hI.last_eq t o ha
  obtain ⟨_, _, _, h2⟩ := hW.round t (s.pc t) o ha
  omega

theorem Inv.step_hb (hE : M.Exact P) (hG1 : M.NoEarlyArrival P) (hW : M.WellNumberedHB P)
    {rank : SyncEv T → Nat} (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s s' : SyncState T}
    (hI : Inv M P s) (hst : M.Step s s') : Inv M P s' := by
  cases hst with
  | contrib ha => exact hI.contrib hE hG1 hrank ha
  | waitParity ha hne =>
    refine hI.wait_hb (by simp [waitObj?, actAt, ha]) (hI.waitParity_done_hb hW ha hne) ?_
    intro o' hnext
    obtain ⟨a, _, hc, _⟩ := hW.round _ _ o' hnext
    simp [ha] at hc
  | waitRound ha hlt =>
    refine hI.wait_hb (by simp [waitObj?, actAt, ha]) (hI.waitRound_done_hb hW ha hlt) ?_
    intro o' hnext
    obtain ⟨a, _, hc, _⟩ := hW.round _ _ o' hnext
    simp [ha] at hc

theorem Inv.progress_hb (hE : M.Exact P) (hN : M.Enough P) (hG2 : M.NoLapping P) (hW : M.WellNumberedHB P)
    {rank : SyncEv T → Nat} (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s : SyncState T}
    (hI : Inv M P s) (hnf : ¬ M.Finished s) : ∃ s', M.Step s s' := by
  let F := Finset.univ.filter (fun t => s.pc t < (M.prog t).length)
  have hne : F.Nonempty := by
    unfold Finished at hnf; push Not at hnf
    obtain ⟨t, ht⟩ := hnf
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
  obtain ⟨t, htF, hmin⟩ := F.exists_min_image (fun t => rank (t, s.pc t)) hne
  have hlt : s.pc t < (M.prog t).length := (Finset.mem_filter.1 htF).2
  set w : SyncEv T := (t, s.pc t)
  have hwn : ¬ Performed s w := by simp [Performed, w]
  have hall : ∀ o c, M.waitObj? w = some o → M.contribObj? c = some o → P.num c = P.num w → Performed s c := by
    intro o c hw hc hcn
    by_contra hcp
    have hcv := mem_events.1 (mem_events_of_contrib hc)
    have hcF : c.1 ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold Performed at hcp; omega⟩
    have h1 := rank_mono hrank c.1 c.2 (s.pc c.1) (by unfold Performed at hcp; omega) hcv
    have h2 := hrank c w (.phase hc hw hcn)
    have h3 := hmin c.1 hcF
    have h1' : rank (c.1, s.pc c.1) ≤ rank c := h1
    omega
  obtain ⟨a, ha⟩ : ∃ a, M.act t (s.pc t) = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
  cases a with
  | contrib o x => exact ⟨_, .contrib ha⟩
  | waitParity o p =>
    have hw : M.waitObj? w = some o := by simp [waitObj?, actAt, w, ha]
    have hge := hI.done_gt hE (hN o w hw) (fun c hc hcn => hall o c hw hc hcn)
    have hle := hI.done_le_wait hG2 hrank hw hwn
    obtain ⟨hp, -⟩ := hW.parity t (s.pc t) o p ha
    have hp' : (p : ℤ) = P.num w % 2 := hp
    exact ⟨_, .waitParity ha (by omega)⟩
  | waitRound o =>
    have hw : M.waitObj? w = some o := by simp [waitObj?, actAt, w, ha]
    have hge := hI.done_gt hE (hN o w hw) (fun c hc hcn => hall o c hw hc hcn)
    have h1 := hI.last_eq t o ha
    obtain ⟨b, -, -, h2⟩ := hW.round t (s.pc t) o ha
    have h2' : P.num (t, s.pc t - 1) = P.num w := h2
    exact ⟨_, .waitRound ha (by omega)⟩

theorem inv_reach_hb (hE : M.Exact P) (hG1 : M.NoEarlyArrival P) (hW : M.WellNumberedHB P)
    {rank : SyncEv T → Nat} (hrank : ∀ a b, M.Edge P a b → rank a < rank b) {s : SyncState T}
    (hs : ReflTransGen M.Step (SyncState.init T) s) : Inv M P s := by
  induction hs with
  | refl => exact inv_init_hb hE hW
  | tail _ hst ih => exact ih.step_hb hE hG1 hW hrank hst

/-- Deadlock freedom of `SyncModel` under conditions (E, N, G1, G2, O, WellNumberedHB). -/
theorem deadlockFree_hb (hE : M.Exact P) (hN : M.Enough P) (hG1 : M.NoEarlyArrival P)
    (hG2 : M.NoLapping P) (hO : M.NoCircularWait P) (hW : M.WellNumberedHB P) : M.DeadlockFree := by
  obtain ⟨rank, hrank⟩ := hO
  have key : ∀ m s, Inv M P s → M.remaining s ≤ m →
      ∃ s', ReflTransGen M.Step s s' ∧ M.Finished s' := by
    intro m
    induction m with
    | zero =>
      intro s _ hμ
      refine ⟨s, .refl, fun t => ?_⟩
      have := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hμ)) t (Finset.mem_univ _)
      omega
    | succ m ih =>
      intro s hI hμ
      by_cases hf : M.Finished s
      · exact ⟨s, .refl, hf⟩
      · obtain ⟨s', hst⟩ := hI.progress_hb hE hN hG2 hW hrank hf
        obtain ⟨s'', h1, h2⟩ := ih s' (hI.step_hb hE hG1 hW hrank hst) (by have := remaining_lt hst; omega)
        exact ⟨s'', .head hst h1, h2⟩
  intro s hs
  exact key _ s (inv_reach_hb hE hG1 hW hrank hs) le_rfl

/-- Termination of `SyncModel` under conditions (E, N, G1, G2, O, WellNumberedHB). -/
theorem terminates_hb (hE : M.Exact P) (hN : M.Enough P) (hG1 : M.NoEarlyArrival P)
    (hG2 : M.NoLapping P) (hO : M.NoCircularWait P) (hW : M.WellNumberedHB P) : M.Terminates := by
  obtain ⟨rank, hrank⟩ := hO
  refine ⟨?_, ?_⟩
  · rintro ⟨f, -, hf⟩
    have h : ∀ i, M.remaining (f i) + i ≤ M.remaining (f 0) := by
      intro i
      induction i with
      | zero => omega
      | succ i ih => have := remaining_lt (hf i); omega
    have := h (M.remaining (f 0) + 1)
    omega
  · intro s hs hno
    by_contra hnf
    obtain ⟨s', hst⟩ := (inv_reach_hb hE hG1 hW hrank hs).progress_hb hE hN hG2 hW hrank hnf
    exact hno s' hst

/-- Zero-synchronization corollary: a model with no synchronization actions on any thread is
unconditionally deadlock-free. -/
theorem empty_deadlockFree (hemp : ∀ t, M.prog t = []) : M.DeadlockFree := by
  intro s _
  refine ⟨s, .refl, fun t => ?_⟩
  rw [hemp t]
  exact Nat.zero_le _

/-- Zero-synchronization corollary: a model with no synchronization actions on any thread has no
circular wait under any plan. -/
theorem empty_noCircularWait (P : SyncPlan T) (hemp : ∀ t, M.prog t = []) : M.NoCircularWait P := by
  refine ⟨fun _ => 0, fun a b hab => ?_⟩
  cases hab with
  | @prog t i hlt =>
    rw [hemp t] at hlt
    simp at hlt
  | phase ha _ _ =>
    obtain ⟨x, hx⟩ := contribObj?_eq.1 ha
    have hlt := act_lt hx
    rw [hemp a.1] at hlt
    simp at hlt

variable (M P) in
/-- `a` happens before `b`: a chain of `Edge` rules leads from `a` to `b`. -/
def HappensBefore (a b : SyncEv T) : Prop := TransGen (M.Edge P) a b

theorem HappensBefore.irrefl (hO : M.NoCircularWait P) {a : SyncEv T} : ¬ M.HappensBefore P a a := by
  obtain ⟨rank, hrank⟩ := hO
  intro h
  have hts : M.Axioms P (fun e => (rank e : ℤ)) := fun a b hab => by
    show (rank a : ℤ) < rank b
    exact_mod_cast hrank a b hab
  have := trans_lt hts h
  omega

theorem before_iff_happensBefore (hO : M.NoCircularWait P) {x y : SyncEv T}
    (hy : y.2 < (M.prog y.1).length) :
    M.Before P x y ↔ M.HappensBefore P x y := by
  obtain ⟨rank, hrank⟩ := hO
  refine ⟨fun hxy => ?_, fun h _ hts => trans_lt hts h⟩
  let D : SyncEv T → Prop := fun e => ¬ (e = x ∨ M.HappensBefore P x e)
  have hclosed : ∀ a b, M.Edge P a b → D b → D a := by
    rintro a b hab hb (rfl | ha)
    · exact hb (Or.inr (.single hab))
    · exact hb (Or.inr (.tail ha hab))
  by_contra hn
  have hDy : D y := by
    rintro (rfl | h)
    · have := hxy _ (axioms_tsOf hrank (perf := fun _ => True) fun _ _ _ _ => trivial)
      omega
    · exact hn h
  exact Before.perf hrank hclosed hxy hDy hy (Or.inl rfl)

theorem Before.of_edge {a b : SyncEv T} (h : M.Edge P a b) : M.Before P a b :=
  fun _ hts => hts a b h

theorem Before.trans {a b c : SyncEv T} (hab : M.Before P a b) (hbc : M.Before P b c) :
    M.Before P a c :=
  fun ts hts => (hab ts hts).trans (hbc ts hts)

theorem Before.of_prog {t : Fin T} {i j : Nat} (hij : i < j) (hj : j < (M.prog t).length) :
    M.Before P (t, i) (t, j) := by
  have hrec : ∀ d > 0, i + d < (M.prog t).length → M.Before P (t, i) (t, i + d) := by
    intro d
    induction d with
    | zero => intro hd; omega
    | succ d ih =>
      intro _ hlt
      cases d with
      | zero => exact Before.of_edge (.prog (by simpa using hlt))
      | succ d' =>
        exact (ih (by omega) (by omega)).trans (Before.of_edge (.prog (by omega)))
  have heq : j = i + (j - i) := by omega
  rw [heq]
  exact hrec (j - i) (by omega) (by omega)

/-- Any contribution to object `o` at phase `P.num c ≤ P.num w` happens-before any wait on `o` at
phase `P.num w`, directly from the DLF conditions `Exact`, `Enough`, and `NoEarlyArrival`. -/
theorem Before.of_contrib_le_wait (hE : M.Exact P) (hN : M.Enough P) (hG1 : M.NoEarlyArrival P)
    {o : Nat} {c w : SyncEv T} (hc : M.contribObj? c = some o) (hw : M.waitObj? w = some o)
    (hle : P.num c ≤ P.num w) : M.Before P c w := by
  have hrec : ∀ d : Nat, ∀ x : SyncEv T,
      M.contribObj? x = some o → P.num x + (d : ℤ) = P.num w → M.Before P x w := by
    intro d
    induction d with
    | zero =>
      intro x hx hnum
      exact Before.of_edge (.phase hx hw (by omega))
    | succ d ih =>
      intro x hx hnum
      have hx0 := (hE.contrib o x hx).2.1
      have hwlt := hN o w hw
      obtain ⟨y, _, hyc, hyn⟩ := batch_nonempty hE (o := o) (J := (P.num x + 1).toNat) (by omega)
      have hyn' : P.num y = P.num x + 1 := by omega
      exact (hG1 o x y hx hyc hyn').trans (ih y hyc (by omega))
  exact hrec (P.num w - P.num c).toNat c hc (by omega)

/-- One-hop happens-before through a single synchronization object `o` (covering `bar.sync`,
named `bar.arrive`/`bar.sync`, `mbarrier` + TMA, `wgmma`, `cp.async`, and warp collectives). -/
theorem Before.of_one_hop (hE : M.Exact P) (hN : M.Enough P) (hG1 : M.NoEarlyArrival P)
    {o : Nat} {e₁ c w e₂ : SyncEv T}
    (h1 : e₁ = c ∨ M.Before P e₁ c)
    (hc : M.contribObj? c = some o) (hw : M.waitObj? w = some o) (hle : P.num c ≤ P.num w)
    (h2 : w = e₂ ∨ M.Before P w e₂) : M.Before P e₁ e₂ := by
  have hcw := Before.of_contrib_le_wait hE hN hG1 hc hw hle
  have h1w : M.Before P e₁ w := by
    rcases h1 with rfl | h1'
    · exact hcw
    · exact h1'.trans hcw
  rcases h2 with rfl | h2'
  · exact h1w
  · exact h1w.trans h2'

/-- Two-hop happens-before through an intermediate thread / warpgroup (e.g., producer → WG0 → WG1). -/
theorem Before.of_two_hops (hE : M.Exact P) (hN : M.Enough P) (hG1 : M.NoEarlyArrival P)
    {o₁ o₂ : Nat} {e₁ c₁ w₁ c₂ w₂ e₂ : SyncEv T}
    (h1 : e₁ = c₁ ∨ M.Before P e₁ c₁)
    (hc₁ : M.contribObj? c₁ = some o₁) (hw₁ : M.waitObj? w₁ = some o₁) (hle₁ : P.num c₁ ≤ P.num w₁)
    (hmid : w₁ = c₂ ∨ M.Before P w₁ c₂)
    (hc₂ : M.contribObj? c₂ = some o₂) (hw₂ : M.waitObj? w₂ = some o₂) (hle₂ : P.num c₂ ≤ P.num w₂)
    (h2 : w₂ = e₂ ∨ M.Before P w₂ e₂) : M.Before P e₁ e₂ := by
  have hop1 := Before.of_one_hop hE hN hG1 h1 hc₁ hw₁ hle₁ hmid
  exact Before.of_one_hop hE hN hG1 (Or.inr hop1) hc₂ hw₂ hle₂ h2

/-! ### Restricted Memory-Causality Happens-Before (`EdgeWhen`, `BeforeWhen`) -/

/-- Restricted synchronization edges allowing `.prog` and only `.phase` edges satisfying `allow a b`.
Used by DRF memory-causality tracking to exclude non-cumulative async-issue edges (PTX ISA §8.9.1.1:
CTA→copy-thread `copyObjId` and non-releasing `mbarArrive` arrivals) while keeping all synchronization
edges for DLF (`Edge` / `Before`). -/
inductive EdgeWhen (M : SyncModel T) (P : SyncPlan T) (allow : SyncEv T → SyncEv T → Prop) :
    SyncEv T → SyncEv T → Prop
  | prog {t : Fin T} {i : Nat} : i + 1 < (M.prog t).length → EdgeWhen M P allow (t, i) (t, i + 1)
  | phase {a b : SyncEv T} {o : Nat} :
      M.contribObj? a = some o → M.waitObj? b = some o → P.num a = P.num b →
      allow a b → EdgeWhen M P allow a b

def AxiomsWhen (M : SyncModel T) (P : SyncPlan T) (allow : SyncEv T → SyncEv T → Prop)
    (ts : SyncEv T → ℤ) : Prop :=
  ∀ a b, M.EdgeWhen P allow a b → ts a < ts b

def BeforeWhen (M : SyncModel T) (P : SyncPlan T) (allow : SyncEv T → SyncEv T → Prop)
    (x y : SyncEv T) : Prop :=
  ∀ ts, M.AxiomsWhen P allow ts → ts x < ts y

/-- Every `.waitRound o` at round `> 0` on thread `t` is preceded earlier in thread `t`'s program
by a `.waitRound o` at round `≥ n - 1` (satisfied unconditionally by auto-numbered `bar.sync`
rounds `0, 1, 2, ...` from `numberRawActs`). -/
def RoundPrev (M : SyncModel T) (P : SyncPlan T) (o : Nat) (t : Fin T) : Prop :=
  ∀ i, M.act t i = some (.waitRound o) →
    P.num (t, i) ≤ 0 ∨
    ∃ i' < i, M.act t i' = some (.waitRound o) ∧ P.num (t, i) ≤ P.num (t, i') + 1

theorem BeforeWhen.of_edge {allow : SyncEv T → SyncEv T → Prop} {a b : SyncEv T}
    (h : M.EdgeWhen P allow a b) : M.BeforeWhen P allow a b :=
  fun _ hts => hts a b h

theorem BeforeWhen.trans {allow : SyncEv T → SyncEv T → Prop} {a b c : SyncEv T}
    (hab : M.BeforeWhen P allow a b) (hbc : M.BeforeWhen P allow b c) :
    M.BeforeWhen P allow a c :=
  fun ts hts => (hab ts hts).trans (hbc ts hts)

theorem BeforeWhen.mono {allow₁ allow₂ : SyncEv T → SyncEv T → Prop}
    (hsub : ∀ a b, allow₁ a b → allow₂ a b) {a b : SyncEv T}
    (h : M.BeforeWhen P allow₁ a b) : M.BeforeWhen P allow₂ a b :=
  fun ts hts => h ts fun x y hxy => hts x y (by
    cases hxy with
    | prog hp => exact .prog hp
    | phase hc hw hn ha => exact .phase hc hw hn (hsub _ _ ha))

theorem BeforeWhen.to_before {allow : SyncEv T → SyncEv T → Prop} {a b : SyncEv T}
    (h : M.BeforeWhen P allow a b) : M.Before P a b :=
  fun ts hts => h ts fun x y hxy => hts x y (by
    cases hxy with
    | prog hp => exact .prog hp
    | phase hc hw hn _ => exact .phase hc hw hn)

theorem BeforeWhen.of_prog {allow : SyncEv T → SyncEv T → Prop} {t : Fin T} {i j : Nat}
    (hij : i < j) (hj : j < (M.prog t).length) :
    M.BeforeWhen P allow (t, i) (t, j) := by
  have hrec : ∀ d > 0, i + d < (M.prog t).length → M.BeforeWhen P allow (t, i) (t, i + d) := by
    intro d
    induction d with
    | zero => intro hd; omega
    | succ d ih =>
      intro _ hlt
      cases d with
      | zero => exact BeforeWhen.of_edge (.prog (by simpa using hlt))
      | succ d' =>
        exact (ih (by omega) (by omega)).trans (BeforeWhen.of_edge (.prog (by omega)))
  have heq : j = i + (j - i) := by omega
  rw [heq]
  exact hrec (j - i) (by omega) (by omega)

theorem BeforeWhen.of_contrib_eq_wait {allow : SyncEv T → SyncEv T → Prop}
    {o : Nat} {c w : SyncEv T}
    (hc : M.contribObj? c = some o) (hw : M.waitObj? w = some o)
    (heq : P.num c = P.num w) (hallow : allow c w) :
    M.BeforeWhen P allow c w :=
  BeforeWhen.of_edge (.phase hc hw heq hallow)

/-- Restricted happens-before from any releasing contributor `c` to any `.waitParity` event `w`
at `P.num c ≤ P.num w` on the same object `o`, directly from `Exact` and `WellNumbered` without
crossing any intermediate copy-thread or non-releasing edges. -/
theorem BeforeWhen.of_contrib_le_waitParity {allow : SyncEv T → SyncEv T → Prop}
    (hE : M.Exact P) (hW : M.WellNumbered P)
    {o p : Nat} {c w : SyncEv T}
    (hc : M.contribObj? c = some o) (hw : M.act w.1 w.2 = some (.waitParity o p))
    (hle : P.num c ≤ P.num w) (hallow : ∀ i', allow c (w.1, i')) :
    M.BeforeWhen P allow c w := by
  rcases w with ⟨t, i⟩
  have hrec : ∀ i, ∀ p, M.act t i = some (.waitParity o p) → P.num c ≤ P.num (t, i) →
      M.BeforeWhen P allow c (t, i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro p hact hle'
      by_cases heq : P.num c = P.num (t, i)
      · exact BeforeWhen.of_edge (.phase hc (waitObj?_eq.2 (Or.inl ⟨p, hact⟩)) heq (hallow i))
      · have hc0 := (hE.contrib o c hc).2.1
        obtain ⟨_, hprev⟩ := hW.parity t i o p hact
        rcases hprev with hle0 | ⟨i', hi', p', hact', hstep⟩
        · omega
        · exact (ih i' hi' p' hact' (by omega)).trans (BeforeWhen.of_prog hi' (act_lt hact))
  exact hrec i p hw hle

/-- Restricted happens-before from any releasing contributor `c` to any `.waitRound` event `w`
at `P.num c ≤ P.num w` on the same object `o`, directly from `Exact` and `RoundPrev`. -/
theorem BeforeWhen.of_contrib_le_waitRound {allow : SyncEv T → SyncEv T → Prop}
    (hE : M.Exact P) {o : Nat} {c w : SyncEv T}
    (hR : M.RoundPrev P o w.1)
    (hc : M.contribObj? c = some o) (hw : M.act w.1 w.2 = some (.waitRound o))
    (hle : P.num c ≤ P.num w) (hallow : ∀ i', allow c (w.1, i')) :
    M.BeforeWhen P allow c w := by
  rcases w with ⟨t, i⟩
  dsimp only at hR
  have hrec : ∀ i, M.act t i = some (.waitRound o) → P.num c ≤ P.num (t, i) →
      M.BeforeWhen P allow c (t, i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hact hle'
      by_cases heq : P.num c = P.num (t, i)
      · exact BeforeWhen.of_edge (.phase hc (waitObj?_eq.2 (Or.inr hact)) heq (hallow i))
      · have hc0 := (hE.contrib o c hc).2.1
        rcases hR i hact with hle0 | ⟨i', hi', hact', hstep⟩
        · omega
        · exact (ih i' hi' hact' (by omega)).trans (BeforeWhen.of_prog hi' (act_lt hact))
  exact hrec i hw hle

end Proofs
end SyncModel

/-! ## 4. Bridge to Structured PTX Operational Semantics (`SCTADeadlockFree`) -/

section Bridge
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {n T : Nat}

/-- Simulation bridge from structured CTA operational semantics (`SCTAStep L`) to `SyncModel T`. -/
structure SyncBridge (L : Launch 𝕜) (s₀ : SCTAConfig 𝕜 n) (M : SyncModel T) where
  abs    : SCTAConfig 𝕜 n → SyncState T
  init   : abs s₀ = SyncState.init T
  step   : ∀ s s', ReflTransGen (SCTAStep L) s₀ s → SCTAStep L s s' →
    abs s' = abs s ∨ TransGen M.Step (abs s) (abs s')
  enact  : ∀ s, ReflTransGen (SCTAStep L) s₀ s → ∀ a', M.Step (abs s) a' →
    ∃ s', ReflTransGen (SCTAStep L) s s' ∧ (abs s' = a' ∨ SCTAGoesWrong L s')
  finish : ∀ s, ReflTransGen (SCTAStep L) s₀ s → M.Finished (abs s) →
    ∃ s', ReflTransGen (SCTAStep L) s s' ∧ (SCTAGoesWrong L s' ∨ ∀ i, s'.exited i)

theorem SyncBridge.reach {L : Launch 𝕜} {s₀ : SCTAConfig 𝕜 n} {M : SyncModel T}
    (B : SyncBridge L s₀ M) {s : SCTAConfig 𝕜 n} (hs : ReflTransGen (SCTAStep L) s₀ s) :
    ReflTransGen M.Step (SyncState.init T) (B.abs s) := by
  induction hs with
  | refl => rw [B.init]
  | tail hr hst ih =>
    rcases B.step _ _ hr hst with h | h
    · rw [h]; exact ih
    · exact ih.trans h.to_reflTransGen

/-- A CTA bridged to a deadlock-free synchronization model is deadlock-free (`SCTADeadlockFree`). -/
theorem SyncBridge.deadlockFree {L : Launch 𝕜} {s₀ : SCTAConfig 𝕜 n} {M : SyncModel T}
    (B : SyncBridge L s₀ M) (hM : M.DeadlockFree) : SCTADeadlockFree L s₀ := by
  intro s hs
  obtain ⟨a', ha', hfin⟩ := hM _ (B.reach hs)
  suffices h : ∀ a, ReflTransGen M.Step a a' → ∀ s, ReflTransGen (SCTAStep L) s₀ s → B.abs s = a →
      ∃ s', ReflTransGen (SCTAStep L) s s' ∧ (SCTAGoesWrong L s' ∨ ∀ i, s'.exited i) from
    h _ ha' s hs rfl
  intro a ha
  induction ha using ReflTransGen.head_induction_on with
  | refl => intro s hs habs; exact B.finish s hs (habs ▸ hfin)
  | head hstep _ ih =>
    intro s hs habs
    obtain ⟨s1, hs1, h1⟩ := B.enact s hs _ (habs ▸ hstep)
    rcases h1 with h1 | h1
    · obtain ⟨s2, hs2, h2⟩ := ih s1 (hs.trans hs1) h1
      exact ⟨s2, hs1.trans hs2, h2⟩
    · exact ⟨s1, hs1, Or.inl h1⟩

/-- Master CTA deadlock-freedom theorem from `(E, N, G1, G2, O, WellNumbered)`. -/
theorem SyncBridge.deadlockFree_of_conditions {L : Launch 𝕜} {s₀ : SCTAConfig 𝕜 n} {M : SyncModel T}
    {P : SyncPlan T} (B : SyncBridge L s₀ M) (hE : M.Exact P) (hN : M.Enough P)
    (hG1 : M.NoEarlyArrival P) (hG2 : M.NoLapping P) (hO : M.NoCircularWait P) (hW : M.WellNumbered P) :
    SCTADeadlockFree L s₀ :=
  B.deadlockFree (SyncModel.deadlockFree hE hN hG1 hG2 hO hW)

/-- Master CTA deadlock-freedom theorem from `(E, N, G1, G2, O, WellNumberedHB)`. -/
theorem SyncBridge.deadlockFree_of_conditionsHB {L : Launch 𝕜} {s₀ : SCTAConfig 𝕜 n} {M : SyncModel T}
    {P : SyncPlan T} (B : SyncBridge L s₀ M) (hE : M.Exact P) (hN : M.Enough P)
    (hG1 : M.NoEarlyArrival P) (hG2 : M.NoLapping P) (hO : M.NoCircularWait P) (hW : M.WellNumberedHB P) :
    SCTADeadlockFree L s₀ :=
  B.deadlockFree (SyncModel.deadlockFree_hb hE hN hG1 hG2 hO hW)

/-- Master CTA deadlock-freedom theorem for zero-barrier kernels (`∀ t, M.prog t = []`). -/
theorem SyncBridge.deadlockFree_of_empty {L : Launch 𝕜} {s₀ : SCTAConfig 𝕜 n} {M : SyncModel T}
    (B : SyncBridge L s₀ M) (hemp : ∀ t, M.prog t = []) :
    SCTADeadlockFree L s₀ :=
  B.deadlockFree (SyncModel.empty_deadlockFree hemp)

end Bridge

end PtxSem.Symbolic.Reconstruct.DlfDrf
