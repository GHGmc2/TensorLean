import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import PtxSem.Semantics.Syntax
import Reconstruct.DlfDrf.SyncModel

/-!
# Release-Clean PTX Proxy-Scoped DRF-SC & Push/Pull Determinism (`Reconstruct.DlfDrf.DrfModel`)

Public `ProofCore` metatheory bridging NVIDIA PTX's weak memory consistency model (PTX ISA §8.9 +
§8.9.5 Mixed-Proxy Extensions) to sequentially-consistent-plus-async execution traces (`IsSCTrace`)
and deterministic push/pull last-write resolution.

Zero imports from `Check.*`, `Smt`/`Cvc5`, `HB`, `DLF`, `DRF`, `Alias`, `ErrorBound`, or the
private symbolic-execution engine. Zero `sorryAx` and zero non-standard axioms. -/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics Classical

/-! ## 1. Finite Acyclic Topological Sort & Maximal Elements -/

section TopoSort
variable {α : Type}

theorem exists_minimal_of_strictOrder {R : α → α → Prop}
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (S : Finset α) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, ¬ R x m := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain ⟨a, ha⟩ := hne
    by_cases hmin : ∀ x ∈ S, ¬ R x a
    · exact ⟨a, ha, hmin⟩
    · push Not at hmin
      let T := S.filter (fun x => R x a)
      have hTsub : T ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ S, ?_⟩
        intro heq
        have : a ∈ T := heq ▸ ha
        exact hirr a (Finset.mem_filter.mp this).2
      have hTne : T.Nonempty := by
        obtain ⟨x, hx, hxa⟩ := hmin
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩
      obtain ⟨m, hmT, hmMin⟩ := ih T hTsub hTne
      have hmS : m ∈ S := (Finset.mem_filter.mp hmT).1
      have hma : R m a := (Finset.mem_filter.mp hmT).2
      refine ⟨m, hmS, fun x hxS hxm => ?_⟩
      have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, htrans x m a hxm hma⟩
      exact hmMin x hxT hxm

theorem exists_maximal_of_strictOrder {R : α → α → Prop}
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (S : Finset α) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, ¬ R m x :=
  exists_minimal_of_strictOrder (R := fun x y => R y x) hirr
    (fun _ _ _ h1 h2 => htrans _ _ _ h2 h1) S hne

noncomputable def topoSortFinset [DecidableEq α] {R : α → α → Prop}
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z) :
    (S : Finset α) → { L : List α // L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
      ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), R L[i] L[j] → i < j }
  | S =>
    if hne : S.Nonempty then
      let hm := exists_minimal_of_strictOrder hirr htrans S hne
      let m := Classical.choose hm
      have hm_spec : m ∈ S ∧ ∀ x ∈ S, ¬ R x m := Classical.choose_spec hm
      have _hcard : (S.erase m).card < S.card := Finset.card_erase_lt_of_mem hm_spec.1
      let ⟨rest, hnodup, hmem, hord⟩ := topoSortFinset hirr htrans (S.erase m)
      ⟨m :: rest, by
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hm_in => ?_, hnodup⟩
          have := (hmem m).mp hm_in
          exact (Finset.mem_erase.mp this).1 rfl
        · intro x
          rw [List.mem_cons, hmem, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, hxS⟩)
            · exact hm_spec.1
            · exact hxS
          · intro hxS
            by_cases hxm : x = m
            · exact Or.inl hxm
            · exact Or.inr ⟨hxm, hxS⟩
        · intro i j hi hj hrel
          cases i with
          | zero =>
            cases j with
            | zero => exact False.elim (hirr m hrel)
            | succ j' => exact Nat.zero_lt_succ j'
          | succ i' =>
            have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
            cases j with
            | zero =>
              have hmem_i : rest[i'] ∈ rest := List.getElem_mem hi'
              have hmem_S : rest[i'] ∈ S := (Finset.mem_erase.mp ((hmem _).mp hmem_i)).2
              exact False.elim (hm_spec.2 _ hmem_S hrel)
            | succ j' =>
              exact Nat.succ_lt_succ (hord i' j' hi' (Nat.lt_of_succ_lt_succ hj) hrel)⟩
    else
      ⟨[], List.nodup_nil, fun x => ⟨fun h => by simp at h, fun hx => False.elim (hne ⟨x, hx⟩)⟩,
        fun _ _ hi => by simp at hi⟩
termination_by S => S.card

noncomputable def topoSort [Fintype α] [DecidableEq α] {R : α → α → Prop}
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z) : List α :=
  (topoSortFinset hirr htrans Finset.univ).val

theorem topoSort_nodup [Fintype α] [DecidableEq α] {R : α → α → Prop}
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z) :
    (topoSort hirr htrans).Nodup :=
  (topoSortFinset hirr htrans Finset.univ).property.1

theorem mem_topoSort [Fintype α] [DecidableEq α] {R : α → α → Prop}
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z) (x : α) :
    x ∈ topoSort hirr htrans :=
  ((topoSortFinset hirr htrans Finset.univ).property.2.1 x).mpr (Finset.mem_univ x)

theorem topoSort_respects [Fintype α] [DecidableEq α] {R : α → α → Prop}
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    {i j : Nat} (hi : i < (topoSort hirr htrans).length) (hj : j < (topoSort hirr htrans).length)
    (hrel : R ((topoSort hirr htrans)[i]) ((topoSort hirr htrans)[j])) : i < j :=
  (topoSortFinset hirr htrans Finset.univ).property.2.2 i j hi hj hrel

theorem exists_index_of_mem {L : List α} {x : α} (hx : x ∈ L) :
    ∃ (i : Nat) (hi : i < L.length), L[i] = x := by
  obtain ⟨⟨i, hi⟩, h⟩ := List.mem_iff_get.mp hx
  exact ⟨i, hi, h⟩

theorem getElem_ne_of_nodup {L : List α} (hnd : L.Nodup) {i j : Nat}
    (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) : L[i] ≠ L[j] := by
  intro heq
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)

end TopoSort

/-! ## 2. PTX ISA §8.9 + §8.9.5 Mixed-Proxy Axiomatic Memory Consistency Model -/

abbrev ByteAddr := Nat

inductive Scope where
  | cta
  | cluster
  | gpu
  | sys
  deriving DecidableEq, Repr

inductive Proxy where
  | generic
  | async
  deriving DecidableEq, Repr

inductive Strength where
  | weak
  | strong (sc : Scope)
  deriving DecidableEq, Repr

inductive SyncSem where
  | release
  | acquire
  | acqRel
  | relaxed
  deriving DecidableEq, Repr

inductive EvKind (Val : Type) where
  | read (sp : Space) (px : Proxy) (st : Strength) (bytes : Finset ByteAddr) (valR : ByteAddr → Val)
  | write (sp : Space) (px : Proxy) (st : Strength) (bytes : Finset ByteAddr) (valW : ByteAddr → Val)
  | rmw (sp : Space) (px : Proxy) (st : Strength) (bytes : Finset ByteAddr) (valR valW : ByteAddr → Val)
  | sync (sc : Scope) (sem : SyncSem)
  | proxyFence (sp : Option Space)
  | other

structure EventInfo (Val : Type) where
  tid     : Nat
  cta     : Nat
  cluster : Nat
  kind    : EvKind Val

namespace EventInfo
variable {Val : Type}

def isRead (e : EventInfo Val) : Prop :=
  match e.kind with | .read .. | .rmw .. => True | _ => False

def isWrite (e : EventInfo Val) : Prop :=
  match e.kind with | .write .. | .rmw .. => True | _ => False

def isRMW (e : EventInfo Val) : Prop :=
  match e.kind with | .rmw .. => True | _ => False

def isMem (e : EventInfo Val) : Prop := e.isRead ∨ e.isWrite

def bytesOf (e : EventInfo Val) : Finset ByteAddr :=
  match e.kind with
  | .read _ _ _ bs _ | .write _ _ _ bs _ | .rmw _ _ _ bs _ _ => bs
  | _ => ∅

def spaceOf (e : EventInfo Val) : Option Space :=
  match e.kind with
  | .read sp .. | .write sp .. | .rmw sp .. => some sp
  | _ => none

def proxyOf (e : EventInfo Val) : Option Proxy :=
  match e.kind with
  | .read _ px .. | .write _ px .. | .rmw _ px .. => some px
  | _ => none

def strengthOf (e : EventInfo Val) : Option Strength :=
  match e.kind with
  | .read _ _ st .. | .write _ _ st .. | .rmw _ _ st .. => some st
  | _ => none

def valR? (e : EventInfo Val) (b : ByteAddr) : Option Val :=
  match e.kind with
  | .read _ _ _ _ vr | .rmw _ _ _ _ vr _ => some (vr b)
  | _ => none

def valW? (e : EventInfo Val) (b : ByteAddr) : Option Val :=
  match e.kind with
  | .write _ _ _ _ vw | .rmw _ _ _ _ _ vw => some (vw b)
  | _ => none

def isProxyFenceFor (sp : Option Space) (e : EventInfo Val) : Prop :=
  match e.kind, sp with
  | .proxyFence none, some _ => True
  | .proxyFence (some s), some s' => s = s' ∧ s' ≠ .generic
  | _, _ => False

def inScope (sc : Scope) (e₁ e₂ : EventInfo Val) : Prop :=
  match sc with
  | .cta => e₁.cta = e₂.cta
  | .cluster => e₁.cluster = e₂.cluster
  | .gpu | .sys => True

def isReleaseSync (sc : Scope) (e : EventInfo Val) : Prop :=
  match e.kind with
  | .sync sc' .release | .sync sc' .acqRel => sc' = sc
  | _ => False

def isAcquireSync (sc : Scope) (e : EventInfo Val) : Prop :=
  match e.kind with
  | .sync sc' .acquire | .sync sc' .acqRel => sc' = sc
  | _ => False

def syncScoped (e₁ e₂ : EventInfo Val) : Prop :=
  ∃ s₁ s₂, e₁.isReleaseSync s₁ ∧ e₂.isAcquireSync s₂ ∧ e₁.inScope s₁ e₂ ∧ e₂.inScope s₂ e₁

theorem not_syncScoped_of_relaxed_left {e₁ e₂ : EventInfo Val} {sc : Scope}
    (h : e₁.kind = .sync sc .relaxed) : ¬ e₁.syncScoped e₂ := by
  rintro ⟨s₁, _, hrel, _, _, _⟩
  simp [isReleaseSync, h] at hrel

theorem not_syncScoped_of_relaxed_right {e₁ e₂ : EventInfo Val} {sc : Scope}
    (h : e₂.kind = .sync sc .relaxed) : ¬ e₁.syncScoped e₂ := by
  rintro ⟨_, s₂, _, hacq, _, _⟩
  simp [isAcquireSync, h] at hacq

end EventInfo

structure PTXGraph (Ev : Type) (Val : Type) where
  info    : Ev → EventInfo Val
  initMem : ByteAddr → Val
  po      : Ev → Ev → Prop
  sw      : Ev → Ev → Prop
  rf      : ByteAddr → Option Ev → Ev → Prop
  co      : ByteAddr → Ev → Ev → Prop

namespace PTXGraph
variable {Ev Val : Type} (G : PTXGraph Ev Val)

def isRead (e : Ev) : Prop := (G.info e).isRead
def isWrite (e : Ev) : Prop := (G.info e).isWrite
def isRMW (e : Ev) : Prop := (G.info e).isRMW
def isMem (e : Ev) : Prop := (G.info e).isMem
def bytesOf (e : Ev) : Finset ByteAddr := (G.info e).bytesOf
def spaceOf (e : Ev) : Option Space := (G.info e).spaceOf
def proxyOf (e : Ev) : Option Proxy := (G.info e).proxyOf
def strengthOf (e : Ev) : Option Strength := (G.info e).strengthOf
def touches (e : Ev) (b : ByteAddr) : Prop := b ∈ G.bytesOf e
def overlaps (x y : Ev) : Prop := ∃ b, G.touches x b ∧ G.touches y b
def conflicts (x y : Ev) : Prop := x ≠ y ∧ G.overlaps x y ∧ (G.isWrite x ∨ G.isWrite y)

theorem isRMW_isWrite {e : Ev} (h : G.isRMW e) : G.isWrite e := by
  unfold isRMW EventInfo.isRMW at h
  unfold isWrite EventInfo.isWrite
  cases hk : (G.info e).kind <;> simp [hk] at h ⊢

def valR (e : Ev) (b : ByteAddr) : Val :=
  match (G.info e).valR? b with | some v => v | none => G.initMem b

def valW (e : Ev) (b : ByteAddr) : Val :=
  match (G.info e).valW? b with | some v => v | none => G.initMem b

def morallyStrong (x y : Ev) : Prop :=
  ∃ s₁ s₂,
    G.strengthOf x = some (.strong s₁) ∧
    G.strengthOf y = some (.strong s₂) ∧
    (G.info x).inScope s₁ (G.info y) ∧
    (G.info y).inScope s₂ (G.info x) ∧
    G.proxyOf x = some .generic ∧
    G.proxyOf y = some .generic ∧
    G.bytesOf x = G.bytesOf y ∧
    G.overlaps x y

def baseCausality : Ev → Ev → Prop :=
  Relation.TransGen (fun x y => G.po x y ∨ G.sw x y)

theorem po_sub_baseCausality {x y : Ev} (h : G.po x y) : G.baseCausality x y :=
  .single (Or.inl h)

theorem sw_sub_baseCausality {x y : Ev} (h : G.sw x y) : G.baseCausality x y :=
  .single (Or.inr h)

theorem baseCausality_trans {x y z : Ev} (h1 : G.baseCausality x y) (h2 : G.baseCausality y z) :
    G.baseCausality x z :=
  h1.trans h2

def fenceCovers (f x : Ev) : Prop :=
  (G.info f).isProxyFenceFor (G.spaceOf x)

def proxyFenced (x y : Ev) : Prop :=
  ∃ f : Ev, G.fenceCovers f x ∧ G.baseCausality x f ∧ G.baseCausality f y

def ppBaseCausality (x y : Ev) : Prop :=
  G.baseCausality x y ∧
    ((G.proxyOf x = some .generic ∧ G.proxyOf y = some .generic) ∨
     (G.proxyOf x = G.proxyOf y ∧ (G.info x).cta = (G.info y).cta) ∨
     G.proxyFenced x y)

def rfRel (w r : Ev) : Prop := ∃ b, G.rf b (some w) r
def coRel (w₁ w₂ : Ev) : Prop := ∃ b, G.co b w₁ w₂

def fr (b : ByteAddr) (r w : Ev) : Prop :=
  G.isRead r ∧ G.isWrite w ∧ G.touches r b ∧ G.touches w b ∧ r ≠ w ∧
    (G.rf b none r ∨ ∃ w₀, G.rf b (some w₀) r ∧ G.co b w₀ w)

def frRel (r w : Ev) : Prop := ∃ b, G.fr b r w
def comm (x y : Ev) : Prop := G.rfRel x y ∨ G.coRel x y ∨ G.frRel x y

def strongComm (x y : Ev) : Prop :=
  G.comm x y ∧ G.morallyStrong x y ∧ ¬ G.ppBaseCausality x y ∧ ¬ G.ppBaseCausality y x

def BaseCausalityAcyclic : Prop := ∀ e, ¬ G.baseCausality e e

def swValid (x y : Ev) : Prop :=
  (G.info x).syncScoped (G.info y) ∨
  ((G.info x).kind = .other ∧ G.proxyOf y = some .async ∧ (G.info x).cluster = (G.info y).cluster) ∨
  (G.proxyOf x = some .async ∧ ∃ s₂, (G.info y).isAcquireSync s₂ ∧ (G.info y).inScope s₂ (G.info x))

structure PTXValid : Prop where
  po_irrefl : ∀ e, ¬ G.po e e
  po_trans : ∀ x y z, G.po x y → G.po y z → G.po x z
  po_same_tid : ∀ x y, G.po x y → (G.info x).tid = (G.info y).tid
  sw_wf : ∀ x y, G.sw x y → G.swValid x y
  rf_total : ∀ r b, G.isRead r → G.touches r b → ∃ src, G.rf b src r
  rf_unique : ∀ r b src₁ src₂, G.rf b src₁ r → G.rf b src₂ r → src₁ = src₂
  rf_some_wf : ∀ b w r, G.rf b (some w) r →
    G.isWrite w ∧ G.isRead r ∧ G.touches w b ∧ G.touches r b ∧ w ≠ r ∧ G.valR r b = G.valW w b
  rf_none_wf : ∀ b r, G.rf b none r →
    G.isRead r ∧ G.touches r b ∧ G.valR r b = G.initMem b
  co_irrefl : ∀ b w, ¬ G.co b w w
  co_trans : ∀ b w₁ w₂ w₃, G.co b w₁ w₂ → G.co b w₂ w₃ → G.co b w₁ w₃
  co_wf : ∀ b w₁ w₂, G.co b w₁ w₂ →
    G.isWrite w₁ ∧ G.isWrite w₂ ∧ G.touches w₁ b ∧ G.touches w₂ b
  co_morallyStrong_total : ∀ b w₁ w₂,
    G.isWrite w₁ → G.isWrite w₂ → G.touches w₁ b → G.touches w₂ b →
    w₁ ≠ w₂ → G.morallyStrong w₁ w₂ → G.co b w₁ w₂ ∨ G.co b w₂ w₁
  co_morallyStrong_atomic : ∀ b₁ b₂ w₁ w₂,
    G.morallyStrong w₁ w₂ → G.co b₁ w₁ w₂ → G.touches w₁ b₂ → G.co b₂ w₁ w₂
  coherence : ∀ b w₁ w₂,
    G.isWrite w₁ → G.isWrite w₂ → G.touches w₁ b → G.touches w₂ b →
    G.ppBaseCausality w₁ w₂ → G.co b w₁ w₂
  causality_comm : ∀ x y, G.ppBaseCausality x y → ¬ G.comm y x
  rmw_rf_co_irrefl : ∀ b w r, G.rf b (some w) r → ¬ G.co b r w
  atomicity_some : ∀ b w₀ r w', G.isRMW r → G.rf b (some w₀) r →
    ¬ (G.co b w₀ w' ∧ G.co b w' r)
  atomicity_none : ∀ b r w', G.isRMW r → G.rf b none r → ¬ G.co b w' r

theorem PTXValid.not_sw_of_relaxed_left (hv : G.PTXValid) {x y : Ev} {sc : Scope}
    (h : (G.info x).kind = .sync sc .relaxed) : ¬ G.sw x y := by
  intro hsw
  rcases hv.sw_wf x y hsw with hsc | ⟨ho, _, _⟩ | ⟨hp, _⟩
  · exact EventInfo.not_syncScoped_of_relaxed_left h hsc
  · simp [h] at ho
  · simp [proxyOf, EventInfo.proxyOf, h] at hp

theorem PTXValid.not_sw_of_relaxed_right (hv : G.PTXValid) {x y : Ev} {sc : Scope}
    (h : (G.info y).kind = .sync sc .relaxed) : ¬ G.sw x y := by
  intro hsw
  rcases hv.sw_wf x y hsw with hsc | ⟨_, hp, _⟩ | ⟨_, _, ha, _⟩
  · exact EventInfo.not_syncScoped_of_relaxed_right h hsc
  · simp [proxyOf, EventInfo.proxyOf, h] at hp
  · simp [EventInfo.isAcquireSync, h] at ha

theorem PTXValid.sw_cta_same_cta (hv : G.PTXValid) {x y : Ev} {sem₁ : SyncSem}
    (hx : (G.info x).kind = .sync .cta sem₁)
    (hsw : G.sw x y) : (G.info x).cta = (G.info y).cta := by
  rcases hv.sw_wf x y hsw with ⟨s₁, _, hrel, _, hin₁, _⟩ | ⟨ho, _, _⟩ | ⟨hp, _⟩
  · cases sem₁ <;> simp [EventInfo.isReleaseSync, hx] at hrel
    all_goals subst hrel; exact hin₁
  · simp [hx] at ho
  · simp [proxyOf, EventInfo.proxyOf, hx] at hp

/-! ## 3. Sequential SC+Async Execution Traces (`IsSCTrace`) -/

noncomputable def applyEvent (m : ByteAddr → Val) (e : Ev) : ByteAddr → Val :=
  fun b => if G.isWrite e ∧ G.touches e b then G.valW e b else m b

noncomputable def execFrom (m : ByteAddr → Val) (L : List Ev) : ByteAddr → Val :=
  L.foldl G.applyEvent m

noncomputable def execTrace (L : List Ev) : ByteAddr → Val :=
  G.execFrom G.initMem L

noncomputable def memBefore (L : List Ev) (i : Nat) : ByteAddr → Val :=
  G.execTrace (L.take i)

theorem execFrom_append (m : ByteAddr → Val) (L₁ L₂ : List Ev) :
    G.execFrom m (L₁ ++ L₂) = G.execFrom (G.execFrom m L₁) L₂ := by
  simp [execFrom, List.foldl_append]

theorem execFrom_eq_of_no_write (m : ByteAddr → Val) (L : List Ev) (b : ByteAddr)
    (hno : ∀ e ∈ L, ¬ (G.isWrite e ∧ G.touches e b)) :
    G.execFrom m L b = m b := by
  induction L generalizing m with
  | nil => rfl
  | cons e rest ih =>
    change G.execFrom (G.applyEvent m e) rest b = m b
    rw [ih _ (fun x hx => hno x (List.mem_cons_of_mem e hx))]
    have he : ¬ (G.isWrite e ∧ G.touches e b) := hno e List.mem_cons_self
    simp [applyEvent, he]

theorem execFrom_eq_last_write (m : ByteAddr → Val) (L : List Ev) (b : ByteAddr)
    {k : Nat} (hk : k < L.length)
    (hw : G.isWrite L[k] ∧ G.touches L[k] b)
    (hlast : ∀ (j : Nat) (hj : j < L.length), k < j → ¬ (G.isWrite L[j] ∧ G.touches L[j] b)) :
    G.execFrom m L b = G.valW L[k] b := by
  have hsplit : L = L.take k ++ [L[k]] ++ L.drop (k + 1) := by
    have h1 : L.take (k + 1) = L.take k ++ [L[k]] := List.take_succ_eq_append_getElem hk
    rw [← h1, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [execFrom_append, execFrom_append]
  rw [execFrom_eq_of_no_write]
  · simp [execFrom, applyEvent, hw]
  · intro e he
    obtain ⟨j', hj', heq⟩ := exists_index_of_mem he
    have hj_lt : k + 1 + j' < L.length := by
      rw [List.length_drop] at hj'; omega
    have he_eq : L[k + 1 + j'] = e := by
      rw [← heq, List.getElem_drop]
    rw [← he_eq]
    exact hlast (k + 1 + j') hj_lt (by omega)

structure IsSCTrace (L : List Ev) : Prop where
  nodup       : L.Nodup
  complete    : ∀ e : Ev, e ∈ L
  respects_po : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), G.po L[i] L[j] → i < j
  respects_sw : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), G.sw L[i] L[j] → i < j
  respects_co : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length) (b : ByteAddr),
                  G.co b L[i] L[j] → i < j
  reads_exact : ∀ (i : Nat) (hi : i < L.length) (b : ByteAddr),
                  G.isRead L[i] → G.touches L[i] b → G.valR L[i] b = G.memBefore L i b

theorem IsSCTrace.respects_baseCausality {G : PTXGraph Ev Val} {L : List Ev} (hsc : G.IsSCTrace L)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (hbc : G.baseCausality L[i] L[j]) : i < j := by
  have hgen : ∀ x y, G.baseCausality x y →
      ∀ (ix iy : Nat) (hix : ix < L.length) (hiy : iy < L.length),
      L[ix] = x → L[iy] = y → ix < iy := by
    intro x y h
    induction h with
    | single hstep =>
      intro ix iy hix hiy hx hy
      rw [← hx, ← hy] at hstep
      rcases hstep with hpo | hsw
      · exact hsc.respects_po ix iy hix hiy hpo
      · exact hsc.respects_sw ix iy hix hiy hsw
    | @tail mid dst _ hstep ih =>
      intro ix iz hix hiz hx hz
      obtain ⟨im, him, hm⟩ := exists_index_of_mem (hsc.complete mid)
      have h1 : ix < im := ih ix im hix him hx hm
      rw [← hm, ← hz] at hstep
      have h2 : im < iz := by
        rcases hstep with hpo | hsw
        · exact hsc.respects_po im iz him hiz hpo
        · exact hsc.respects_sw im iz him hiz hsw
      exact Nat.lt_trans h1 h2
  exact hgen _ _ hbc i j hi hj rfl rfl

/-! ## 4. Proxy-Scoped DRF-SC & Weak-DRF for Morally-Strong Atomics -/

def ProxyScopedDRF : Prop :=
  ∀ x y : Ev, G.conflicts x y → G.ppBaseCausality x y ∨ G.ppBaseCausality y x

theorem rf_sub_ppBaseCausality (hv : G.PTXValid) (hdrf : G.ProxyScopedDRF)
    {w r : Ev} (hrf : G.rfRel w r) : G.ppBaseCausality w r := by
  obtain ⟨b, hrfb⟩ := hrf
  obtain ⟨hw, _, hbw, hbr, hne, _⟩ := hv.rf_some_wf b w r hrfb
  have hconf : G.conflicts w r := ⟨hne, ⟨b, hbw, hbr⟩, Or.inl hw⟩
  rcases hdrf w r hconf with hwr | hrw
  · exact hwr
  · exact False.elim (hv.causality_comm r w hrw (Or.inl ⟨b, hrfb⟩))

theorem co_sub_ppBaseCausality (hv : G.PTXValid) (hdrf : G.ProxyScopedDRF)
    {w₁ w₂ : Ev} (hco : G.coRel w₁ w₂) : G.ppBaseCausality w₁ w₂ := by
  obtain ⟨b, hcob⟩ := hco
  obtain ⟨hw₁, _, hbw₁, hbw₂⟩ := hv.co_wf b w₁ w₂ hcob
  have hne : w₁ ≠ w₂ := fun heq => hv.co_irrefl b w₁ (heq ▸ hcob)
  have hconf : G.conflicts w₁ w₂ := ⟨hne, ⟨b, hbw₁, hbw₂⟩, Or.inl hw₁⟩
  rcases hdrf w₁ w₂ hconf with h12 | h21
  · exact h12
  · exact False.elim (hv.causality_comm w₂ w₁ h21 (Or.inr (Or.inl ⟨b, hcob⟩)))

theorem fr_sub_ppBaseCausality (hv : G.PTXValid) (hdrf : G.ProxyScopedDRF)
    {r w : Ev} (hfr : G.frRel r w) : G.ppBaseCausality r w := by
  obtain ⟨b, hr, hw, hbr, hbw, hne, hsrc⟩ := hfr
  have hconf : G.conflicts r w := ⟨hne, ⟨b, hbr, hbw⟩, Or.inr hw⟩
  rcases hdrf r w hconf with hrw | hwr
  · exact hrw
  · exact False.elim (hv.causality_comm w r hwr (Or.inr (Or.inr ⟨b, hr, hw, hbr, hbw, hne, hsrc⟩)))

/-- **PTX Proxy-Scoped DRF-SC**: every finite valid PTX weak-memory execution with acyclic
`baseCausality` and `ProxyScopedDRF` admits an explicit sequential `IsSCTrace`. -/
theorem ptx_proxy_scoped_drf_sc [Fintype Ev] [DecidableEq Ev]
    (hv : G.PTXValid) (hacyc : G.BaseCausalityAcyclic) (hdrf : G.ProxyScopedDRF) :
    ∃ L : List Ev, G.IsSCTrace L := by
  let L := topoSort hacyc (fun _ _ _ => G.baseCausality_trans)
  have hnodup : L.Nodup := topoSort_nodup hacyc (fun _ _ _ => G.baseCausality_trans)
  have hcomp : ∀ e, e ∈ L := mem_topoSort hacyc (fun _ _ _ => G.baseCausality_trans)
  have hord : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length),
      G.baseCausality L[i] L[j] → i < j :=
    fun i j hi hj h => topoSort_respects hacyc (fun _ _ _ => G.baseCausality_trans) hi hj h
  refine ⟨L, hnodup, hcomp, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hpo
    exact hord i j hi hj (G.po_sub_baseCausality hpo)
  · intro i j hi hj hsw
    exact hord i j hi hj (G.sw_sub_baseCausality hsw)
  · intro i j hi hj b hco
    exact hord i j hi hj (G.co_sub_ppBaseCausality hv hdrf ⟨b, hco⟩).1
  · intro i hi b hr hbr
    obtain ⟨src, hrf⟩ := hv.rf_total L[i] b hr hbr
    cases src with
    | none =>
      have hval := (hv.rf_none_wf b L[i] hrf).2.2
      rw [hval, memBefore, execTrace]
      symm
      apply G.execFrom_eq_of_no_write
      intro w hw_mem ⟨hw_is, hbw⟩
      obtain ⟨j, hj_take, heq⟩ := exists_index_of_mem hw_mem
      have hj_lt : j < i := by
        have hlt_i : j < min i L.length := by simpa [List.length_take] using hj_take
        exact Nat.lt_of_lt_of_le hlt_i (Nat.min_le_left i L.length)
      have hj : j < L.length := Nat.lt_trans hj_lt hi
      have hw_eq : L[j] = w := by rw [← heq, List.getElem_take]
      have hne : L[i] ≠ L[j] := getElem_ne_of_nodup hnodup hi hj (Nat.ne_of_gt hj_lt)
      have hfr : G.frRel L[i] L[j] :=
        ⟨b, hr, hw_eq ▸ hw_is, hbr, hw_eq ▸ hbw, hne, Or.inl hrf⟩
      have hij : i < j := hord i j hi hj (G.fr_sub_ppBaseCausality hv hdrf hfr).1
      omega
    | some w =>
      obtain ⟨hw, _, hbw, _, _, hval⟩ := hv.rf_some_wf b w L[i] hrf
      obtain ⟨k, hk, hwk⟩ := exists_index_of_mem (hcomp w)
      have hki : k < i := by
        apply hord k i hk hi
        rw [hwk]
        exact (G.rf_sub_ppBaseCausality hv hdrf ⟨b, hrf⟩).1
      have hk_take : k < (L.take i).length := by
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨hki, hk⟩
      rw [hval, memBefore, execTrace]
      symm
      have heq_take : (L.take i)[k] = w := by rw [List.getElem_take, hwk]
      rw [← heq_take]
      apply G.execFrom_eq_last_write G.initMem (L.take i) b hk_take
      · rw [heq_take]; exact ⟨hw, hbw⟩
      · intro j hj_take hkj ⟨hwj, hbj⟩
        have hj_lt : j < i := by
          have hlt_i : j < min i L.length := by simpa [List.length_take] using hj_take
          exact Nat.lt_of_lt_of_le hlt_i (Nat.min_le_left i L.length)
        have hj : j < L.length := Nat.lt_trans hj_lt hi
        have hlj : (L.take i)[j] = L[j] := List.getElem_take
        rw [hlj] at hwj hbj
        have hne_kj : L[k] ≠ L[j] := getElem_ne_of_nodup hnodup hk hj (Nat.ne_of_lt hkj)
        have hne_ij : L[i] ≠ L[j] := getElem_ne_of_nodup hnodup hi hj (Nat.ne_of_gt hj_lt)
        have hconf_kj : G.conflicts L[k] L[j] := ⟨hne_kj, ⟨b, hwk ▸ hbw, hbj⟩, Or.inl (hwk ▸ hw)⟩
        rcases hdrf L[k] L[j] hconf_kj with hpp_kj | hpp_jk
        · have hco_kj : G.co b w L[j] := by
            rw [← hwk]
            exact hv.coherence b L[k] L[j] (hwk ▸ hw) hwj (hwk ▸ hbw) hbj hpp_kj
          have hfr_ij : G.frRel L[i] L[j] :=
            ⟨b, hr, hwj, hbr, hbj, hne_ij, Or.inr ⟨w, hrf, hco_kj⟩⟩
          have hij : i < j := hord i j hi hj (G.fr_sub_ppBaseCausality hv hdrf hfr_ij).1
          omega
        · have hjk : j < k := hord j k hj hk hpp_jk.1
          omega

def ProxyScopedWDRF : Prop :=
  ∀ x y : Ev, G.conflicts x y →
    G.ppBaseCausality x y ∨ G.ppBaseCausality y x ∨ G.morallyStrong x y

def causComm : Ev → Ev → Prop :=
  Relation.TransGen (fun x y => G.baseCausality x y ∨ G.comm x y)

theorem causComm_trans {x y z : Ev} (h1 : G.causComm x y) (h2 : G.causComm y z) :
    G.causComm x z :=
  h1.trans h2

theorem comm_sub_base_or_strongComm (hv : G.PTXValid) (hwdrf : G.ProxyScopedWDRF)
    {x y : Ev} (hcomm : G.comm x y) :
    G.baseCausality x y ∨ G.strongComm x y := by
  have hconf : G.conflicts x y := by
    rcases hcomm with ⟨b, hrf⟩ | ⟨b, hco⟩ | ⟨b, hr, hw, hbr, hbw, hne, _⟩
    · obtain ⟨hw, _, hbw, hbr, hne, _⟩ := hv.rf_some_wf b x y hrf
      exact ⟨hne, ⟨b, hbw, hbr⟩, Or.inl hw⟩
    · obtain ⟨hw₁, _, hbw₁, hbw₂⟩ := hv.co_wf b x y hco
      exact ⟨fun heq => hv.co_irrefl b x (heq ▸ hco), ⟨b, hbw₁, hbw₂⟩, Or.inl hw₁⟩
    · exact ⟨hne, ⟨b, hbr, hbw⟩, Or.inr hw⟩
  rcases hwdrf x y hconf with hpp_xy | hpp_yx | hms
  · exact Or.inl hpp_xy.1
  · exact False.elim (hv.causality_comm y x hpp_yx hcomm)
  · by_cases hxy : G.ppBaseCausality x y
    · exact Or.inl hxy.1
    · by_cases hyx : G.ppBaseCausality y x
      · exact False.elim (hv.causality_comm y x hyx hcomm)
      · exact Or.inr ⟨hcomm, hms, hxy, hyx⟩

theorem causComm_acyclic_of_strongComm (hv : G.PTXValid) (hwdrf : G.ProxyScopedWDRF)
    (hstrong : ∀ e, ¬ Relation.TransGen (fun x y => G.baseCausality x y ∨ G.strongComm x y) e e) :
    ∀ e, ¬ G.causComm e e := by
  have hlift : ∀ x y, G.causComm x y →
      Relation.TransGen (fun u v => G.baseCausality u v ∨ G.strongComm u v) x y := by
    intro x y h
    induction h with
    | single hstep =>
      rcases hstep with hbc | hc
      · exact .single (Or.inl hbc)
      · exact .single (G.comm_sub_base_or_strongComm hv hwdrf hc)
    | tail _ hstep ih =>
      rcases hstep with hbc | hc
      · exact ih.tail (Or.inl hbc)
      · exact ih.tail (G.comm_sub_base_or_strongComm hv hwdrf hc)
  intro e hcyc
  exact hstrong e (hlift e e hcyc)

theorem ptx_proxy_scoped_wdrf_sc [Fintype Ev] [DecidableEq Ev]
    (hv : G.PTXValid) (hwdrf : G.ProxyScopedWDRF)
    (hstrong : ∀ e, ¬ Relation.TransGen (fun x y => G.baseCausality x y ∨ G.strongComm x y) e e) :
    ∃ L : List Ev, G.IsSCTrace L := by
  have hacyc : ∀ e, ¬ G.causComm e e := G.causComm_acyclic_of_strongComm hv hwdrf hstrong
  let L := topoSort hacyc (fun _ _ _ => G.causComm_trans)
  have hnodup : L.Nodup := topoSort_nodup hacyc (fun _ _ _ => G.causComm_trans)
  have hcomp : ∀ e, e ∈ L := mem_topoSort hacyc (fun _ _ _ => G.causComm_trans)
  have hord : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length),
      G.causComm L[i] L[j] → i < j :=
    fun i j hi hj h => topoSort_respects hacyc (fun _ _ _ => G.causComm_trans) hi hj h
  refine ⟨L, hnodup, hcomp, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hpo
    exact hord i j hi hj (.single (Or.inl (G.po_sub_baseCausality hpo)))
  · intro i j hi hj hsw
    exact hord i j hi hj (.single (Or.inl (G.sw_sub_baseCausality hsw)))
  · intro i j hi hj b hco
    exact hord i j hi hj (.single (Or.inr (Or.inr (Or.inl ⟨b, hco⟩))))
  · intro i hi b hr hbr
    obtain ⟨src, hrf⟩ := hv.rf_total L[i] b hr hbr
    cases src with
    | none =>
      have hval := (hv.rf_none_wf b L[i] hrf).2.2
      rw [hval, memBefore, execTrace]
      symm
      apply G.execFrom_eq_of_no_write
      intro w hw_mem ⟨hw_is, hbw⟩
      obtain ⟨j, hj_take, heq⟩ := exists_index_of_mem hw_mem
      have hj_lt : j < i := by
        have hlt_i : j < min i L.length := by simpa [List.length_take] using hj_take
        exact Nat.lt_of_lt_of_le hlt_i (Nat.min_le_left i L.length)
      have hj : j < L.length := Nat.lt_trans hj_lt hi
      have hw_eq : L[j] = w := by rw [← heq, List.getElem_take]
      have hne : L[i] ≠ L[j] := getElem_ne_of_nodup hnodup hi hj (Nat.ne_of_gt hj_lt)
      have hfr : G.frRel L[i] L[j] :=
        ⟨b, hr, hw_eq ▸ hw_is, hbr, hw_eq ▸ hbw, hne, Or.inl hrf⟩
      have hij : i < j := hord i j hi hj (.single (Or.inr (Or.inr (Or.inr hfr))))
      omega
    | some w =>
      obtain ⟨hw, _, hbw, _, _, hval⟩ := hv.rf_some_wf b w L[i] hrf
      obtain ⟨k, hk, hwk⟩ := exists_index_of_mem (hcomp w)
      have hki : k < i := by
        apply hord k i hk hi
        rw [hwk]
        exact .single (Or.inr (Or.inl ⟨b, hrf⟩))
      have hk_take : k < (L.take i).length := by
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨hki, hk⟩
      rw [hval, memBefore, execTrace]
      symm
      have heq_take : (L.take i)[k] = w := by rw [List.getElem_take, hwk]
      rw [← heq_take]
      apply G.execFrom_eq_last_write G.initMem (L.take i) b hk_take
      · rw [heq_take]; exact ⟨hw, hbw⟩
      · intro j hj_take hkj ⟨hwj, hbj⟩
        have hj_lt : j < i := by
          have hlt_i : j < min i L.length := by simpa [List.length_take] using hj_take
          exact Nat.lt_of_lt_of_le hlt_i (Nat.min_le_left i L.length)
        have hj : j < L.length := Nat.lt_trans hj_lt hi
        have hlj : (L.take i)[j] = L[j] := List.getElem_take
        rw [hlj] at hwj hbj
        have hne_kj : L[k] ≠ L[j] := getElem_ne_of_nodup hnodup hk hj (Nat.ne_of_lt hkj)
        have hne_ij : L[i] ≠ L[j] := getElem_ne_of_nodup hnodup hi hj (Nat.ne_of_gt hj_lt)
        have hconf_kj : G.conflicts L[k] L[j] := ⟨hne_kj, ⟨b, hwk ▸ hbw, hbj⟩, Or.inl (hwk ▸ hw)⟩
        have hco_or : G.co b w L[j] ∨ G.co b L[j] w := by
          rcases hwdrf L[k] L[j] hconf_kj with hpp_kj | hpp_jk | hms_kj
          · left; rw [← hwk]
            exact hv.coherence b L[k] L[j] (hwk ▸ hw) hwj (hwk ▸ hbw) hbj hpp_kj
          · right; rw [← hwk]
            exact hv.coherence b L[j] L[k] hwj (hwk ▸ hw) hbj (hwk ▸ hbw) hpp_jk
          · rw [← hwk]
            exact hv.co_morallyStrong_total b L[k] L[j] (hwk ▸ hw) hwj (hwk ▸ hbw) hbj hne_kj hms_kj
        rcases hco_or with hco_kj | hco_jk
        · have hfr_ij : G.frRel L[i] L[j] :=
            ⟨b, hr, hwj, hbr, hbj, hne_ij, Or.inr ⟨w, hrf, hco_kj⟩⟩
          have hij : i < j := hord i j hi hj (.single (Or.inr (Or.inr (Or.inr hfr_ij))))
          omega
        · have hjk : j < k := by
            apply hord j k hj hk
            rw [hwk]
            exact .single (Or.inr (Or.inr (Or.inl ⟨b, hco_jk⟩)))
          omega

def OutputReductionAtomics : Prop :=
  ∀ x y : Ev, G.strongComm x y →
    G.isRMW x ∧ G.isRMW y ∧ (∀ z, ¬ G.baseCausality x z) ∧ (∀ z, ¬ G.baseCausality y z)

theorem strongComm_rmw_implies_co (hv : G.PTXValid)
    {x y : Ev} (hrmwX : G.isRMW x) (hrmwY : G.isRMW y)
    (hms : G.morallyStrong x y) (hcomm : G.comm x y) :
    ∀ b, G.touches x b → G.co b x y := by
  have hwX : G.isWrite x := G.isRMW_isWrite hrmwX
  have hwY : G.isWrite y := G.isRMW_isWrite hrmwY
  have hco_one : ∃ b₀, G.co b₀ x y := by
    rcases hcomm with ⟨b₀, hrf⟩ | ⟨b₀, hco⟩ | ⟨b₀, _, _, hbx, hby, hne, hsrc⟩
    · obtain ⟨_, _, hbx, hby, hne, _⟩ := hv.rf_some_wf b₀ x y hrf
      rcases hv.co_morallyStrong_total b₀ x y hwX hwY hbx hby hne hms with hco | hco
      · exact ⟨b₀, hco⟩
      · exact False.elim (hv.rmw_rf_co_irrefl b₀ x y hrf hco)
    · exact ⟨b₀, hco⟩
    · rcases hv.co_morallyStrong_total b₀ x y hwX hwY hbx hby hne hms with hco | hco
      · exact ⟨b₀, hco⟩
      · rcases hsrc with hnone | ⟨w₀, hrf₀, hco₀⟩
        · exact False.elim (hv.atomicity_none b₀ x y hrmwX hnone hco)
        · exact False.elim (hv.atomicity_some b₀ w₀ x y hrmwX hrf₀ ⟨hco₀, hco⟩)
  obtain ⟨b₀, hco₀⟩ := hco_one
  intro b hbx
  exact hv.co_morallyStrong_atomic b₀ b x y hms hco₀ hbx

theorem output_atomics_no_strong_cycle (hv : G.PTXValid) (hacyc : G.BaseCausalityAcyclic)
    (hatom : G.OutputReductionAtomics) :
    ∀ e, ¬ Relation.TransGen (fun x y => G.baseCausality x y ∨ G.strongComm x y) e e := by
  have hterm_path : ∀ x y, Relation.TransGen (fun u v => G.baseCausality u v ∨ G.strongComm u v) x y →
      (∀ z, ¬ G.baseCausality x z) →
      (G.bytesOf x = G.bytesOf y ∧ ∀ b, G.touches x b → G.co b x y) ∧ (∀ z, ¬ G.baseCausality y z) := by
    intro x y h
    induction h with
    | single hstep =>
      intro hnoX
      rcases hstep with hbc | hsc
      · exact False.elim (hnoX _ hbc)
      · obtain ⟨hrmwX, hrmwY, _, hnoY⟩ := hatom _ _ hsc
        obtain ⟨_, _, _, _, _, _, _, _, hbytes, _⟩ := hsc.2.1
        exact ⟨⟨hbytes, G.strongComm_rmw_implies_co hv hrmwX hrmwY hsc.2.1 hsc.1⟩, hnoY⟩
    | @tail mid dst _ hstep ih =>
      intro hnoX
      obtain ⟨⟨hbytes_xm, hco_xm⟩, hnoM⟩ := ih hnoX
      rcases hstep with hbc | hsc
      · exact False.elim (hnoM _ hbc)
      · obtain ⟨hrmwM, hrmwD, _, hnoD⟩ := hatom _ _ hsc
        obtain ⟨_, _, _, _, _, _, _, _, hbytes_md, _⟩ := hsc.2.1
        refine ⟨⟨hbytes_xm.trans hbytes_md, fun b hbx => ?_⟩, hnoD⟩
        have hbm : G.touches mid b := by unfold touches; rw [← hbytes_xm]; exact hbx
        exact hv.co_trans b x mid dst (hco_xm b hbx)
          (G.strongComm_rmw_implies_co hv hrmwM hrmwD hsc.2.1 hsc.1 b hbm)
  have hsplit : ∀ x y, Relation.TransGen (fun u v => G.baseCausality u v ∨ G.strongComm u v) x y →
      G.baseCausality x y ∨
        ∃ u v, (x = u ∨ G.baseCausality x u) ∧ G.strongComm u v ∧
          (v = y ∨ Relation.TransGen (fun a b => G.baseCausality a b ∨ G.strongComm a b) v y) := by
    intro x y h
    induction h with
    | @single dst hstep =>
      rcases hstep with hbc | hsc
      · exact Or.inl hbc
      · exact Or.inr ⟨x, dst, Or.inl rfl, hsc, Or.inl rfl⟩
    | @tail mid dst _ hstep ih =>
      rcases ih with hbc_xm | ⟨u, v, hxu, hsc_uv, hvy⟩
      · rcases hstep with hbc_md | hsc_md
        · exact Or.inl (G.baseCausality_trans hbc_xm hbc_md)
        · exact Or.inr ⟨mid, dst, Or.inr hbc_xm, hsc_md, Or.inl rfl⟩
      · rcases hvy with rfl | hvy'
        · exact Or.inr ⟨u, v, hxu, hsc_uv, Or.inr (.single hstep)⟩
        · exact Or.inr ⟨u, v, hxu, hsc_uv, Or.inr (hvy'.tail hstep)⟩
  intro e hcyc
  rcases hsplit e e hcyc with hbc_ee | ⟨u, v, heu, hsc_uv, hve⟩
  · exact hacyc e hbc_ee
  · obtain ⟨_, _, _, hnoV⟩ := hatom u v hsc_uv
    have hv_to_v : Relation.TransGen (fun a b => G.baseCausality a b ∨ G.strongComm a b) v v := by
      have hv_to_u : v = u ∨ Relation.TransGen (fun a b => G.baseCausality a b ∨ G.strongComm a b) v u := by
        rcases hve with rfl | hve'
        · rcases heu with rfl | heu'
          · exact Or.inl rfl
          · exact Or.inr (.single (Or.inl heu'))
        · rcases heu with rfl | heu'
          · exact Or.inr hve'
          · exact Or.inr (hve'.tail (Or.inl heu'))
      rcases hv_to_u with rfl | hvu
      · exact .single (Or.inr hsc_uv)
      · exact hvu.tail (Or.inr hsc_uv)
    obtain ⟨⟨_, hco_vv⟩, _⟩ := hterm_path v v hv_to_v hnoV
    obtain ⟨_, _, _, _, _, _, _, _, _, ⟨b, _, hbv⟩⟩ := hsc_uv.2.1
    exact hv.co_irrefl b v (hco_vv b hbv)

theorem ptx_output_atomics_drf_sc [Fintype Ev] [DecidableEq Ev]
    (hv : G.PTXValid) (hacyc : G.BaseCausalityAcyclic)
    (hwdrf : G.ProxyScopedWDRF) (hatom : G.OutputReductionAtomics) :
    ∃ L : List Ev, G.IsSCTrace L :=
  G.ptx_proxy_scoped_wdrf_sc hv hwdrf (G.output_atomics_no_strong_cycle hv hacyc hatom)

/-! ## 5. Push/Pull Last-Write Determinism & Direct Bridges -/

def IsLastWriteBefore (b : ByteAddr) (w r : Ev) : Prop :=
  G.isWrite w ∧ G.touches w b ∧ G.baseCausality w r ∧
    ∀ w', G.isWrite w' → G.touches w' b → G.baseCausality w' r → w' = w ∨ G.baseCausality w' w

def IsFinalWrite (b : ByteAddr) (w : Ev) : Prop :=
  G.isWrite w ∧ G.touches w b ∧
    ∀ w', G.isWrite w' → G.touches w' b → w' = w ∨ G.baseCausality w' w

theorem drf_read_unique_last_write [Fintype Ev] [DecidableEq Ev]
    (hv : G.PTXValid) (hacyc : G.BaseCausalityAcyclic) (hdrf : G.ProxyScopedDRF)
    {r : Ev} {b : ByteAddr} (hr : G.isRead r) (hbr : G.touches r b) :
    ((∀ w, G.isWrite w → G.touches w b → ¬ G.baseCausality w r) ∧
      G.rf b none r ∧ G.valR r b = G.initMem b) ∨
    (∃ w : Ev, G.IsLastWriteBefore b w r ∧ G.rf b (some w) r ∧ G.valR r b = G.valW w b) := by
  let prior : Finset Ev := Finset.univ.filter (fun w => G.isWrite w ∧ G.touches w b ∧ G.baseCausality w r)
  by_cases hemp : prior.Nonempty
  · right
    obtain ⟨w, hw_mem, hw_max⟩ :=
      exists_maximal_of_strictOrder hacyc (fun _ _ _ => G.baseCausality_trans) prior hemp
    obtain ⟨_, hw_is, hbw, hbc_wr⟩ := Finset.mem_filter.mp hw_mem
    have hlast : G.IsLastWriteBefore b w r := by
      refine ⟨hw_is, hbw, hbc_wr, fun w' hw' hbw' hbc' => ?_⟩
      by_cases heq : w' = w
      · exact Or.inl heq
      · right
        have hconf : G.conflicts w' w := ⟨heq, ⟨b, hbw', hbw⟩, Or.inl hw'⟩
        rcases hdrf w' w hconf with hpp | hpp
        · exact hpp.1
        · have hw'_mem : w' ∈ prior := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', hbw', hbc'⟩
          exact False.elim (hw_max w' hw'_mem hpp.1)
    obtain ⟨src, hrf⟩ := hv.rf_total r b hr hbr
    have hsrc_eq : src = some w := by
      cases src with
      | none =>
        have hne : r ≠ w := fun heq => hacyc r (heq ▸ hbc_wr)
        have hfr : G.frRel r w := ⟨b, hr, hw_is, hbr, hbw, hne, Or.inl hrf⟩
        have hbc_rw : G.baseCausality r w := (G.fr_sub_ppBaseCausality hv hdrf hfr).1
        exact False.elim (hacyc w (G.baseCausality_trans hbc_wr hbc_rw))
      | some w₀ =>
        obtain ⟨hw₀, _, hbw₀, _, _, _⟩ := hv.rf_some_wf b w₀ r hrf
        have hbc_w₀r : G.baseCausality w₀ r := (G.rf_sub_ppBaseCausality hv hdrf ⟨b, hrf⟩).1
        rcases hlast.2.2.2 w₀ hw₀ hbw₀ hbc_w₀r with rfl | hbc_w₀w
        · rfl
        · have hne_w₀w : w₀ ≠ w := fun heq => hacyc w (heq ▸ hbc_w₀w)
          have hconf : G.conflicts w₀ w := ⟨hne_w₀w, ⟨b, hbw₀, hbw⟩, Or.inl hw₀⟩
          have hpp_w₀w : G.ppBaseCausality w₀ w := by
            rcases hdrf w₀ w hconf with hpp | hpp
            · exact hpp
            · exact False.elim (hacyc w (G.baseCausality_trans hpp.1 hbc_w₀w))
          have hco : G.co b w₀ w := hv.coherence b w₀ w hw₀ hw_is hbw₀ hbw hpp_w₀w
          have hne_rw : r ≠ w := fun heq => hacyc r (heq ▸ hbc_wr)
          have hfr : G.frRel r w := ⟨b, hr, hw_is, hbr, hbw, hne_rw, Or.inr ⟨w₀, hrf, hco⟩⟩
          have hbc_rw : G.baseCausality r w := (G.fr_sub_ppBaseCausality hv hdrf hfr).1
          exact False.elim (hacyc w (G.baseCausality_trans hbc_wr hbc_rw))
    subst hsrc_eq
    exact ⟨w, hlast, hrf, (hv.rf_some_wf b w r hrf).2.2.2.2.2⟩
  · left
    have hnone_prior : ∀ w, G.isWrite w → G.touches w b → ¬ G.baseCausality w r := by
      intro w hw hbw hbc
      exact hemp ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hbw, hbc⟩⟩
    obtain ⟨src, hrf⟩ := hv.rf_total r b hr hbr
    cases src with
    | none =>
      exact ⟨hnone_prior, hrf, (hv.rf_none_wf b r hrf).2.2⟩
    | some w =>
      obtain ⟨hw, _, hbw, _, _, _⟩ := hv.rf_some_wf b w r hrf
      have hbc_wr : G.baseCausality w r := (G.rf_sub_ppBaseCausality hv hdrf ⟨b, hrf⟩).1
      exact False.elim (hnone_prior w hw hbw hbc_wr)

theorem drf_final_mem_unique_last_write [Fintype Ev] [DecidableEq Ev]
    (hacyc : G.BaseCausalityAcyclic) (hdrf : G.ProxyScopedDRF)
    {L : List Ev} (hsc : G.IsSCTrace L) (b : ByteAddr) :
    ((∀ w, ¬ (G.isWrite w ∧ G.touches w b)) ∧ G.execTrace L b = G.initMem b) ∨
    (∃ w : Ev, G.IsFinalWrite b w ∧ G.execTrace L b = G.valW w b) := by
  let writes : Finset Ev := Finset.univ.filter (fun w => G.isWrite w ∧ G.touches w b)
  by_cases hemp : writes.Nonempty
  · right
    obtain ⟨w, hw_mem, hw_max⟩ :=
      exists_maximal_of_strictOrder hacyc (fun _ _ _ => G.baseCausality_trans) writes hemp
    obtain ⟨_, hw_is, hbw⟩ := Finset.mem_filter.mp hw_mem
    have hfin : G.IsFinalWrite b w := by
      refine ⟨hw_is, hbw, fun w' hw' hbw' => ?_⟩
      by_cases heq : w' = w
      · exact Or.inl heq
      · right
        have hconf : G.conflicts w' w := ⟨heq, ⟨b, hbw', hbw⟩, Or.inl hw'⟩
        rcases hdrf w' w hconf with hpp | hpp
        · exact hpp.1
        · have hw'_mem : w' ∈ writes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', hbw'⟩
          exact False.elim (hw_max w' hw'_mem hpp.1)
    obtain ⟨k, hk, hwk⟩ := exists_index_of_mem (hsc.complete w)
    refine ⟨w, hfin, ?_⟩
    rw [execTrace, ← hwk]
    apply G.execFrom_eq_last_write G.initMem L b hk
    · rw [hwk]; exact ⟨hw_is, hbw⟩
    · intro j hj hkj ⟨hwj, hbj⟩
      have hne : L[j] ≠ w := by
        rw [← hwk]
        exact getElem_ne_of_nodup hsc.nodup hj hk (Nat.ne_of_gt hkj)
      rcases hfin.2.2 L[j] hwj hbj with heq | hbc_jw
      · exact hne heq
      · have hjk : j < k := hsc.respects_baseCausality hj hk (hwk.symm ▸ hbc_jw)
        omega
  · left
    have hno : ∀ w, ¬ (G.isWrite w ∧ G.touches w b) := by
      intro w hw
      exact hemp ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    refine ⟨hno, ?_⟩
    exact G.execFrom_eq_of_no_write G.initMem L b (fun e _ => hno e)

theorem drf_sc_traces_agree [Fintype Ev] [DecidableEq Ev]
    (hacyc : G.BaseCausalityAcyclic) (hdrf : G.ProxyScopedDRF)
    {L₁ L₂ : List Ev} (hsc₁ : G.IsSCTrace L₁) (hsc₂ : G.IsSCTrace L₂) :
    ∀ b : ByteAddr, G.execTrace L₁ b = G.execTrace L₂ b := by
  intro b
  rcases G.drf_final_mem_unique_last_write hacyc hdrf hsc₁ b with ⟨hno, h1⟩ | ⟨w₁, hfin₁, h1⟩
  · rcases G.drf_final_mem_unique_last_write hacyc hdrf hsc₂ b with ⟨_, h2⟩ | ⟨w₂, hfin₂, _⟩
    · rw [h1, h2]
    · exact False.elim (hno w₂ ⟨hfin₂.1, hfin₂.2.1⟩)
  · rcases G.drf_final_mem_unique_last_write hacyc hdrf hsc₂ b with ⟨hno, _⟩ | ⟨w₂, hfin₂, h2⟩
    · exact False.elim (hno w₁ ⟨hfin₁.1, hfin₁.2.1⟩)
    · have hw_eq : w₁ = w₂ := by
        rcases hfin₂.2.2 w₁ hfin₁.1 hfin₁.2.1 with h | h12
        · exact h
        · rcases hfin₁.2.2 w₂ hfin₂.1 hfin₂.2.1 with h | h21
          · exact h.symm
          · exact False.elim (hacyc w₁ (G.baseCausality_trans h12 h21))
      rw [h1, h2, hw_eq]

structure SpoKernelDRFCond : Prop where
  conflicts_ordered : ∀ x y : Ev, G.conflicts x y → G.baseCausality x y ∨ G.baseCausality y x
  generic_to_async_fenced : ∀ W X : Ev,
    G.conflicts W X → G.proxyOf W = some .generic → G.proxyOf X = some .async →
    G.baseCausality W X →
    ∃ f : Ev, G.fenceCovers f W ∧
      ((G.po W f ∧ G.baseCausality f X) ∨ (G.baseCausality W f ∧ G.baseCausality f X))
  async_to_generic_fenced : ∀ W X : Ev,
    G.conflicts W X → G.proxyOf W = some .async → G.proxyOf X = some .generic →
    G.baseCausality W X → G.proxyFenced W X
  async_to_async_same_cta_or_fenced : ∀ W X : Ev,
    G.conflicts W X → G.proxyOf W = some .async → G.proxyOf X = some .async →
    G.baseCausality W X → (G.info W).cta = (G.info X).cta ∨ G.proxyFenced W X

theorem proxyOf_isSome_of_mem {e : Ev} (hm : G.isMem e) :
    G.proxyOf e = some .generic ∨ G.proxyOf e = some .async := by
  unfold isMem EventInfo.isMem EventInfo.isRead EventInfo.isWrite at hm
  unfold proxyOf EventInfo.proxyOf
  cases hk : (G.info e).kind with
  | read _ px _ _ _ => cases px <;> simp
  | write _ px _ _ _ => cases px <;> simp
  | rmw _ px _ _ _ _ => cases px <;> simp
  | sync _ _ => simp [hk] at hm
  | proxyFence _ => simp [hk] at hm
  | other => simp [hk] at hm

theorem spokernel_checks_imply_proxy_scoped_drf (hsk : G.SpoKernelDRFCond) :
    G.ProxyScopedDRF := by
  have hlift : ∀ x y : Ev, G.conflicts x y → G.baseCausality x y → G.ppBaseCausality x y := by
    intro x y hconf hbc
    have hmx : G.isMem x := by
      rcases hconf.2.2 with hwx | _
      · exact Or.inr hwx
      · obtain ⟨b, hbx, _⟩ := hconf.2.1
        unfold touches bytesOf EventInfo.bytesOf at hbx
        unfold isMem EventInfo.isMem EventInfo.isRead EventInfo.isWrite
        cases hk : (G.info x).kind <;> simp [hk] at hbx ⊢
    have hmy : G.isMem y := by
      rcases hconf.2.2 with _ | hwy
      · obtain ⟨b, _, hby⟩ := hconf.2.1
        unfold touches bytesOf EventInfo.bytesOf at hby
        unfold isMem EventInfo.isMem EventInfo.isRead EventInfo.isWrite
        cases hk : (G.info y).kind <;> simp [hk] at hby ⊢
      · exact Or.inr hwy
    refine ⟨hbc, ?_⟩
    rcases G.proxyOf_isSome_of_mem hmx with hpx | hpx <;>
    rcases G.proxyOf_isSome_of_mem hmy with hpy | hpy
    · exact Or.inl ⟨hpx, hpy⟩
    · obtain ⟨f, hcov, (⟨hpo, hfx⟩ | ⟨hxf, hfx⟩)⟩ :=
        hsk.generic_to_async_fenced x y hconf hpx hpy hbc
      · exact Or.inr (Or.inr ⟨f, hcov, G.po_sub_baseCausality hpo, hfx⟩)
      · exact Or.inr (Or.inr ⟨f, hcov, hxf, hfx⟩)
    · exact Or.inr (Or.inr (hsk.async_to_generic_fenced x y hconf hpx hpy hbc))
    · rcases hsk.async_to_async_same_cta_or_fenced x y hconf hpx hpy hbc with hcta | hf
      · exact Or.inr (Or.inl ⟨by rw [hpx, hpy], hcta⟩)
      · exact Or.inr (Or.inr hf)
  intro x y hconf
  rcases hsk.conflicts_ordered x y hconf with hxy | hyx
  · exact Or.inl (hlift x y hconf hxy)
  · have hconf' : G.conflicts y x :=
      ⟨hconf.1.symm, let ⟨b, hbx, hby⟩ := hconf.2.1; ⟨b, hby, hbx⟩, hconf.2.2.symm⟩
    exact Or.inr (hlift y x hconf' hyx)

structure SyncModelEmbed {T : Nat} (M : SyncModel T) (P : SyncPlan T) where
  syncOf   : Ev → SyncEv T
  localPos : Ev → Nat
  maxLocal : Nat
  local_lt : ∀ e, localPos e < maxLocal
  po_embed : ∀ x y, G.po x y →
    (syncOf x = syncOf y ∧ localPos x < localPos y) ∨
    M.HappensBefore P (syncOf x) (syncOf y)
  sw_embed : ∀ x y, G.sw x y → M.HappensBefore P (syncOf x) (syncOf y)

theorem baseCausality_acyclic_of_syncModel {T : Nat} {M : SyncModel T} {P : SyncPlan T}
    (E : G.SyncModelEmbed M P) (hO : M.NoCircularWait P) : G.BaseCausalityAcyclic := by
  obtain ⟨rank, hrank⟩ := hO
  have hts : M.Axioms P (fun e => (rank e : ℤ)) := fun a b hab => by
    show (rank a : ℤ) < rank b
    exact_mod_cast hrank a b hab
  have hhb_lt : ∀ a b, M.HappensBefore P a b → rank a < rank b := by
    intro a b hab
    have := SyncModel.trans_lt hts hab
    omega
  let evRank : Ev → Nat := fun e => E.maxLocal * rank (E.syncOf e) + E.localPos e
  have hstep_lt : ∀ x y, (G.po x y ∨ G.sw x y) → evRank x < evRank y := by
    intro x y h
    have hlocX : E.localPos x < E.maxLocal := E.local_lt x
    have hlocY : E.localPos y < E.maxLocal := E.local_lt y
    rcases h with hpo | hsw
    · rcases E.po_embed x y hpo with ⟨hsym, hloc⟩ | hhb
      · simp only [evRank, hsym]; omega
      · have hr : rank (E.syncOf x) + 1 ≤ rank (E.syncOf y) := hhb_lt _ _ hhb
        have hmul : E.maxLocal * (rank (E.syncOf x) + 1) ≤ E.maxLocal * rank (E.syncOf y) :=
          Nat.mul_le_mul_left E.maxLocal hr
        simp only [evRank]
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    · have hr : rank (E.syncOf x) + 1 ≤ rank (E.syncOf y) := hhb_lt _ _ (E.sw_embed x y hsw)
      have hmul : E.maxLocal * (rank (E.syncOf x) + 1) ≤ E.maxLocal * rank (E.syncOf y) :=
        Nat.mul_le_mul_left E.maxLocal hr
      simp only [evRank]
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  have hbc_lt : ∀ x y, G.baseCausality x y → evRank x < evRank y := by
    intro x y h
    induction h with
    | single hs => exact hstep_lt _ _ hs
    | tail _ hs ih => exact Nat.lt_trans ih (hstep_lt _ _ hs)
  intro e hee
  exact Nat.lt_irrefl (evRank e) (hbc_lt e e hee)

/-- **Master End-to-End PTX DRF-SC & Push/Pull Determinism Theorem**:
Under `PTXValid`, `SyncModelEmbed` + `NoCircularWait`, and `SpoKernelDRFCond`, every valid PTX
weak-memory execution admits an explicit `IsSCTrace`, unique push/pull last-write resolution on
every read byte, and schedule-independent final memory. -/
theorem spokernel_ptx_drf_sc_end_to_end [Fintype Ev] [DecidableEq Ev] {T : Nat}
    {M : SyncModel T} {P : SyncPlan T}
    (hv : G.PTXValid) (E : G.SyncModelEmbed M P)
    (hO : M.NoCircularWait P) (hsk : G.SpoKernelDRFCond) :
    (∃ L : List Ev, G.IsSCTrace L ∧
      ∀ L' : List Ev, G.IsSCTrace L' → ∀ b : ByteAddr, G.execTrace L' b = G.execTrace L b) ∧
    (∀ (r : Ev) (b : ByteAddr), G.isRead r → G.touches r b →
      ((∀ w, G.isWrite w → G.touches w b → ¬ G.baseCausality w r) ∧
        G.rf b none r ∧ G.valR r b = G.initMem b) ∨
      (∃ w : Ev, G.IsLastWriteBefore b w r ∧ G.rf b (some w) r ∧ G.valR r b = G.valW w b)) := by
  have hacyc : G.BaseCausalityAcyclic := G.baseCausality_acyclic_of_syncModel E hO
  have hdrf : G.ProxyScopedDRF := G.spokernel_checks_imply_proxy_scoped_drf hsk
  obtain ⟨L, hsc⟩ := G.ptx_proxy_scoped_drf_sc hv hacyc hdrf
  refine ⟨⟨L, hsc, fun L' hsc' b => G.drf_sc_traces_agree hacyc hdrf hsc' hsc b⟩, ?_⟩
  intro r b hr hbr
  exact G.drf_read_unique_last_write hv hacyc hdrf hr hbr

end PTXGraph

end PtxSem.Symbolic.Reconstruct.DlfDrf
