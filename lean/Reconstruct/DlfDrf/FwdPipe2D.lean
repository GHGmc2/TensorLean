import Reconstruct.DlfDrf.SyncModel

/-!
# Release-Clean 2D Hopper Persistent Pipeline DLF & HB Theory (`Reconstruct.DlfDrf.FwdPipe2D`)

Self-contained `ProofCore` Deadlock-Freedom, Termination, and Happens-Before (`SyncModel.Before`)
theory for the 2D Hopper FlashAttention-3 persistent pipeline (`T : Nat` outer tiles, `N : Nat`
KV blocks per tile, `1 ≤ N`, `T < 2^32`, `N < 2^32`, 384 CTA threads across producer/WG1/WG2 +
dynamic TMA copy threads, 2-stage double-buffered `K`/`V`/`Vt` mbarriers, `Q`/`O` barriers,
ping-pong named barriers `bar 9`/`bar 10`, alternating-need `bar 1`, and `byCommits` WGMMA commits).

Zero `Check`, zero `HB`, zero SMT, zero `sorryAx`, zero `native_decide`. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

open Relation PtxSem.Symbolic.Reconstruct.DlfDrf

namespace PtxSem.Symbolic.Reconstruct.DlfDrf.Fwd2D

/-! ## 1. `SyncModel` Generic Combinators -/

section GenericHelpers

variable {T : Nat} {M : SyncModel T} {P : SyncPlan T}

theorem rt_prog {t : Fin T} {i j : Nat} (hij : i ≤ j) (hj : j < (M.prog t).length) :
    ReflTransGen (M.Edge P) (t, i) (t, j) := by
  induction j with
  | zero => have h0 : i = 0 := Nat.le_zero.1 hij; subst h0; exact .refl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact .refl
    · exact .tail (ih (by omega) (by omega)) (.prog hj)

theorem before_of_rt_prog {x : SyncEv T} {t : Fin T} {i j : Nat}
    (hrt : ReflTransGen (M.Edge P) x (t, i)) (hij : i < j) (hj : j < (M.prog t).length) :
    M.Before P x (t, j) := by
  intro ts hax
  have hle : ∀ y, ReflTransGen (M.Edge P) x y → ts x ≤ ts y := by
    intro y hy
    induction hy with
    | refl => exact le_refl _
    | tail _ hstep ih => exact le_trans ih (le_of_lt (hax _ _ hstep))
  have hlt : ts (t, i) < ts (t, j) :=
    SyncModel.Before.of_prog (M := M) (P := P) hij hj ts hax
  have := hle _ hrt
  omega

theorem before_of_edge_rt {x y z : SyncEv T}
    (he : M.Edge P x y) (hrt : ReflTransGen (M.Edge P) y z) :
    M.Before P x z := by
  intro ts hax
  have hle : ∀ u, ReflTransGen (M.Edge P) y u → ts y ≤ ts u := by
    intro u hu
    induction hu with
    | refl => exact le_refl _
    | tail _ hstep ih => exact le_trans ih (le_of_lt (hax _ _ hstep))
  exact lt_of_lt_of_le (hax _ _ he) (hle z hrt)

end GenericHelpers

def contribAmt (o : Nat) (J : ℤ) (a : SyncAct) (n : ℤ) : Nat :=
  match a with
  | .contrib o' amt => if o' = o ∧ n = J then amt else 0
  | _ => 0

def contribSumList (o : Nat) (J : ℤ) (xs : List (SyncAct × ℤ)) : Nat :=
  (xs.map fun x => contribAmt o J x.1 x.2).sum

theorem contribSumList_append (o : Nat) (J : ℤ) (xs ys : List (SyncAct × ℤ)) :
    contribSumList o J (xs ++ ys) = contribSumList o J xs + contribSumList o J ys := by
  simp [contribSumList, List.map_append, List.sum_append]

theorem contribSumList_flatMap {α : Type} (o : Nat) (J : ℤ) (l : List α)
    (f : α → List (SyncAct × ℤ)) :
    contribSumList o J (l.flatMap f) = (l.map fun x => contribSumList o J (f x)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, contribSumList_append, ih]

theorem sum_range_contribAmt {xs : List (SyncAct × ℤ)} (o : Nat) (J : ℤ) :
    ∑ i ∈ Finset.range xs.length,
      (match xs[i]? with | some (a, n) => contribAmt o J a n | none => 0) =
    contribSumList o J xs := by
  induction xs with
  | nil => simp [contribSumList]
  | cons x tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', contribSumList, List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [ih]; unfold contribSumList; omega

theorem events_contrib_sum_eq {ths : Array (List (SyncAct × ℤ))}
    {M : SyncModel ths.size} {P : SyncPlan ths.size}
    (hprog : ∀ t : Fin ths.size, M.prog t = (ths[t.1]'t.2).map (·.1))
    (hnum : ∀ (t : Fin ths.size) (i : Nat) (hi : i < (ths[t.1]'t.2).length),
      P.num (t, i) = ((ths[t.1]'t.2)[i]'hi).2)
    (o : Nat) (J : ℤ) :
    ∑ e ∈ M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = J), M.amount e =
    (ths.toList.map (contribSumList o J)).sum := by
  rw [Finset.sum_filter]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ths.size)))
      (fun t : Fin ths.size => (Finset.range (M.prog t).length).image fun i => (t, i)) := by
    intro t₁ _ t₂ _ hne
    simp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image] at he₁ he₂
    obtain ⟨i₁, _, rfl⟩ := he₁; obtain ⟨i₂, _, heq⟩ := he₂
    exact hne (congrArg Prod.fst heq).symm
  unfold SyncModel.events
  rw [Finset.sum_biUnion hdisj]
  have hperT : ∀ t : Fin ths.size,
      ∑ e ∈ (Finset.range (M.prog t).length).image (fun i => (t, i)),
        (if M.contribObj? e = some o ∧ P.num e = J then M.amount e else 0) =
      contribSumList o J (ths[t.1]'t.2) := by
    intro t
    rw [Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
    have hlen : (M.prog t).length = (ths[t.1]'t.2).length := by rw [hprog t, List.length_map]
    rw [hlen, ← sum_range_contribAmt o J]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < (ths[t.1]'t.2).length := Finset.mem_range.1 hi
    have hget : (ths[t.1]'t.2)[i]? = some (ths[t.1]'t.2)[i] := List.getElem?_eq_getElem hilt
    have hact : M.act t i = some ((ths[t.1]'t.2)[i]).1 := by simp [SyncModel.act, hprog t, hilt]
    have hni : P.num (t, i) = ((ths[t.1]'t.2)[i]).2 := hnum t i hilt
    rw [hget]
    cases ha : ((ths[t.1]'t.2)[i]).1 with
    | contrib o' amt =>
      simp only [SyncModel.contribObj?, SyncModel.actAt, SyncModel.amount, hact, ha, hni, contribAmt,
        Option.some.injEq]
    | waitParity _ _ =>
      simp only [SyncModel.contribObj?, SyncModel.actAt, hact, ha, reduceCtorEq, false_and,
        ite_false, contribAmt]
    | waitRound _ =>
      simp only [SyncModel.contribObj?, SyncModel.actAt, hact, ha, reduceCtorEq, false_and,
        ite_false, contribAmt]
  simp_rw [hperT]
  trans (List.ofFn fun t : Fin ths.size => contribSumList o J (ths[t.1]'t.2)).sum
  · rw [List.sum_ofFn]
  · congr 1
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList]

theorem noCircularWait_of_ranked {thsR : Array (List (SyncAct × ℤ × Nat))}
    {M : SyncModel thsR.size} {P : SyncPlan thsR.size}
    (hprog : ∀ t : Fin thsR.size, M.prog t = (thsR[t.1]'t.2).map (·.1))
    (hnum : ∀ (t : Fin thsR.size) (i : Nat) (hi : i < (thsR[t.1]'t.2).length),
      P.num (t, i) = ((thsR[t.1]'t.2)[i]'hi).2.1)
    (sep : Nat → ℤ → Nat)
    (hmono : ∀ t : Fin thsR.size, ((thsR[t.1]'t.2).map (·.2.2)).Pairwise (· < ·))
    (hsep : ∀ t : Fin thsR.size, ∀ x ∈ (thsR[t.1]'t.2),
      match x.1 with
      | .contrib o _ => x.2.2 < sep o x.2.1
      | .waitParity o _ => sep o x.2.1 ≤ x.2.2
      | .waitRound o => sep o x.2.1 ≤ x.2.2) :
    M.NoCircularWait P := by
  refine ⟨fun e => (((thsR[e.1.1]'e.1.2)[e.2]?).map (·.2.2)).getD 0, ?_⟩
  intro a b hab
  cases hab with
  | @prog t i hi =>
    have hlt : i + 1 < (thsR[t.1]'t.2).length := by simpa [hprog t] using hi
    have hlt0 : i < (thsR[t.1]'t.2).length := by omega
    simp only [List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    have hp := List.pairwise_iff_getElem.1 (hmono t) i (i + 1) (by simpa using hlt0) (by simpa using hlt) (by omega)
    simpa using hp
  | @phase a b o ha hb hne =>
    have hltA : a.2 < (thsR[a.1.1]'a.1.2).length := by
      rcases SyncModel.contribObj?_eq.1 ha with ⟨amt, h⟩
      have h1 := SyncModel.act_lt (M := M) (by simpa [SyncModel.actAt] using h)
      rw [hprog a.1, List.length_map] at h1; exact h1
    have hltB : b.2 < (thsR[b.1.1]'b.1.2).length := by
      rcases SyncModel.waitObj?_eq.1 hb with ⟨p, h⟩ | h
      · have h1 := SyncModel.act_lt (M := M) (by simpa [SyncModel.actAt] using h)
        rw [hprog b.1, List.length_map] at h1; exact h1
      · have h1 := SyncModel.act_lt (M := M) (by simpa [SyncModel.actAt] using h)
        rw [hprog b.1, List.length_map] at h1; exact h1
    simp only [List.getElem?_eq_getElem hltA, List.getElem?_eq_getElem hltB, Option.map_some, Option.getD_some]
    have hA := hsep a.1 ((thsR[a.1.1]'a.1.2)[a.2]'hltA) (List.getElem_mem hltA)
    have hB := hsep b.1 ((thsR[b.1.1]'b.1.2)[b.2]'hltB) (List.getElem_mem hltB)
    have hna : P.num a = ((thsR[a.1.1]'a.1.2)[a.2]'hltA).2.1 := hnum a.1 a.2 hltA
    have hnb : P.num b = ((thsR[b.1.1]'b.1.2)[b.2]'hltB).2.1 := hnum b.1 b.2 hltB
    have hactA : M.act a.1 a.2 = some ((thsR[a.1.1]'a.1.2)[a.2]'hltA).1 := by
      simp [SyncModel.act, hprog a.1, hltA]
    have hactB : M.act b.1 b.2 = some ((thsR[b.1.1]'b.1.2)[b.2]'hltB).1 := by
      simp [SyncModel.act, hprog b.1, hltB]
    rcases SyncModel.contribObj?_eq.1 ha with ⟨amt, hca⟩
    simp only [SyncModel.actAt] at hca
    rw [hactA] at hca; injection hca with hca'
    rw [hca'] at hA
    rcases SyncModel.waitObj?_eq.1 hb with ⟨p, hwb⟩ | hwb
    · simp only [SyncModel.actAt] at hwb
      rw [hactB] at hwb; injection hwb with hwb'
      rw [hwb'] at hB
      rw [hna, hnb] at hne; rw [hne] at hA; exact Nat.lt_of_lt_of_le hA hB
    · simp only [SyncModel.actAt] at hwb
      rw [hactB] at hwb; injection hwb with hwb'
      rw [hwb'] at hB
      rw [hna, hnb] at hne; rw [hne] at hA; exact Nat.lt_of_lt_of_le hA hB

/-! ## 2. Arithmetic & List Counting Helpers -/

theorem pairwise_append_bound {l₁ l₂ : List Nat} {hi : Nat}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hb₁ : ∀ x ∈ l₁, x ≤ hi) (hb₂ : ∀ y ∈ l₂, hi < y) :
    (l₁ ++ l₂).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  exact ⟨h₁, h₂, fun a ha b hb => Nat.lt_of_le_of_lt (hb₁ a ha) (hb₂ b hb)⟩

theorem pairwise_flatMap_range {n : Nat} {f : Nat → List Nat} {lo hi : Nat → Nat}
    (hstep : ∀ k < n, (f k).Pairwise (· < ·) ∧ (∀ x ∈ f k, lo k ≤ x ∧ x ≤ hi k))
    (hgap : ∀ k₁ k₂, k₁ < k₂ → k₂ < n → hi k₁ < lo k₂) :
    ((List.range n).flatMap f).Pairwise (· < ·) := by
  have hgo : ∀ m ≤ n, ((List.range m).flatMap f).Pairwise (· < ·) ∧
      ∀ x ∈ (List.range m).flatMap f, ∃ k < m, x ≤ hi k := by
    intro m
    induction m with
    | zero => intro _; exact ⟨List.Pairwise.nil, by simp⟩
    | succ m ih =>
      intro hle
      obtain ⟨hp, hbd⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      obtain ⟨hpm, hbm⟩ := hstep m (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hp, hpm, fun a ha b hb => ?_⟩
        obtain ⟨k, hk, hak⟩ := hbd a ha
        exact Nat.lt_of_le_of_lt hak (Nat.lt_of_lt_of_le (hgap k m hk (by omega)) (hbm b hb).1)
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨k, hk, hxk⟩ := hbd x hx; exact ⟨k, by omega, hxk⟩
        · exact ⟨m, by omega, (hbm x hx).2⟩
  exact (hgo n (le_refl n)).1

theorem pairwise_shift (base : Nat) {offs : List Nat} (h : offs.Pairwise (· < ·)) :
    (offs.map (base + ·)).Pairwise (· < ·) :=
  List.pairwise_map.2 (h.imp fun hab => by omega)

theorem sum_map_range_eq_single {n k₀ c : Nat} :
    ((List.range n).map fun k => if k = k₀ then c else 0).sum = if k₀ < n then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    by_cases h1 : k₀ < n
    · have h2 : n ≠ k₀ := by omega
      have h3 : k₀ < n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : n = k₀
      · subst h2; simp
      · have h3 : ¬ (k₀ < n + 1) := by omega
        simp [h1, h2, h3]

theorem sum_map_range_const {n c : Nat} :
    ((List.range n).map fun _ => c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    ring

theorem sum_map_range_add {n : Nat} (f g : Nat → Nat) :
    ((List.range n).map fun k => f k + g k).sum =
    ((List.range n).map f).sum + ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.sum_append,
        List.map_singleton, List.map_singleton, List.map_singleton,
        List.sum_singleton, List.sum_singleton, List.sum_singleton, ih]
    omega

theorem sum_map_range_zero {n : Nat} :
    ((List.range n).map fun _ => (0 : Nat)).sum = 0 := by simp

theorem sum_2d_exact {T N b₀ c : Nat} (hN : 1 ≤ N) :
    ((List.range T).map fun k =>
      ((List.range N).map fun m => if k * N + m = b₀ then c else 0).sum).sum =
    if b₀ < T * N then c else 0 := by
  have hinner : ∀ k, ((List.range N).map fun m => if k * N + m = b₀ then c else 0).sum =
      if k = b₀ / N then c else 0 := by
    intro k
    by_cases hk : k = b₀ / N
    · subst hk
      have heq : ∀ m, (b₀ / N * N + m = b₀) ↔ m = b₀ % N := fun m => by
        have hdm := Nat.div_add_mod b₀ N
        rw [Nat.mul_comm] at hdm; omega
      simp_rw [heq]
      rw [sum_map_range_eq_single]
      have hmod : b₀ % N < N := Nat.mod_lt b₀ (by omega)
      simp [hmod]
    · have hne : ∀ m ∈ List.range N, k * N + m ≠ b₀ := by
        intro m hm
        rw [List.mem_range] at hm
        intro h
        have hdiv : (k * N + m) / N = k := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm]; omega
        rw [h] at hdiv; exact hk hdiv.symm
      rw [List.map_congr_left (g := fun _ => 0) (fun m hm => by simp [hne m hm]), sum_map_range_zero]
      simp [hk]
  simp_rw [hinner]
  rw [sum_map_range_eq_single]
  have hiff : b₀ / N < T ↔ b₀ < T * N := Nat.div_lt_iff_lt_mul (by omega)
  simp [hiff]

theorem sum_2d_stage {T N s J c : Nat} (hN : 1 ≤ N) (hs : s < 2) :
    ((List.range T).map fun k =>
      ((List.range N).map fun m =>
        if (k * N + m) % 2 = s ∧ (k * N + m) / 2 = J then c else 0).sum).sum =
    if 2 * J + s < T * N then c else 0 := by
  have hcond : ∀ k m, ((k * N + m) % 2 = s ∧ (k * N + m) / 2 = J) ↔ k * N + m = 2 * J + s := by
    intro k m; omega
  simp_rw [hcond]
  exact sum_2d_exact hN

/-! ## 3. Constant-Length `flatMap` Indexing & 384-Thread Role Summation -/

theorem flatMap_length_const {α β : Type} {l : List α} {L : Nat} {f : α → List β}
    (hlen : ∀ x ∈ l, (f x).length = L) : (l.flatMap f).length = l.length * L := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hlen a (by simp), ih (fun x hx => hlen x (by simp [hx]))]
    ring

theorem getElem?_flatMap_const {α : Type} {n L : Nat} {f : Nat → List α}
    (hlen : ∀ k < n, (f k).length = L) {k j : Nat} (hk : k < n) (hj : j < L) :
    ((List.range n).flatMap f)[k * L + j]? = (f k)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpref : ((List.range n).flatMap f).length = n * L := by
      rw [flatMap_length_const (L := L) (fun x hx => hlen x (by rw [List.mem_range] at hx; omega))]
      simp
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · have hidx : k * L + j < ((List.range n).flatMap f).length := by
        rw [hpref]
        have : (k + 1) * L ≤ n * L := Nat.mul_le_mul_right L (by omega)
        nlinarith
      rw [List.getElem?_append_left hidx]
      exact ih (fun x hx => hlen x (by omega)) hlt
    · have hge : ((List.range k).flatMap f).length ≤ k * L + j := by rw [hpref]; omega
      rw [List.getElem?_append_right hge, hpref, Nat.add_sub_cancel_left]

theorem sum_range_384_roles (f : Nat → Nat)
    (v0 vW0 vR v1L v1F v2L v2M v2S v2W : Nat)
    (h0  : f 0 = v0)
    (hW0 : ∀ t, 1 ≤ t → t < 32 → f t = vW0)
    (hR  : ∀ t, 32 ≤ t → t < 128 → f t = vR)
    (h1L : f 128 = v1L)
    (h1F : ∀ t, 129 ≤ t → t < 256 → f t = v1F)
    (h2L : f 256 = v2L)
    (h2M : ∀ t, 257 ≤ t → t < 352 → f t = v2M)
    (h2S : f 352 = v2S)
    (h2W : ∀ t, 353 ≤ t → t < 384 → f t = v2W) :
    ((List.range 384).map f).sum =
      v0 + 31 * vW0 + 96 * vR + v1L + 127 * v1F + v2L + 95 * v2M + v2S + 31 * v2W := by
  have hseg : ∀ a d c : Nat, (∀ t, a ≤ t → t < a + d → f t = c) →
      ((List.range' a d).map f).sum = d * c := by
    intro a d c hc
    induction d generalizing a with
    | zero => simp
    | succ d ih =>
      rw [List.range'_succ, List.map_cons, List.sum_cons, hc a (by omega) (by omega),
          ih (a + 1) (fun t ht1 ht2 => hc t (by omega) (by omega))]
      ring
  have hcat : ∀ a b c, List.range' a b ++ List.range' (a + b) c = List.range' a (b + c) := by
    intro a b c
    simpa [Nat.mul_one] using (List.range'_append (s := a) (m := b) (n := c) (step := 1)).symm
  have hsplit : List.range 384 =
      List.range' 0 1 ++ List.range' 1 31 ++ List.range' 32 96 ++ List.range' 128 1 ++
      List.range' 129 127 ++ List.range' 256 1 ++ List.range' 257 95 ++
      List.range' 352 1 ++ List.range' 353 31 := by
    rw [List.range_eq_range']
    rw [hcat 0 1 31, hcat 0 32 96, hcat 0 128 1, hcat 0 129 127,
        hcat 0 256 1, hcat 0 257 95, hcat 0 352 1, hcat 0 353 31]
  rw [hsplit]
  simp only [List.map_append, List.sum_append]
  rw [hseg 0 1 v0 (fun t h1 h2 => by rw [show t = 0 by omega]; exact h0)]
  rw [hseg 1 31 vW0 (fun t h1 h2 => hW0 t h1 (by omega))]
  rw [hseg 32 96 vR (fun t h1 h2 => hR t h1 (by omega))]
  rw [hseg 128 1 v1L (fun t h1 h2 => by rw [show t = 128 by omega]; exact h1L)]
  rw [hseg 129 127 v1F (fun t h1 h2 => h1F t h1 (by omega))]
  rw [hseg 256 1 v2L (fun t h1 h2 => by rw [show t = 256 by omega]; exact h2L)]
  rw [hseg 257 95 v2M (fun t h1 h2 => h2M t h1 (by omega))]
  rw [hseg 352 1 v2S (fun t h1 h2 => by rw [show t = 352 by omega]; exact h2S)]
  rw [hseg 353 31 v2W (fun t h1 h2 => h2W t h1 (by omega))]
  omega

/-! ## 4. Concrete `Fwd2D` Object IDs, Ranked Thread Programs, `SyncModel`, `SyncPlan` -/

abbrev oBar0    : Nat := 5 * 0 + 1
abbrev oBar1    : Nat := 5 * 1 + 1
abbrev oBar2    : Nat := 5 * 2 + 1
abbrev oBar8    : Nat := 5 * 8 + 1
abbrev oBar9    : Nat := 5 * 9 + 1
abbrev oBar10   : Nat := 5 * 10 + 1
abbrev oQFull   : Nat := 5 * 190464
abbrev oBarO    : Nat := 5 * 190496
abbrev oKFull (s : Nat)   : Nat := 5 * (190512 + 8 * s)
abbrev oKEmpty (s : Nat)  : Nat := 5 * (190528 + 8 * s)
abbrev oVtFull (s : Nat)  : Nat := 5 * (190544 + 8 * s)
abbrev oVtEmpty (s : Nat) : Nat := 5 * (190560 + 8 * s)
abbrev oVFull (s : Nat)   : Nat := 5 * (190576 + 8 * s)
abbrev oVEmpty (s : Nat)  : Nat := 5 * (190592 + 8 * s)
abbrev oCopy (slot : Nat) : Nat := 5 * (2 * slot) + 2
abbrev oWg (w idx : Nat)  : Nat := 5 * Nat.pair w idx + 3

abbrev slotV0 (k : Nat) : Nat := 3099 * 1024 + 67108864 * k
abbrev slotK0 (k : Nat) : Nat := 3111 * 1024 + 67108864 * k
abbrev slotQ  (k : Nat) : Nat := 3131 * 1024 + 67108864 * k
abbrev slotV1 (k m : Nat) : Nat := 3188 * 1024 + 67108864 * m + (67108864 * 4294967296) * k
abbrev slotK1 (k m : Nat) : Nat := 3200 * 1024 + 67108864 * m + (67108864 * 4294967296) * k

abbrev stagePhases (B s : Nat) : Nat := (B + 1 - s) / 2
abbrev R (b : Nat) : Nat := 1000 * b + 1000
abbrev parNat (z : ℤ) : Nat := (z % 2).toNat
abbrev RAct := SyncAct × ℤ × Nat

def actWaitP (o : Nat) (n : ℤ) (rk : Nat) : RAct := (.waitParity o (parNat n), n, rk)
def actContrib (o amt : Nat) (n : ℤ) (rk : Nat) : RAct := (.contrib o amt, n, rk)
def actBarSync (o : Nat) (n : ℤ) (rkC rkW : Nat) : List RAct :=
  [(.contrib o 1, n, rkC), (.waitRound o, n, rkW)]

def prod0Tile (N k : Nat) : List RAct :=
  let b0 := k * N; let s0 := b0 % 2; let r0 : ℤ := (b0 / 2 : Nat)
  let head : List RAct :=
    [ actWaitP (oVEmpty s0) (r0 - 1) (R b0 + 10)
    , actContrib (oVFull s0) 1 r0 (R b0 + 20)
    , actContrib (oCopy (slotV0 k)) 1 0 (R b0 + 25)
    , actWaitP (oKEmpty s0) (r0 - 1) (R b0 + 40)
    , actContrib (oKFull s0) 1 r0 (R b0 + 50)
    , actContrib (oCopy (slotK0 k)) 1 0 (R b0 + 55) ]
    ++ actBarSync oBar8 (k : ℤ) (R b0 + 70) (R b0 + 80)
    ++ [ actContrib oQFull 1 (k : ℤ) (R b0 + 90)
       , actContrib (oCopy (slotQ k)) 1 0 (R b0 + 95)
       , actWaitP oBarO ((k : ℤ) - 1) (R b0 + 120) ]
  let inner : List RAct :=
    (List.range (N - 1)).flatMap fun m =>
      let b := b0 + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
      let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
      [ actWaitP (oVEmpty sn) (rn - 1) (R b + 150)
      , actContrib (oVFull sn) 1 rn (R b + 160)
      , actContrib (oCopy (slotV1 k m)) 1 0 (R b + 165)
      , actWaitP (oKEmpty sn) (rn - 1) (R b + 180)
      , actContrib (oKFull sn) 1 rn (R b + 190)
      , actContrib (oCopy (slotK1 k m)) 1 0 (R b + 195)
      , actWaitP (oVFull sb) rb (R b + 300)
      , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
      , actContrib (oVtFull sb) 1 rb (R b + 450) ]
      ++ actBarSync oBar2 (b : ℤ) (R b + 460) (R b + 470)
      ++ [ actContrib (oVEmpty sb) 1 rb (R b + 490) ]
  let bL := b0 + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
  let tail : List RAct :=
    [ actWaitP (oVFull sL) rL (R bL + 300)
    , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
    , actContrib (oVtFull sL) 1 rL (R bL + 450) ]
    ++ actBarSync oBar2 (bL : ℤ) (R bL + 460) (R bL + 470)
    ++ [ actContrib (oVEmpty sL) 1 rL (R bL + 490) ]
  head ++ inner ++ tail

def prod0Prog (T N : Nat) : List RAct :=
  let B := T * N; let sEnd := B % 2; let sOth := 1 - sEnd
  let rEnd : ℤ := (B / 2 : Nat) - 1; let rOth : ℤ := ((B + 1) / 2 : Nat) - 1
  actBarSync oBar0 0 10 20
  ++ (List.range T).flatMap (prod0Tile N)
  ++ [ actWaitP oBarO ((T : ℤ) - 1) (R B + 510)
     , actWaitP (oKEmpty sEnd) rEnd (R B + 520)
     , actWaitP (oKEmpty sOth) rOth (R B + 530)
     , actWaitP (oVtEmpty sEnd) rEnd (R B + 540)
     , actWaitP (oVtEmpty sOth) rOth (R B + 550)
     , actWaitP (oVEmpty sEnd) rEnd (R B + 560)
     , actWaitP (oVEmpty sOth) rOth (R B + 570) ]

def prodW0Tile (N k : Nat) : List RAct :=
  let b0 := k * N
  let head := actBarSync oBar8 (k : ℤ) (R b0 + 70) (R b0 + 80)
    ++ [ actWaitP oBarO ((k : ℤ) - 1) (R b0 + 120) ]
  let inner := (List.range (N - 1)).flatMap fun m =>
    let b := b0 + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
    [ actWaitP (oVFull sb) rb (R b + 300)
    , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
    , actContrib (oVtFull sb) 1 rb (R b + 450) ]
    ++ actBarSync oBar2 (b : ℤ) (R b + 460) (R b + 470)
  let bL := b0 + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
  let tail :=
    [ actWaitP (oVFull sL) rL (R bL + 300)
    , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
    , actContrib (oVtFull sL) 1 rL (R bL + 450) ]
    ++ actBarSync oBar2 (bL : ℤ) (R bL + 460) (R bL + 470)
  head ++ inner ++ tail

def prodW0Prog (T N : Nat) : List RAct :=
  actBarSync oBar0 0 10 20 ++ (List.range T).flatMap (prodW0Tile N)
  ++ [ actWaitP oBarO ((T : ℤ) - 1) (R (T * N) + 510) ]

def prodRestTile (N k : Nat) : List RAct :=
  let b0 := k * N
  let head := [ actWaitP oBarO ((k : ℤ) - 1) (R b0 + 120) ]
  let inner := (List.range (N - 1)).flatMap fun m =>
    let b := b0 + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
    [ actWaitP (oVFull sb) rb (R b + 300)
    , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
    , actContrib (oVtFull sb) 1 rb (R b + 450) ]
    ++ actBarSync oBar2 (b : ℤ) (R b + 460) (R b + 470)
  let bL := b0 + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
  let tail :=
    [ actWaitP (oVFull sL) rL (R bL + 300)
    , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
    , actContrib (oVtFull sL) 1 rL (R bL + 450) ]
    ++ actBarSync oBar2 (bL : ℤ) (R bL + 460) (R bL + 470)
  head ++ inner ++ tail

def prodRestProg (T N : Nat) : List RAct :=
  actBarSync oBar0 0 10 20 ++ (List.range T).flatMap (prodRestTile N)
  ++ [ actWaitP oBarO ((T : ℤ) - 1) (R (T * N) + 510) ]

def wg1Tile (isLeader : Bool) (N k : Nat) : List RAct :=
  let b0 := k * N; let s0 := b0 % 2; let r0 : ℤ := (b0 / 2 : Nat)
  let head :=
    [ actWaitP oQFull (k : ℤ) (R b0 + 510)
    , actWaitP (oKFull s0) r0 (R b0 + 520)
    , actContrib (oWg 1 (2 * b0)) 1 0 (R b0 + 535)
    , actWaitP (oWg 1 (2 * b0)) 0 (R b0 + 545) ]
    ++ (if isLeader then [ actContrib (oKEmpty s0) 1 r0 (R b0 + 570) ] else [])
  let inner := (List.range (N - 1)).flatMap fun m =>
    let b := b0 + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
    let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
    let rBar : ℤ := (k * (N - 1) + m : Nat)
    [ actWaitP (oKFull sn) rn (R b + 610) ]
    ++ actBarSync oBar9 rBar (R b + 620) (R b + 630)
    ++ [ actContrib (oWg 1 (2 * b + 1)) 1 0 (R b + 645)
       , actWaitP (oVtFull sb) rb (R b + 670)
       , actContrib (oWg 1 (2 * b + 2)) 1 0 (R b + 690)
       , actContrib oBar10 1 rBar (R b + 720)
       , actWaitP (oWg 1 (2 * b + 1)) 0 (R b + 730) ]
    ++ (if isLeader then [ actContrib (oKEmpty sn) 1 rn (R b + 740) ] else [])
    ++ [ actWaitP (oWg 1 (2 * b + 2)) 0 (R b + 750)
       , actContrib (oVtEmpty sb) 1 rb (R b + 760) ]
  let bL := b0 + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
  let tail :=
    [ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
    , actWaitP (oVtFull sL) rL (R bL + 620)
    , actContrib (oWg 1 (2 * bL + 1)) 1 0 (R bL + 650)
    , actWaitP (oWg 1 (2 * bL + 1)) 0 (R bL + 700)
    , actContrib (oVtEmpty sL) 1 rL (R bL + 720) ]
    ++ actBarSync oBar1 ((2 * k : Nat) : ℤ) (R bL + 750) (R bL + 760)
    ++ [ actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ]
  head ++ inner ++ tail

def wg1Prog (isLeader : Bool) (T N : Nat) : List RAct :=
  actBarSync oBar0 0 10 20 ++ [ actContrib oBar8 1 0 30, actContrib oBar9 1 0 40 ]
  ++ (List.range T).flatMap (wg1Tile isLeader N)

def wg2Tile (isLeader isLastWarp isTmaStore : Bool) (N k : Nat) : List RAct :=
  let b0 := k * N; let s0 := b0 % 2; let r0 : ℤ := (b0 / 2 : Nat)
  let head :=
    [ actWaitP oQFull (k : ℤ) (R b0 + 510)
    , actWaitP (oKFull s0) r0 (R b0 + 520)
    , actContrib (oWg 2 (2 * b0)) 1 0 (R b0 + 535)
    , actWaitP (oWg 2 (2 * b0)) 0 (R b0 + 545) ]
    ++ (if isLeader then [ actContrib (oKEmpty s0) 1 r0 (R b0 + 570) ] else [])
  let inner := (List.range (N - 1)).flatMap fun m =>
    let b := b0 + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
    let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
    let rBar : ℤ := (k * (N - 1) + m : Nat)
    actBarSync oBar10 rBar (R b + 725) (R b + 735)
    ++ [ actContrib (oWg 2 (2 * b + 1)) 1 0 (R b + 745)
       , actContrib (oWg 2 (2 * b + 2)) 1 0 (R b + 780)
       , actContrib oBar9 1 (rBar + 1) (R b + 810)
       , actWaitP (oWg 2 (2 * b + 1)) 0 (R b + 820) ]
    ++ (if isLeader then [ actContrib (oKEmpty sn) 1 rn (R b + 830) ] else [])
    ++ [ actWaitP (oWg 2 (2 * b + 2)) 0 (R b + 840)
       , actContrib (oVtEmpty sb) 1 rb (R b + 850) ]
  let bL := b0 + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
  let tail :=
    [ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
    , actWaitP (oVtFull sL) rL (R bL + 620)
    , actContrib (oWg 2 (2 * bL + 1)) 1 0 (R bL + 650)
    , actWaitP (oWg 2 (2 * bL + 1)) 0 (R bL + 700)
    , actContrib (oVtEmpty sL) 1 rL (R bL + 720) ]
    ++ actBarSync oBar1 ((2 * k : Nat) : ℤ) (R bL + 750) (R bL + 760)
    ++ [ actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ]
    ++ (if isLastWarp then actBarSync oBar1 ((2 * k + 1 : Nat) : ℤ) (R bL + 790) (R bL + 810) else [])
    ++ (if isTmaStore then [ actContrib oBarO 1 (k : ℤ) (R bL + 830) ] else [])
  head ++ inner ++ tail

def wg2Prog (isLeader isLastWarp isTmaStore : Bool) (T N : Nat) : List RAct :=
  actBarSync oBar0 0 10 20 ++ [ actContrib oBar8 1 0 30 ]
  ++ (List.range T).flatMap (wg2Tile isLeader isLastWarp isTmaStore N)

def copyThreadsTile (N k : Nat) : List (List RAct) :=
  let b0 := k * N; let s0 := b0 % 2; let r0 : ℤ := (b0 / 2 : Nat)
  [ [ actWaitP (oCopy (slotV0 k)) 0 (R b0 + 30), actContrib (oVFull s0) 28672 r0 (R b0 + 35) ]
  , [ actWaitP (oCopy (slotK0 k)) 0 (R b0 + 60), actContrib (oKFull s0) 28672 r0 (R b0 + 65) ]
  , [ actWaitP (oCopy (slotQ k)) 0 (R b0 + 100), actContrib oQFull 16384 (k : ℤ) (R b0 + 105) ] ]
  ++ (List.range (N - 1)).flatMap fun m =>
    let b := b0 + m; let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
    [ [ actWaitP (oCopy (slotV1 k m)) 0 (R b + 170), actContrib (oVFull sn) 28672 rn (R b + 175) ]
    , [ actWaitP (oCopy (slotK1 k m)) 0 (R b + 200), actContrib (oKFull sn) 28672 rn (R b + 205) ] ]

def ctaThreadProg (T N t : Nat) : List RAct :=
  if t == 0 then prod0Prog T N
  else if t < 32 then prodW0Prog T N
  else if t < 128 then prodRestProg T N
  else if t == 128 then wg1Prog true T N
  else if t < 256 then wg1Prog false T N
  else if t == 256 then wg2Prog true false false T N
  else if t < 352 then wg2Prog false false false T N
  else if t == 352 then wg2Prog false true true T N
  else wg2Prog false true false T N

def allThreadsR (T N : Nat) : Array (List RAct) :=
  ((List.range 384).map (ctaThreadProg T N) ++ (List.range T).flatMap (copyThreadsTile N)).toArray

def fwd2DNeed (o J : Nat) : Nat :=
  if o == oBar0 then 384
  else if o == oBar1 then if J % 2 == 0 then 256 else 288
  else if o == oBar2 then 128
  else if o == oBar8 then 288
  else if o == oBar9 then 256
  else if o == oBar10 then 256
  else if o == oQFull then 16385
  else if o == oBarO then 1
  else if o == oKFull 0 || o == oKFull 1 then 28673
  else if o == oKEmpty 0 || o == oKEmpty 1 then 2
  else if o == oVtFull 0 || o == oVtFull 1 then 128
  else if o == oVtEmpty 0 || o == oVtEmpty 1 then 256
  else if o == oVFull 0 || o == oVFull 1 then 28673
  else if o == oVEmpty 0 || o == oVEmpty 1 then 1
  else if o % 5 == 3 then 128
  else 1

noncomputable def fwd2DPhases (T N o : Nat) : Nat :=
  let B := T * N
  if o == oBar0 then 1
  else if o == oBar1 then 2 * T
  else if o == oBar2 then B
  else if o == oBar8 then T
  else if o == oBar9 then T * (N - 1)
  else if o == oBar10 then T * (N - 1)
  else if o == oQFull then T
  else if o == oBarO then T
  else if o == oKFull 0 || o == oKEmpty 0 || o == oVtFull 0 || o == oVtEmpty 0 || o == oVFull 0 || o == oVEmpty 0 then
    stagePhases B 0
  else if o == oKFull 1 || o == oKEmpty 1 || o == oVtFull 1 || o == oVtEmpty 1 || o == oVFull 1 || o == oVEmpty 1 then
    stagePhases B 1
  else if o % 5 == 2 then
    if (∃ k < T, o = oCopy (slotV0 k) ∨ o = oCopy (slotK0 k) ∨ o = oCopy (slotQ k)) ∨
       (∃ k < T, ∃ m < N - 1, o = oCopy (slotV1 k m) ∨ o = oCopy (slotK1 k m)) then 1 else 0
  else if o % 5 == 3 then
    if (∃ idx < 2 * B, o = oWg 1 idx ∨ o = oWg 2 idx) then 1 else 0
  else 0

def fwd2DModel (T N : Nat) : SyncModel (allThreadsR T N).size where
  prog := fun t => ((allThreadsR T N)[t.1]'t.2).map (·.1)
  need := fwd2DNeed

noncomputable def fwd2DPlan (T N : Nat) : SyncPlan (allThreadsR T N).size where
  num := fun e => ((((allThreadsR T N)[e.1.1]'e.1.2)[e.2]?).map (·.2.1)).getD 0
  phases := fwd2DPhases T N

/-! ## 5. Unified Tile Monotonicity & `NoCircularWait` -/

theorem tile_mono_of_parts {N k : Nat} (hN : 1 ≤ N)
    {hOffs iOffs tOffs : List Nat} {hLo hHi iLo iHi tLo tHi : Nat}
    (hhP : hOffs.Pairwise (· < ·)) (hiP : iOffs.Pairwise (· < ·)) (htP : tOffs.Pairwise (· < ·))
    (hhB : ∀ x ∈ hOffs, hLo ≤ x ∧ x ≤ hHi)
    (hiB : ∀ x ∈ iOffs, iLo ≤ x ∧ x ≤ iHi)
    (htB : ∀ x ∈ tOffs, tLo ≤ x ∧ x ≤ tHi)
    (hg1 : hHi < iLo) (hg2 : hHi < tLo) (hg3 : iHi < 1000 + iLo) (hg4 : iHi < 1000 + tLo)
    (hLoHi : hLo ≤ hHi) (hLoLe : hLo ≤ tLo) (hHiLe : hHi ≤ tHi) (hiHiLe : iHi ≤ tHi + 1000) :
    let xs := hOffs.map (R (k * N) + ·)
      ++ (List.range (N - 1)).flatMap (fun m => iOffs.map (R (k * N + m) + ·))
      ++ tOffs.map (R (k * N + (N - 1)) + ·)
    xs.Pairwise (· < ·) ∧ ∀ r ∈ xs, R (k * N) + hLo ≤ r ∧ r ≤ R (k * N + (N - 1)) + tHi := by
  intro xs
  have h1 : (hOffs.map (R (k * N) + ·)).Pairwise (· < ·) := pairwise_shift _ hhP
  have h2 : ((List.range (N - 1)).flatMap (fun m => iOffs.map (R (k * N + m) + ·))).Pairwise (· < ·) := by
    apply pairwise_flatMap_range (lo := fun m => R (k * N + m) + iLo) (hi := fun m => R (k * N + m) + iHi)
    · intro m _
      refine ⟨pairwise_shift _ hiP, fun x hx => ?_⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      have := hiB o ho; omega
    · intro m₁ m₂ hm _; unfold R; omega
  have h3 : (tOffs.map (R (k * N + (N - 1)) + ·)).Pairwise (· < ·) := pairwise_shift _ htP
  have h23 : (((List.range (N - 1)).flatMap (fun m => iOffs.map (R (k * N + m) + ·)))
      ++ tOffs.map (R (k * N + (N - 1)) + ·)).Pairwise (· < ·) := by
    apply pairwise_append_bound (hi := R (k * N + (N - 1)) + tLo - 1) h2 h3
    · intro x hx
      rw [List.mem_flatMap] at hx; obtain ⟨m, hm, hxm⟩ := hx; rw [List.mem_range] at hm
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hxm; have := hiB o ho; unfold R; omega
    · intro y hy
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy; have := htB o ho; unfold R; omega
  constructor
  · simp only [xs, List.append_assoc]
    apply pairwise_append_bound (hi := R (k * N) + hHi) h1 h23
    · intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx; have := hhB o ho; omega
    · intro y hy
      rw [List.mem_append] at hy
      rcases hy with hy | hy
      · rw [List.mem_flatMap] at hy; obtain ⟨m, hm, hym⟩ := hy; rw [List.mem_range] at hm
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hym; have := hiB o ho; unfold R; omega
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy; have := htB o ho; unfold R; omega
  · intro r hr
    simp only [xs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    unfold R
    rcases hr with (⟨o, ho, rfl⟩ | ⟨m, hm, o, ho, rfl⟩) | ⟨o, ho, rfl⟩
    · have := hhB o ho; unfold R; omega
    · have := hiB o ho; unfold R; omega
    · have := htB o ho; unfold R; omega

theorem prog_mono_of_tile {T N : Nat} (hN : 1 ≤ N)
    {preOffs postOffs : List Nat} {tile : Nat → List Nat} {tLo tHi : Nat}
    (hpreP : preOffs.Pairwise (· < ·)) (hpreHi : ∀ x ∈ preOffs, x ≤ 500)
    (hpostP : postOffs.Pairwise (· < ·)) (hpostLo : ∀ x ∈ postOffs, 500 ≤ x)
    (htile : ∀ k < T, (tile k).Pairwise (· < ·) ∧ ∀ r ∈ tile k, R (k * N) + tLo ≤ r ∧ r ≤ R (k * N + (N - 1)) + tHi)
    (hgap : tHi < 1000 + tLo) (htHiB : tHi ≤ 999) :
    (preOffs ++ (List.range T).flatMap tile ++ postOffs.map (R (T * N) + ·)).Pairwise (· < ·) := by
  have hmid : ((List.range T).flatMap tile).Pairwise (· < ·) := by
    apply pairwise_flatMap_range (lo := fun k => R (k * N) + tLo) (hi := fun k => R (k * N + (N - 1)) + tHi) htile
    intro k₁ k₂ hk _
    have hmul : k₁ * N + N ≤ k₂ * N := by
      have h := Nat.mul_le_mul_right N (show k₁ + 1 ≤ k₂ by omega)
      rwa [Nat.add_mul, one_mul] at h
    unfold R; omega
  have hpost : (postOffs.map (R (T * N) + ·)).Pairwise (· < ·) := pairwise_shift _ hpostP
  have h12 : (preOffs ++ (List.range T).flatMap tile).Pairwise (· < ·) := by
    apply pairwise_append_bound (hi := 500) hpreP hmid hpreHi
    intro y hy
    rw [List.mem_flatMap] at hy; obtain ⟨k, hk, hyk⟩ := hy; rw [List.mem_range] at hk
    have := (htile k hk).2 y hyk; unfold R at this; omega
  apply pairwise_append_bound (hi := R (T * N) + 499) h12 hpost
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · have := hpreHi x hx; unfold R; omega
    · rw [List.mem_flatMap] at hx; obtain ⟨k, hk, hxk⟩ := hx; rw [List.mem_range] at hk
      have := (htile k hk).2 x hxk
      have hmul : k * N + N ≤ T * N := by
        have h := Nat.mul_le_mul_right N (show k + 1 ≤ T by omega)
        rwa [Nat.add_mul, one_mul] at h
      unfold R at this ⊢; omega
  · intro y hy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy; have := hpostLo o ho; omega

def checkStrict : List Nat → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a < b) && checkStrict (b :: rest)

theorem pairwise_of_checkStrict : ∀ {l : List Nat}, checkStrict l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: rest, h => by
    simp only [checkStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_checkStrict h.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hrest
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 ih).1 x hrest)

theorem allBounds_of_decide {l : List Nat} {lo hi : Nat}
    (h : l.all (fun x => decide (lo ≤ x) && decide (x ≤ hi)) = true) :
    ∀ x ∈ l, lo ≤ x ∧ x ≤ hi := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

@[simp] theorem actWaitP_rk (o : Nat) (n : ℤ) (rk : Nat) : (actWaitP o n rk).2.2 = rk := rfl
@[simp] theorem actContrib_rk (o a : Nat) (n : ℤ) (rk : Nat) : (actContrib o a n rk).2.2 = rk := rfl
@[simp] theorem actBarSync_rks (o : Nat) (n : ℤ) (c w : Nat) : (actBarSync o n c w).map (·.2.2) = [c, w] := rfl

theorem allThreadsR_mono {T N : Nat} (hN : 1 ≤ N) (t : Fin (allThreadsR T N).size) :
    (((allThreadsR T N)[t.1]'t.2).map (·.2.2)).Pairwise (· < ·) := by
  have hmem : (allThreadsR T N)[t.1]'t.2 ∈ (allThreadsR T N).toList := by
    rw [← Array.getElem_toList]; exact List.getElem_mem _
  have hlist : (allThreadsR T N).toList =
      (List.range 384).map (ctaThreadProg T N) ++ (List.range T).flatMap (copyThreadsTile N) := rfl
  rw [hlist] at hmem
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hmem
  rcases hmem with ⟨tid, _, heq⟩ | ⟨k, _, hcp⟩
  · rw [← heq]; unfold ctaThreadProg
    have mkTile : ∀ (tile : Nat → List RAct) (hOffs iOffs tOffs : List Nat) (hLo hHi iLo iHi tLo tHi : Nat),
        (∀ k, (tile k).map (·.2.2) = hOffs.map (R (k * N) + ·) ++
          (List.range (N - 1)).flatMap (fun m => iOffs.map (R (k * N + m) + ·)) ++
          tOffs.map (R (k * N + (N - 1)) + ·)) →
        checkStrict hOffs = true → checkStrict iOffs = true → checkStrict tOffs = true →
        hOffs.all (fun x => decide (hLo ≤ x) && decide (x ≤ hHi)) = true →
        iOffs.all (fun x => decide (iLo ≤ x) && decide (x ≤ iHi)) = true →
        tOffs.all (fun x => decide (tLo ≤ x) && decide (x ≤ tHi)) = true →
        hHi < iLo → hHi < tLo → iHi < 1000 + iLo → iHi < 1000 + tLo →
        hLo ≤ hHi → hLo ≤ tLo → hHi ≤ tHi → iHi ≤ tHi + 1000 →
        ∀ k < T, ((tile k).map (·.2.2)).Pairwise (· < ·) ∧
          ∀ r ∈ (tile k).map (·.2.2), R (k * N) + hLo ≤ r ∧ r ≤ R (k * N + (N - 1)) + tHi := by
      intro tile hOffs iOffs tOffs hLo hHi iLo iHi tLo tHi hEq c1 c2 c3 b1 b2 b3 g1 g2 g3 g4 l1 l2 l3 l4 k _
      rw [hEq k]
      exact tile_mono_of_parts hN (pairwise_of_checkStrict c1) (pairwise_of_checkStrict c2)
        (pairwise_of_checkStrict c3) (allBounds_of_decide b1) (allBounds_of_decide b2)
        (allBounds_of_decide b3) g1 g2 g3 g4 l1 l2 l3 l4
    have mkProg : ∀ (prog : List RAct) (tile : Nat → List RAct) (preOffs postOffs : List Nat) (tLo tHi : Nat),
        prog.map (·.2.2) = preOffs ++ (List.range T).flatMap (fun k => (tile k).map (·.2.2)) ++ postOffs.map (R (T * N) + ·) →
        checkStrict preOffs = true → preOffs.all (fun x => decide (x ≤ 500)) = true →
        checkStrict postOffs = true → postOffs.all (fun x => decide (500 ≤ x)) = true →
        (∀ k < T, ((tile k).map (·.2.2)).Pairwise (· < ·) ∧
          ∀ r ∈ (tile k).map (·.2.2), R (k * N) + tLo ≤ r ∧ r ≤ R (k * N + (N - 1)) + tHi) →
        tHi < 1000 + tLo → tHi ≤ 999 → (prog.map (·.2.2)).Pairwise (· < ·) := by
      intro prog tile preOffs postOffs tLo tHi hEq c1 b1 c2 b2 ht hg1 hg2
      rw [hEq]
      exact prog_mono_of_tile hN (pairwise_of_checkStrict c1)
        (fun x hx => of_decide_eq_true (List.all_eq_true.1 b1 x hx))
        (pairwise_of_checkStrict c2)
        (fun x hx => of_decide_eq_true (List.all_eq_true.1 b2 x hx)) ht hg1 hg2
    split_ifs
    · exact mkProg (prod0Prog T N) (prod0Tile N) [10, 20] [510, 520, 530, 540, 550, 560, 570] 10 490
        (by simp only [prod0Prog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actWaitP_rk])
        rfl rfl rfl rfl
        (mkTile (prod0Tile N) [10, 20, 25, 40, 50, 55, 70, 80, 90, 95, 120]
          [150, 160, 165, 180, 190, 195, 300, 320, 450, 460, 470, 490]
          [300, 320, 450, 460, 470, 490] 10 120 150 490 300 490
          (fun k => by simp only [prod0Tile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
    · exact mkProg (prodW0Prog T N) (prodW0Tile N) [10, 20] [510] 70 470
        (by simp only [prodW0Prog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actWaitP_rk])
        rfl rfl rfl rfl
        (mkTile (prodW0Tile N) [70, 80, 120] [300, 320, 450, 460, 470] [300, 320, 450, 460, 470] 70 120 300 470 300 470
          (fun k => by simp only [prodW0Tile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
    · exact mkProg (prodRestProg T N) (prodRestTile N) [10, 20] [510] 120 470
        (by simp only [prodRestProg, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actWaitP_rk])
        rfl rfl rfl rfl
        (mkTile (prodRestTile N) [120] [300, 320, 450, 460, 470] [300, 320, 450, 460, 470] 120 120 300 470 300 470
          (fun k => by simp only [prodRestTile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
    · exact mkProg (wg1Prog true T N) (wg1Tile true N) [10, 20, 30, 40] [] 510 780
        (by simp only [wg1Prog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actContrib_rk, List.append_nil, List.cons_append, List.nil_append])
        rfl rfl rfl rfl
        (mkTile (wg1Tile true N) [510, 520, 535, 545, 570]
          [610, 620, 630, 645, 670, 690, 720, 730, 740, 750, 760]
          [600, 620, 650, 700, 720, 750, 760, 780] 510 570 610 760 600 780
          (fun k => by simp only [wg1Tile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append, ite_true, Nat.add_assoc])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
    · exact mkProg (wg1Prog false T N) (wg1Tile false N) [10, 20, 30, 40] [] 510 780
        (by simp only [wg1Prog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actContrib_rk, List.append_nil, List.cons_append, List.nil_append])
        rfl rfl rfl rfl
        (mkTile (wg1Tile false N) [510, 520, 535, 545]
          [610, 620, 630, 645, 670, 690, 720, 730, 750, 760]
          [600, 620, 650, 700, 720, 750, 760, 780] 510 545 610 760 600 780
          (fun k => by simp only [wg1Tile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false, Nat.add_assoc])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
    · exact mkProg (wg2Prog true false false T N) (wg2Tile true false false N) [10, 20, 30] [] 510 780
        (by simp only [wg2Prog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actContrib_rk, List.append_nil, List.cons_append, List.nil_append])
        rfl rfl rfl rfl
        (mkTile (wg2Tile true false false N) [510, 520, 535, 545, 570]
          [725, 735, 745, 780, 810, 820, 830, 840, 850]
          [600, 620, 650, 700, 720, 750, 760, 780] 510 570 725 850 600 780
          (fun k => by simp only [wg2Tile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append, List.append_nil, ite_true, Bool.false_eq_true, ite_false, Nat.add_assoc])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
    · exact mkProg (wg2Prog false false false T N) (wg2Tile false false false N) [10, 20, 30] [] 510 780
        (by simp only [wg2Prog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actContrib_rk, List.append_nil, List.cons_append, List.nil_append])
        rfl rfl rfl rfl
        (mkTile (wg2Tile false false false N) [510, 520, 535, 545]
          [725, 735, 745, 780, 810, 820, 840, 850]
          [600, 620, 650, 700, 720, 750, 760, 780] 510 545 725 850 600 780
          (fun k => by simp only [wg2Tile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append, List.append_nil, Bool.false_eq_true, ite_false, Nat.add_assoc])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
    · exact mkProg (wg2Prog false true true T N) (wg2Tile false true true N) [10, 20, 30] [] 510 830
        (by simp only [wg2Prog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actContrib_rk, List.append_nil, List.cons_append, List.nil_append])
        rfl rfl rfl rfl
        (mkTile (wg2Tile false true true N) [510, 520, 535, 545]
          [725, 735, 745, 780, 810, 820, 840, 850]
          [600, 620, 650, 700, 720, 750, 760, 780, 790, 810, 830] 510 545 725 850 600 830
          (fun k => by simp only [wg2Tile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append, List.append_nil, ite_true, Bool.false_eq_true, ite_false, Nat.add_assoc])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
    · exact mkProg (wg2Prog false true false T N) (wg2Tile false true false N) [10, 20, 30] [] 510 810
        (by simp only [wg2Prog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actBarSync_rks, actContrib_rk, List.append_nil, List.cons_append, List.nil_append])
        rfl rfl rfl rfl
        (mkTile (wg2Tile false true false N) [510, 520, 535, 545]
          [725, 735, 745, 780, 810, 820, 840, 850]
          [600, 620, 650, 700, 720, 750, 760, 780, 790, 810] 510 545 725 850 600 810
          (fun k => by simp only [wg2Tile, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, actWaitP_rk, actContrib_rk, actBarSync_rks, List.cons_append, List.nil_append, List.append_nil, ite_true, Bool.false_eq_true, ite_false, Nat.add_assoc])
          rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega)
  · -- copyThreadsTile
    unfold copyThreadsTile at hcp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hcp
    rcases hcp with (h | h | h) | ⟨m, _, (h | h)⟩ <;> rw [h] <;>
      simp [actWaitP_rk, actContrib_rk]

/-! ## 6. Global Separator `fwdSep` & Full `NoCircularWait` + `Enough` -/

def fwdSep (N o : Nat) (J : ℤ) : Nat :=
  if o == oBar0 then 15
  else if o == oBar1 then
    let k := (J / 2).toNat; let bL := k * N + (N - 1)
    if J % 2 == 0 then R bL + 755 else R bL + 800
  else if o == oBar2 then R J.toNat + 465
  else if o == oBar8 then R (J.toNat * N) + 75
  else if o == oBar9 then
    if J ≤ 0 then R 0 + 625
    else let q := J.toNat / (N - 1); let m := J.toNat % (N - 1); R (q * N + m) + 625
  else if o == oBar10 then
    let q := J.toNat / (N - 1); let m := J.toNat % (N - 1); R (q * N + m) + 730
  else if o == oQFull then R (J.toNat * N) + 110
  else if o == oBarO then
    if J < 0 then 0 else R (J.toNat * N + (N - 1)) + 840
  else if o == oVFull 0 || o == oVFull 1 then
    let s := if o == oVFull 0 then 0 else 1; R (2 * J.toNat + s) + 290
  else if o == oVEmpty 0 || o == oVEmpty 1 then
    let s := if o == oVEmpty 0 then 0 else 1
    if J < 0 then 0 else R (2 * J.toNat + s) + 500
  else if o == oKFull 0 || o == oKFull 1 then
    let s := if o == oKFull 0 then 0 else 1; let b := 2 * J.toNat + s
    if b % N == 0 then R b + 70 else R (b - 1) + 210
  else if o == oKEmpty 0 || o == oKEmpty 1 then
    let s := if o == oKEmpty 0 then 0 else 1
    if J < 0 then 0 else R (2 * J.toNat + s) + 600
  else if o == oVtFull 0 || o == oVtFull 1 then
    let s := if o == oVtFull 0 then 0 else 1; R (2 * J.toNat + s) + 455
  else if o == oVtEmpty 0 || o == oVtEmpty 1 then
    let s := if o == oVtEmpty 0 then 0 else 1
    if J < 0 then 0 else R (2 * J.toNat + s) + 860
  else if o % 5 == 2 then
    let slot := (o / 5) / 2
    let hi := slot / (67108864 * 4294967296)
    let rem1 := slot % (67108864 * 4294967296)
    let m := rem1 / 67108864
    let site := (rem1 % 67108864) / 1024
    if site == 3099 then R (m * N) + 28
    else if site == 3111 then R (m * N) + 58
    else if site == 3131 then R (m * N) + 98
    else if site == 3188 then R (hi * N + m) + 168
    else R (hi * N + m) + 198
  else if o % 5 == 3 then
    let p := Nat.unpair (o / 5); let w := p.1; let idx := p.2; let c := idx / 2
    if idx % 2 == 0 then
      if c % N == 0 then R c + 540
      else if w == 1 then R (c - 1) + 745
      else R (c - 1) + 835
    else
      if c % N == N - 1 then R c + 690
      else if w == 1 then R c + 725
      else R c + 815
  else 0

private theorem fwdSep_oCopy_eq {N slot : Nat} (J : ℤ) :
    fwdSep N (oCopy slot) J =
      let hi := slot / (67108864 * 4294967296)
      let rem1 := slot % (67108864 * 4294967296)
      let m := rem1 / 67108864
      let site := (rem1 % 67108864) / 1024
      if site == 3099 then R (m * N) + 28
      else if site == 3111 then R (m * N) + 58
      else if site == 3131 then R (m * N) + 98
      else if site == 3188 then R (hi * N + m) + 168
      else R (hi * N + m) + 198 := by
  unfold fwdSep oCopy
  have hmod : (5 * (2 * slot) + 2) % 5 = 2 := by omega
  have hslot : ((5 * (2 * slot) + 2) / 5) / 2 = slot := by omega
  have hne : ∀ x, x % 5 ≠ 2 → (5 * (2 * slot) + 2 == x) = false := fun x hx => by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hne oBar0 (by decide), hne oBar1 (by decide), hne oBar2 (by decide), hne oBar8 (by decide),
    hne oBar9 (by decide), hne oBar10 (by decide), hne oQFull (by decide), hne oBarO (by decide),
    hne (oVFull 0) (by decide), hne (oVFull 1) (by decide), hne (oVEmpty 0) (by decide), hne (oVEmpty 1) (by decide),
    hne (oKFull 0) (by decide), hne (oKFull 1) (by decide), hne (oKEmpty 0) (by decide), hne (oKEmpty 1) (by decide),
    hne (oVtFull 0) (by decide), hne (oVtFull 1) (by decide), hne (oVtEmpty 0) (by decide), hne (oVtEmpty 1) (by decide),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, hmod, beq_self_eq_true, hslot]

private theorem fwdSep_oWg_eq {N w idx : Nat} (J : ℤ) :
    fwdSep N (oWg w idx) J =
      let c := idx / 2
      if idx % 2 == 0 then
        if c % N == 0 then R c + 540
        else if w == 1 then R (c - 1) + 745
        else R (c - 1) + 835
      else
        if c % N == N - 1 then R c + 690
        else if w == 1 then R c + 725
        else R c + 815 := by
  unfold fwdSep oWg
  have hmod : (5 * Nat.pair w idx + 3) % 5 = 3 := by omega
  have hdiv : (5 * Nat.pair w idx + 3) / 5 = Nat.pair w idx := by omega
  have hne : ∀ x, x % 5 ≠ 3 → (5 * Nat.pair w idx + 3 == x) = false := fun x hx => by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hne oBar0 (by decide), hne oBar1 (by decide), hne oBar2 (by decide), hne oBar8 (by decide),
    hne oBar9 (by decide), hne oBar10 (by decide), hne oQFull (by decide), hne oBarO (by decide),
    hne (oVFull 0) (by decide), hne (oVFull 1) (by decide), hne (oVEmpty 0) (by decide), hne (oVEmpty 1) (by decide),
    hne (oKFull 0) (by decide), hne (oKFull 1) (by decide), hne (oKEmpty 0) (by decide), hne (oKEmpty 1) (by decide),
    hne (oVtFull 0) (by decide), hne (oVtFull 1) (by decide), hne (oVtEmpty 0) (by decide), hne (oVtEmpty 1) (by decide),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, hmod, show (3 == 2) = false from rfl, beq_self_eq_true,
    hdiv, Nat.unpair_pair]

private theorem fwdSep_slotV0 {N k : Nat} (hk : k < 4294967296) {J : ℤ} :
    fwdSep N (oCopy (slotV0 k)) J = R (k * N) + 28 := by
  rw [fwdSep_oCopy_eq]; unfold slotV0
  have h1 : (3099 * 1024 + 67108864 * k) % (67108864 * 4294967296) = 3099 * 1024 + 67108864 * k :=
    Nat.mod_eq_of_lt (by omega)
  have h2 : (3099 * 1024 + 67108864 * k) / 67108864 = k := by omega
  have h3 : ((3099 * 1024 + 67108864 * k) % 67108864) / 1024 = 3099 := by omega
  simp only [h1, h2, h3, beq_self_eq_true, ↓reduceIte]

private theorem fwdSep_slotK0 {N k : Nat} (hk : k < 4294967296) {J : ℤ} :
    fwdSep N (oCopy (slotK0 k)) J = R (k * N) + 58 := by
  rw [fwdSep_oCopy_eq]; unfold slotK0
  have h1 : (3111 * 1024 + 67108864 * k) % (67108864 * 4294967296) = 3111 * 1024 + 67108864 * k :=
    Nat.mod_eq_of_lt (by omega)
  have h2 : (3111 * 1024 + 67108864 * k) / 67108864 = k := by omega
  have h3 : ((3111 * 1024 + 67108864 * k) % 67108864) / 1024 = 3111 := by omega
  simp only [h1, h2, h3, show (3111 == 3099) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem fwdSep_slotQ {N k : Nat} (hk : k < 4294967296) {J : ℤ} :
    fwdSep N (oCopy (slotQ k)) J = R (k * N) + 98 := by
  rw [fwdSep_oCopy_eq]; unfold slotQ
  have h1 : (3131 * 1024 + 67108864 * k) % (67108864 * 4294967296) = 3131 * 1024 + 67108864 * k :=
    Nat.mod_eq_of_lt (by omega)
  have h2 : (3131 * 1024 + 67108864 * k) / 67108864 = k := by omega
  have h3 : ((3131 * 1024 + 67108864 * k) % 67108864) / 1024 = 3131 := by omega
  simp only [h1, h2, h3, show (3131 == 3099) = false from rfl, show (3131 == 3111) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem fwdSep_slotV1 {N k m : Nat} (hm : m < 4294967296) {J : ℤ} :
    fwdSep N (oCopy (slotV1 k m)) J = R (k * N + m) + 168 := by
  rw [fwdSep_oCopy_eq]; unfold slotV1
  have hhi : (3188 * 1024 + 67108864 * m + 67108864 * 4294967296 * k) / (67108864 * 4294967296) = k := by omega
  have hrem : (3188 * 1024 + 67108864 * m + 67108864 * 4294967296 * k) % (67108864 * 4294967296) =
      3188 * 1024 + 67108864 * m := by omega
  have hm' : (3188 * 1024 + 67108864 * m) / 67108864 = m := by omega
  have hs : ((3188 * 1024 + 67108864 * m) % 67108864) / 1024 = 3188 := by omega
  simp only [hhi, hrem, hm', hs, show (3188 == 3099) = false from rfl, show (3188 == 3111) = false from rfl,
    show (3188 == 3131) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem fwdSep_slotK1 {N k m : Nat} (hm : m < 4294967296) {J : ℤ} :
    fwdSep N (oCopy (slotK1 k m)) J = R (k * N + m) + 198 := by
  rw [fwdSep_oCopy_eq]; unfold slotK1
  have hhi : (3200 * 1024 + 67108864 * m + 67108864 * 4294967296 * k) / (67108864 * 4294967296) = k := by omega
  have hrem : (3200 * 1024 + 67108864 * m + 67108864 * 4294967296 * k) % (67108864 * 4294967296) =
      3200 * 1024 + 67108864 * m := by omega
  have hm' : (3200 * 1024 + 67108864 * m) / 67108864 = m := by omega
  have hs : ((3200 * 1024 + 67108864 * m) % 67108864) / 1024 = 3200 := by omega
  simp only [hhi, hrem, hm', hs, show (3200 == 3099) = false from rfl, show (3200 == 3111) = false from rfl,
    show (3200 == 3131) = false from rfl, show (3200 == 3188) = false from rfl, Bool.false_eq_true, ↓reduceIte]

/-- 1-line simp lemmas for `fwdSep` on every static object (prevents unfolding the 16-way `if`). -/
@[simp] theorem fwdSep_oBar0 (N : Nat) (J : ℤ) : fwdSep N oBar0 J = 15 := rfl
@[simp] theorem fwdSep_oBar1 (N : Nat) (J : ℤ) :
    fwdSep N oBar1 J = if J % 2 == 0 then R ((J / 2).toNat * N + (N - 1)) + 755
                       else R ((J / 2).toNat * N + (N - 1)) + 800 := rfl
@[simp] theorem fwdSep_oBar2 (N : Nat) (J : ℤ) : fwdSep N oBar2 J = R J.toNat + 465 := rfl
@[simp] theorem fwdSep_oBar8 (N : Nat) (J : ℤ) : fwdSep N oBar8 J = R (J.toNat * N) + 75 := rfl
@[simp] theorem fwdSep_oBar9 (N : Nat) (J : ℤ) :
    fwdSep N oBar9 J = if J ≤ 0 then R 0 + 625
                       else R ((J.toNat / (N - 1)) * N + J.toNat % (N - 1)) + 625 := rfl
@[simp] theorem fwdSep_oBar10 (N : Nat) (J : ℤ) :
    fwdSep N oBar10 J = R ((J.toNat / (N - 1)) * N + J.toNat % (N - 1)) + 730 := rfl
@[simp] theorem fwdSep_oQFull (N : Nat) (J : ℤ) : fwdSep N oQFull J = R (J.toNat * N) + 110 := rfl
@[simp] theorem fwdSep_oBarO (N : Nat) (J : ℤ) :
    fwdSep N oBarO J = if J < 0 then 0 else R (J.toNat * N + (N - 1)) + 840 := rfl
@[simp] theorem fwdSep_oVFull0 (N : Nat) (J : ℤ) : fwdSep N (oVFull 0) J = R (2 * J.toNat) + 290 := rfl
@[simp] theorem fwdSep_oVFull1 (N : Nat) (J : ℤ) : fwdSep N (oVFull 1) J = R (2 * J.toNat + 1) + 290 := rfl
@[simp] theorem fwdSep_oVEmpty0 (N : Nat) (J : ℤ) :
    fwdSep N (oVEmpty 0) J = if J < 0 then 0 else R (2 * J.toNat) + 500 := rfl
@[simp] theorem fwdSep_oVEmpty1 (N : Nat) (J : ℤ) :
    fwdSep N (oVEmpty 1) J = if J < 0 then 0 else R (2 * J.toNat + 1) + 500 := rfl
@[simp] theorem fwdSep_oKFull0 (N : Nat) (J : ℤ) :
    fwdSep N (oKFull 0) J = if (2 * J.toNat) % N == 0 then R (2 * J.toNat) + 70 else R (2 * J.toNat - 1) + 210 := rfl
@[simp] theorem fwdSep_oKFull1 (N : Nat) (J : ℤ) :
    fwdSep N (oKFull 1) J = if (2 * J.toNat + 1) % N == 0 then R (2 * J.toNat + 1) + 70 else R (2 * J.toNat) + 210 := rfl
@[simp] theorem fwdSep_oKEmpty0 (N : Nat) (J : ℤ) :
    fwdSep N (oKEmpty 0) J = if J < 0 then 0 else R (2 * J.toNat) + 600 := rfl
@[simp] theorem fwdSep_oKEmpty1 (N : Nat) (J : ℤ) :
    fwdSep N (oKEmpty 1) J = if J < 0 then 0 else R (2 * J.toNat + 1) + 600 := rfl
@[simp] theorem fwdSep_oVtFull0 (N : Nat) (J : ℤ) : fwdSep N (oVtFull 0) J = R (2 * J.toNat) + 455 := rfl
@[simp] theorem fwdSep_oVtFull1 (N : Nat) (J : ℤ) : fwdSep N (oVtFull 1) J = R (2 * J.toNat + 1) + 455 := rfl
@[simp] theorem fwdSep_oVtEmpty0 (N : Nat) (J : ℤ) :
    fwdSep N (oVtEmpty 0) J = if J < 0 then 0 else R (2 * J.toNat) + 860 := rfl
@[simp] theorem fwdSep_oVtEmpty1 (N : Nat) (J : ℤ) :
    fwdSep N (oVtEmpty 1) J = if J < 0 then 0 else R (2 * J.toNat + 1) + 860 := rfl

private theorem fwdSep_oVFull_b (N b : Nat) : fwdSep N (oVFull (b % 2)) (b / 2 : Nat) = R b + 290 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h <;> (rw [h]; simp only [fwdSep_oVFull0, fwdSep_oVFull1, Int.toNat_natCast]; congr 2; omega)

private theorem fwdSep_oVEmpty_b (N b : Nat) : fwdSep N (oVEmpty (b % 2)) (b / 2 : Nat) = R b + 500 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h <;> (rw [h]; simp only [fwdSep_oVEmpty0, fwdSep_oVEmpty1, Int.toNat_natCast,
    show ¬ ((b / 2 : Nat) : ℤ) < 0 by omega, ↓reduceIte]; congr 2; omega)

private theorem fwdSep_oVEmpty_prev (N b : Nat) :
    fwdSep N (oVEmpty (b % 2)) ((b / 2 : Nat) - 1) = if b < 2 then 0 else R (b - 2) + 500 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h
  · rw [h]; simp only [fwdSep_oVEmpty0]; split_ifs <;> try omega
    congr 2; omega
  · rw [h]; simp only [fwdSep_oVEmpty1]; split_ifs <;> try omega
    congr 2; omega

private theorem fwdSep_oKFull_b (N b : Nat) :
    fwdSep N (oKFull (b % 2)) (b / 2 : Nat) = if b % N == 0 then R b + 70 else R (b - 1) + 210 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h
  · rw [h]; simp only [fwdSep_oKFull0, Int.toNat_natCast]
    have hb : 2 * (b / 2) = b := by omega
    rw [hb]
  · rw [h]; simp only [fwdSep_oKFull1, Int.toNat_natCast]
    have hb1 : 2 * (b / 2) + 1 = b := by omega
    have hb0 : 2 * (b / 2) = b - 1 := by omega
    rw [hb1, hb0]

private theorem fwdSep_oKEmpty_b (N b : Nat) : fwdSep N (oKEmpty (b % 2)) (b / 2 : Nat) = R b + 600 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h <;> (rw [h]; simp only [fwdSep_oKEmpty0, fwdSep_oKEmpty1, Int.toNat_natCast,
    show ¬ ((b / 2 : Nat) : ℤ) < 0 by omega, ↓reduceIte]; congr 2; omega)

private theorem fwdSep_oKEmpty_prev (N b : Nat) :
    fwdSep N (oKEmpty (b % 2)) ((b / 2 : Nat) - 1) = if b < 2 then 0 else R (b - 2) + 600 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h
  · rw [h]; simp only [fwdSep_oKEmpty0]; split_ifs <;> try omega
    congr 2; omega
  · rw [h]; simp only [fwdSep_oKEmpty1]; split_ifs <;> try omega
    congr 2; omega

private theorem fwdSep_oVtFull_b (N b : Nat) : fwdSep N (oVtFull (b % 2)) (b / 2 : Nat) = R b + 455 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h <;> (rw [h]; simp only [fwdSep_oVtFull0, fwdSep_oVtFull1, Int.toNat_natCast]; congr 2; omega)

private theorem fwdSep_oVtEmpty_b (N b : Nat) : fwdSep N (oVtEmpty (b % 2)) (b / 2 : Nat) = R b + 860 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h <;> (rw [h]; simp only [fwdSep_oVtEmpty0, fwdSep_oVtEmpty1, Int.toNat_natCast,
    show ¬ ((b / 2 : Nat) : ℤ) < 0 by omega, ↓reduceIte]; congr 2; omega)

private theorem fwdSep_oVtEmpty_prev (N b : Nat) :
    fwdSep N (oVtEmpty (b % 2)) ((b / 2 : Nat) - 1) = if b < 2 then 0 else R (b - 2) + 860 := by
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hs with h | h
  · rw [h]; simp only [fwdSep_oVtEmpty0]; split_ifs <;> try omega
    congr 2; omega
  · rw [h]; simp only [fwdSep_oVtEmpty1]; split_ifs <;> try omega
    congr 2; omega

/-- Inclusion of all CTA role programs into the 3 maximal role programs. -/
private theorem prodW0Tile_sub (N k : Nat) : ∀ x ∈ prodW0Tile N k, x ∈ prod0Tile N k := by
  intro x hx
  unfold prodW0Tile actBarSync at hx
  unfold prod0Tile actBarSync
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hx ⊢
  rcases hx with ((h | h) | ⟨m, hm, h⟩) | h
  · left; left; left; right; exact h
  · left; left; right; right; right; exact h
  · left; right; refine ⟨m, hm, ?_⟩
    rcases h with (h | h)
    · left; left; right; right; right; right; right; right; exact h
    · left; right; exact h
  · right; left; exact h

private theorem prodRestTile_sub (N k : Nat) : ∀ x ∈ prodRestTile N k, x ∈ prod0Tile N k := by
  intro x hx
  unfold prodRestTile actBarSync at hx
  unfold prod0Tile actBarSync
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hx ⊢
  rcases hx with (h | ⟨m, hm, h⟩) | h
  · left; left; right; right; right; exact h
  · left; right; refine ⟨m, hm, ?_⟩
    rcases h with (h | h)
    · left; left; right; right; right; right; right; right; exact h
    · left; right; exact h
  · right; left; exact h

private theorem wg1Tile_false_sub (N k : Nat) : ∀ x ∈ wg1Tile false N k, x ∈ wg1Tile true N k := by
  intro x hx
  unfold wg1Tile at hx ⊢
  simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.mem_append,
    List.mem_flatMap, List.mem_range] at hx ⊢
  rcases hx with (h | ⟨m, hm, h⟩) | h
  · left; left; left; exact h
  · left; right; refine ⟨m, hm, ?_⟩
    rcases h with (h | h)
    · left; left; exact h
    · right; exact h
  · right; exact h

private theorem wg2Tile_sub (a b c : Bool) (N k : Nat) : ∀ x ∈ wg2Tile a b c N k, x ∈ wg2Tile true true true N k := by
  intro x hx
  unfold wg2Tile at hx ⊢
  simp only [ite_true, List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
  rcases hx with (h | ⟨m, hm, h⟩) | h
  · left; left
    rcases h with h | h
    · left; exact h
    · right; cases a <;> simp at h ⊢; exact h
  · left; right; refine ⟨m, hm, ?_⟩
    rcases h with (h | h) | h
    · left; left; exact h
    · left; right; cases a <;> simp at h ⊢; exact h
    · right; exact h
  · right
    rcases h with (h | h) | h
    · left; left; exact h
    · left; right; cases b <;> simp at h ⊢; exact h
    · right; cases c <;> simp at h ⊢; exact h

def SepOk (N : Nat) (x : RAct) : Prop :=
  match x.1 with
  | .contrib o _ => x.2.2 < fwdSep N o x.2.1
  | .waitParity o _ => fwdSep N o x.2.1 ≤ x.2.2
  | .waitRound o => fwdSep N o x.2.1 ≤ x.2.2

private theorem divMod_mul_add {a b c : Nat} (hc : c < b) :
    (a * b + c) / b = a ∧ (a * b + c) % b = c := by
  have hpos : 0 < b := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hc]; omega
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private theorem fwdSep_oBar1_even (N k : Nat) :
    fwdSep N oBar1 ((2 * k : Nat) : ℤ) = R (k * N + (N - 1)) + 755 := by
  rw [fwdSep_oBar1]
  have h1 : (((2 * k : Nat) : ℤ) % 2 == 0) = true := by rw [beq_iff_eq]; omega
  have h2 : (((2 * k : Nat) : ℤ) / 2).toNat = k := by omega
  rw [h1, h2]; simp

private theorem fwdSep_oBar1_odd (N k : Nat) :
    fwdSep N oBar1 ((2 * k + 1 : Nat) : ℤ) = R (k * N + (N - 1)) + 800 := by
  rw [fwdSep_oBar1]
  have h1 : (((2 * k + 1 : Nat) : ℤ) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have h2 : (((2 * k + 1 : Nat) : ℤ) / 2).toNat = k := by omega
  rw [h1, h2]; simp

private theorem fwdSep_oWg_head (N w k : Nat) (J : ℤ) :
    fwdSep N (oWg w (2 * (k * N))) J = R (k * N) + 540 := by
  rw [fwdSep_oWg_eq]
  simp only [show 2 * (k * N) % 2 = 0 by omega, show 2 * (k * N) / 2 = k * N by omega,
    Nat.mul_mod_left, beq_self_eq_true, ↓reduceIte]

private theorem fwdSep_oWg_inner1 {N w k m : Nat} (hm : m < N - 1) (J : ℤ) :
    fwdSep N (oWg w (2 * (k * N + m) + 1)) J = if w == 1 then R (k * N + m) + 725 else R (k * N + m) + 815 := by
  rw [fwdSep_oWg_eq]
  have hmod : (k * N + m) % N = m := Nat.mul_add_mod_of_lt (by omega)
  simp only [show (2 * (k * N + m) + 1) % 2 = 1 by omega, show (1 == 0) = false from rfl,
    show (2 * (k * N + m) + 1) / 2 = k * N + m by omega, hmod,
    beq_eq_false_iff_ne.2 (by omega : m ≠ N - 1), Bool.false_eq_true, ↓reduceIte]

private theorem fwdSep_oWg_inner2 {N w k m : Nat} (hm : m < N - 1) (J : ℤ) :
    fwdSep N (oWg w (2 * (k * N + m) + 2)) J = if w == 1 then R (k * N + m) + 745 else R (k * N + m) + 835 := by
  rw [fwdSep_oWg_eq]
  have hmod : (k * N + m + 1) % N = m + 1 := by rw [Nat.add_assoc]; exact Nat.mul_add_mod_of_lt (by omega)
  simp only [show (2 * (k * N + m) + 2) % 2 = 0 by omega, show (2 * (k * N + m) + 2) / 2 = k * N + m + 1 by omega,
    hmod, beq_self_eq_true, beq_eq_false_iff_ne.2 (by omega : m + 1 ≠ 0),
    Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]

private theorem fwdSep_oWg_tail {N w k : Nat} (hN : 1 ≤ N) (J : ℤ) :
    fwdSep N (oWg w (2 * (k * N + (N - 1)) + 1)) J = R (k * N + (N - 1)) + 690 := by
  rw [fwdSep_oWg_eq]
  have hmod : (k * N + (N - 1)) % N = N - 1 := Nat.mul_add_mod_of_lt (by omega)
  simp only [show (2 * (k * N + (N - 1)) + 1) % 2 = 1 by omega, show (1 == 0) = false from rfl,
    show (2 * (k * N + (N - 1)) + 1) / 2 = k * N + (N - 1) by omega, hmod,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem sepOk_prod0 {T N : Nat} (hN : 1 ≤ N) (hT : T < 4294967296) (hNb : N < 4294967296) :
    ∀ x ∈ prod0Prog T N, SepOk N x := by
  intro x hx
  unfold prod0Prog actBarSync at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ((rfl | rfl) | ⟨k, hk, hxk⟩) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [SepOk]
  · simp [SepOk]
  · unfold prod0Tile actBarSync at hxk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hxk
    rcases hxk with (((((rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)) | (rfl|rfl|rfl))) |
      ⟨m, hm, ((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)) | rfl⟩) |
      (((rfl|rfl|rfl) | (rfl|rfl)) | rfl)
    · simp only [SepOk, actWaitP, fwdSep_oVEmpty_prev]; split_ifs <;> (unfold R; omega)
    · simp only [SepOk, actContrib, fwdSep_oVFull_b]; omega
    · simp only [SepOk, actContrib]; rw [fwdSep_slotV0 (by omega)]; omega
    · simp only [SepOk, actWaitP, fwdSep_oKEmpty_prev]; split_ifs <;> (unfold R; omega)
    · simp only [SepOk, actContrib, fwdSep_oKFull_b, Nat.mul_mod_left, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [SepOk, actContrib]; rw [fwdSep_slotK0 (by omega)]; omega
    · simp [SepOk, R]
    · simp [SepOk, R]
    · simp [SepOk, actContrib, R]
    · simp only [SepOk, actContrib]; rw [fwdSep_slotQ (by omega)]; omega
    · simp only [SepOk, actWaitP, fwdSep_oBarO]; split_ifs with hlt
      · omega
      · have hto : ((k : ℤ) - 1).toNat = k - 1 := by omega
        rw [hto]
        have hmul : (k - 1) * N + (N - 1) + 1 = k * N := by
          have : (k - 1) * N + N = k * N := by
            cases k with | zero => omega | succ k' => rw [Nat.add_sub_cancel, Nat.succ_mul]
          omega
        unfold R; omega
    -- inner loop m < N - 1:
    · simp only [SepOk, actWaitP, fwdSep_oVEmpty_prev]; split_ifs <;> (unfold R; omega)
    · simp only [SepOk, actContrib, fwdSep_oVFull_b]; unfold R; omega
    · simp only [SepOk, actContrib]; rw [fwdSep_slotV1 (by omega)]; omega
    · simp only [SepOk, actWaitP, fwdSep_oKEmpty_prev]; split_ifs <;> (unfold R; omega)
    · simp only [SepOk, actContrib, fwdSep_oKFull_b]
      have hmod : (k * N + m + 1) % N ≠ 0 := by
        rw [Nat.add_assoc, Nat.mul_add_mod_of_lt (by omega)]; omega
      simp only [beq_eq_false_iff_ne.2 hmod, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; omega
    · simp only [SepOk, actContrib]; rw [fwdSep_slotK1 (by omega)]; omega
    · simp only [SepOk, actWaitP, fwdSep_oVFull_b]; omega
    · simp only [SepOk, actWaitP, fwdSep_oVtEmpty_prev]; split_ifs <;> (unfold R; omega)
    · simp only [SepOk, actContrib, fwdSep_oVtFull_b]; omega
    · simp only [SepOk, fwdSep_oBar2, Int.toNat_natCast]; omega
    · simp only [SepOk, fwdSep_oBar2, Int.toNat_natCast]; omega
    · simp only [SepOk, actContrib, fwdSep_oVEmpty_b]; omega
    -- tail (bL = k * N + (N - 1)):
    · simp only [SepOk, actWaitP, fwdSep_oVFull_b]; omega
    · simp only [SepOk, actWaitP, fwdSep_oVtEmpty_prev]; split_ifs <;> (unfold R; omega)
    · simp only [SepOk, actContrib, fwdSep_oVtFull_b]; omega
    · simp only [SepOk, fwdSep_oBar2, Int.toNat_natCast]; omega
    · simp only [SepOk, fwdSep_oBar2, Int.toNat_natCast]; omega
    · simp only [SepOk, actContrib, fwdSep_oVEmpty_b]; omega
  -- post-loop drain waits:
  · simp only [SepOk, actWaitP, fwdSep_oBarO]; split_ifs with hlt
    · omega
    · have hto : ((T : ℤ) - 1).toNat = T - 1 := by omega
      rw [hto]
      have hmul : (T - 1) * N + (N - 1) + 1 = T * N := by
        have : (T - 1) * N + N = T * N := by
          cases T with | zero => omega | succ T' => rw [Nat.add_sub_cancel, Nat.succ_mul]
        omega
      unfold R; omega
  · simp only [SepOk, actWaitP, fwdSep_oKEmpty_prev]; split_ifs <;> (unfold R; omega)
  · simp only [SepOk, actWaitP]
    have hs : T * N % 2 = 0 ∨ T * N % 2 = 1 := by omega
    rcases hs with h | h <;> (rw [h]; simp only [Nat.sub_zero, Nat.sub_self, fwdSep_oKEmpty0, fwdSep_oKEmpty1]; split_ifs <;> (unfold R; omega))
  · simp only [SepOk, actWaitP, fwdSep_oVtEmpty_prev]; split_ifs <;> (unfold R; omega)
  · simp only [SepOk, actWaitP]
    have hs : T * N % 2 = 0 ∨ T * N % 2 = 1 := by omega
    rcases hs with h | h <;> (rw [h]; simp only [Nat.sub_zero, Nat.sub_self, fwdSep_oVtEmpty0, fwdSep_oVtEmpty1]; split_ifs <;> (unfold R; omega))
  · simp only [SepOk, actWaitP, fwdSep_oVEmpty_prev]; split_ifs <;> (unfold R; omega)
  · simp only [SepOk, actWaitP]
    have hs : T * N % 2 = 0 ∨ T * N % 2 = 1 := by omega
    rcases hs with h | h <;> (rw [h]; simp only [Nat.sub_zero, Nat.sub_self, fwdSep_oVEmpty0, fwdSep_oVEmpty1]; split_ifs <;> (unfold R; omega))

private theorem sepOk_wg1 {T N : Nat} (hN : 1 ≤ N) :
    ∀ x ∈ wg1Prog true T N, SepOk N x := by
  intro x hx
  unfold wg1Prog actBarSync at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ((rfl | rfl) | (rfl | rfl)) | ⟨k, hk, hxk⟩
  · simp [SepOk]
  · simp [SepOk]
  · simp [SepOk, actContrib, R]
  · simp [SepOk, actContrib, R]
  · unfold wg1Tile actBarSync at hxk
    simp only [ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hxk
    rcases hxk with (((rfl|rfl|rfl|rfl) | rfl) |
      ⟨m, hm, ((((rfl | (rfl|rfl)) | (rfl|rfl|rfl|rfl|rfl)) | rfl) | (rfl|rfl))⟩) |
      ((((rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)) | rfl))
    · simp [SepOk, actWaitP, R]
    · simp only [SepOk, actWaitP, fwdSep_oKFull_b, Nat.mul_mod_left, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [SepOk, actContrib, fwdSep_oWg_head]; omega
    · simp only [SepOk, actWaitP, fwdSep_oWg_head]; omega
    · simp only [SepOk, actContrib, fwdSep_oKEmpty_b]; omega
    -- inner m < N - 1:
    · simp only [SepOk, actWaitP, fwdSep_oKFull_b]
      have hmod : (k * N + m + 1) % N ≠ 0 := by rw [Nat.add_assoc, Nat.mul_add_mod_of_lt (by omega)]; omega
      simp only [beq_eq_false_iff_ne.2 hmod, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; omega
    · simp only [SepOk, fwdSep_oBar9]
      split_ifs with hle
      · have : k = 0 ∧ m = 0 := by
          have : k * (N - 1) + m = 0 := by omega
          have h1 : k * (N - 1) = 0 := by omega
          rcases Nat.mul_eq_zero.1 h1 with rfl | hN1
          · exact ⟨rfl, by omega⟩
          · omega
        rw [this.1, this.2]; simp [R]
      · have hd := divMod_mul_add (a := k) hm
        simp only [Int.toNat_natCast, hd.1, hd.2]; omega
    · simp only [SepOk, fwdSep_oBar9]
      split_ifs with hle
      · have : k = 0 ∧ m = 0 := by
          have : k * (N - 1) + m = 0 := by omega
          have h1 : k * (N - 1) = 0 := by omega
          rcases Nat.mul_eq_zero.1 h1 with rfl | hN1
          · exact ⟨rfl, by omega⟩
          · omega
        rw [this.1, this.2]; simp [R]
      · have hd := divMod_mul_add (a := k) hm
        simp only [Int.toNat_natCast, hd.1, hd.2]; omega
    · simp only [SepOk, actContrib, fwdSep_oWg_inner1 hm]; simp
    · simp only [SepOk, actWaitP, fwdSep_oVtFull_b]; omega
    · simp only [SepOk, actContrib, fwdSep_oWg_inner2 hm]; simp
    · simp only [SepOk, actContrib, fwdSep_oBar10, Int.toNat_natCast]
      have hd := divMod_mul_add (a := k) hm
      rw [hd.1, hd.2]; omega
    · simp only [SepOk, actWaitP, fwdSep_oWg_inner1 hm]; simp
    · simp only [SepOk, actContrib, fwdSep_oKEmpty_b]; unfold R; omega
    · simp only [SepOk, actWaitP, fwdSep_oWg_inner2 hm]; simp
    · simp only [SepOk, actContrib, fwdSep_oVtEmpty_b]; omega
    -- tail:
    · simp only [SepOk, actContrib, fwdSep_oBar8, Int.toNat_natCast]
      have : (k + 1) * N = k * N + (N - 1) + 1 := by rw [Nat.add_mul, one_mul]; omega
      rw [this]; unfold R; omega
    · simp only [SepOk, actWaitP, fwdSep_oVtFull_b]; omega
    · simp only [SepOk, actContrib, fwdSep_oWg_tail hN]; omega
    · simp only [SepOk, actWaitP, fwdSep_oWg_tail hN]; omega
    · simp only [SepOk, actContrib, fwdSep_oVtEmpty_b]; omega
    · simp only [SepOk, fwdSep_oBar1_even]; omega
    · simp only [SepOk, fwdSep_oBar1_even]; omega
    · simp only [SepOk, actContrib, fwdSep_oBar1_odd]; omega

private theorem sepOk_wg2 {T N : Nat} (hN : 1 ≤ N) :
    ∀ x ∈ wg2Prog true true true T N, SepOk N x := by
  intro x hx
  unfold wg2Prog actBarSync at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ((rfl | rfl) | rfl) | ⟨k, hk, hxk⟩
  · simp [SepOk]
  · simp [SepOk]
  · simp [SepOk, actContrib, R]
  · unfold wg2Tile actBarSync at hxk
    simp only [ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hxk
    rcases hxk with (((rfl|rfl|rfl|rfl) | rfl) |
      ⟨m, hm, ((((rfl|rfl) | (rfl|rfl|rfl|rfl)) | rfl) | (rfl|rfl))⟩) |
      ((((((rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)) | rfl) | (rfl|rfl)) | rfl))
    · simp [SepOk, actWaitP, R]
    · simp only [SepOk, actWaitP, fwdSep_oKFull_b, Nat.mul_mod_left, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [SepOk, actContrib, fwdSep_oWg_head]; omega
    · simp only [SepOk, actWaitP, fwdSep_oWg_head]; omega
    · simp only [SepOk, actContrib, fwdSep_oKEmpty_b]; omega
    -- inner m < N - 1:
    · simp only [SepOk, fwdSep_oBar10, Int.toNat_natCast]
      have hd := divMod_mul_add (a := k) hm
      rw [hd.1, hd.2]; omega
    · simp only [SepOk, fwdSep_oBar10, Int.toNat_natCast]
      have hd := divMod_mul_add (a := k) hm
      rw [hd.1, hd.2]; omega
    · simp only [SepOk, actContrib, fwdSep_oWg_inner1 hm]; simp
    · simp only [SepOk, actContrib, fwdSep_oWg_inner2 hm]; simp
    · -- barArrive 9 (rBar + 1) at R (k*N+m) + 810
      simp only [SepOk, actContrib, fwdSep_oBar9]
      have hpos : ¬ (((k * (N - 1) + m : Nat) : ℤ) + 1 ≤ 0) := by omega
      simp only [hpos, ↓reduceIte]
      have htn : (((k * (N - 1) + m : Nat) : ℤ) + 1).toNat = k * (N - 1) + m + 1 := by omega
      rw [htn]
      by_cases hm' : m + 1 < N - 1
      · have hd := divMod_mul_add (a := k) hm'
        simp only [Nat.add_assoc, hd.1, hd.2]; omega
      · have hmEq : m + 1 = N - 1 := by omega
        have heq : k * (N - 1) + m + 1 = (k + 1) * (N - 1) := by rw [Nat.add_mul, one_mul]; omega
        rw [heq, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
        have hstep : (k + 1) * N = k * N + m + 2 := by rw [Nat.add_mul, one_mul]; omega
        rw [Nat.add_zero, hstep]; unfold R; omega
    · simp only [SepOk, actWaitP, fwdSep_oWg_inner1 hm]; simp
    · simp only [SepOk, actContrib, fwdSep_oKEmpty_b]; unfold R; omega
    · simp only [SepOk, actWaitP, fwdSep_oWg_inner2 hm]; simp
    · simp only [SepOk, actContrib, fwdSep_oVtEmpty_b]; omega
    -- tail:
    · simp only [SepOk, actContrib, fwdSep_oBar8, Int.toNat_natCast]
      have : (k + 1) * N = k * N + (N - 1) + 1 := by rw [Nat.add_mul, one_mul]; omega
      rw [this]; unfold R; omega
    · simp only [SepOk, actWaitP, fwdSep_oVtFull_b]; omega
    · simp only [SepOk, actContrib, fwdSep_oWg_tail hN]; omega
    · simp only [SepOk, actWaitP, fwdSep_oWg_tail hN]; omega
    · simp only [SepOk, actContrib, fwdSep_oVtEmpty_b]; omega
    · simp only [SepOk, fwdSep_oBar1_even]; omega
    · simp only [SepOk, fwdSep_oBar1_even]; omega
    · simp only [SepOk, actContrib, fwdSep_oBar1_odd]; omega
    · simp only [SepOk, fwdSep_oBar1_odd]; omega
    · simp only [SepOk, fwdSep_oBar1_odd]; omega
    · simp only [SepOk, actContrib, fwdSep_oBarO, show ¬ ((k : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]; omega

theorem fwd2D_noCircularWait {T N : Nat} (hN : 1 ≤ N) (hT : T < 4294967296) (hNb : N < 4294967296) :
    (fwd2DModel T N).NoCircularWait (fwd2DPlan T N) := by
  refine noCircularWait_of_ranked (thsR := allThreadsR T N) (fun _ => rfl)
    (fun t i hi => by simp [fwd2DPlan, List.getElem?_eq_getElem hi])
    (fwdSep N) (allThreadsR_mono hN) ?_
  intro t x hx
  have hmem : (allThreadsR T N)[t.1]'t.2 ∈ (allThreadsR T N).toList := by
    rw [← Array.getElem_toList]; exact List.getElem_mem _
  have hlist : (allThreadsR T N).toList =
      (List.range 384).map (ctaThreadProg T N) ++ (List.range T).flatMap (copyThreadsTile N) := rfl
  rw [hlist] at hmem
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hmem
  rcases hmem with ⟨tid, _, heq⟩ | ⟨k, hk, hcp⟩
  · rw [← heq] at hx; unfold ctaThreadProg at hx
    split_ifs at hx
    · exact sepOk_prod0 hN hT hNb x hx
    · refine sepOk_prod0 hN hT hNb x ?_
      unfold prodW0Prog at hx; unfold prod0Prog
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (h | ⟨k, hk, hxk⟩) | rfl
      · left; left; exact h
      · left; right; exact ⟨k, hk, prodW0Tile_sub N k x hxk⟩
      · right; left; rfl
    · refine sepOk_prod0 hN hT hNb x ?_
      unfold prodRestProg at hx; unfold prod0Prog
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (h | ⟨k, hk, hxk⟩) | rfl
      · left; left; exact h
      · left; right; exact ⟨k, hk, prodRestTile_sub N k x hxk⟩
      · right; left; rfl
    · exact sepOk_wg1 (T := T) hN x hx
    · refine sepOk_wg1 (T := T) hN x ?_
      unfold wg1Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg1Tile_false_sub N k x hxk⟩
    · refine sepOk_wg2 (T := T) hN x ?_
      unfold wg2Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg2Tile_sub true false false N k x hxk⟩
    · refine sepOk_wg2 (T := T) hN x ?_
      unfold wg2Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg2Tile_sub false false false N k x hxk⟩
    · refine sepOk_wg2 (T := T) hN x ?_
      unfold wg2Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg2Tile_sub false true true N k x hxk⟩
    · refine sepOk_wg2 (T := T) hN x ?_
      unfold wg2Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg2Tile_sub false true false N k x hxk⟩
  · unfold copyThreadsTile at hcp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hcp
    rcases hcp with (h | h | h) | ⟨m, hm, (h | h)⟩ <;> rw [h] at hx <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with rfl | rfl
      · simp only [SepOk, actWaitP]; rw [fwdSep_slotV0 (by omega)]; omega
      · simp only [SepOk, actContrib, fwdSep_oVFull_b]; omega
    · rcases hx with rfl | rfl
      · simp only [SepOk, actWaitP]; rw [fwdSep_slotK0 (by omega)]; omega
      · simp only [SepOk, actContrib, fwdSep_oKFull_b, Nat.mul_mod_left, beq_self_eq_true, ↓reduceIte]; omega
    · rcases hx with rfl | rfl
      · simp only [SepOk, actWaitP]; rw [fwdSep_slotQ (by omega)]; omega
      · simp [SepOk, actContrib, R]
    · rcases hx with rfl | rfl
      · simp only [SepOk, actWaitP]; rw [fwdSep_slotV1 (by omega)]; omega
      · simp only [SepOk, actContrib, fwdSep_oVFull_b]; unfold R; omega
    · rcases hx with rfl | rfl
      · simp only [SepOk, actWaitP]; rw [fwdSep_slotK1 (by omega)]; omega
      · simp only [SepOk, actContrib, fwdSep_oKFull_b]
        have hmod : (k * N + m + 1) % N ≠ 0 := by rw [Nat.add_assoc, Nat.mul_add_mod_of_lt (by omega)]; omega
        simp only [beq_eq_false_iff_ne.2 hmod, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; omega

/-! ## 7. `Enough` and `Exact.need_pos` / `Exact.contrib` -/

@[simp] theorem fwd2DPhases_oBar0 (T N : Nat) : fwd2DPhases T N oBar0 = 1 := rfl
@[simp] theorem fwd2DPhases_oBar1 (T N : Nat) : fwd2DPhases T N oBar1 = 2 * T := rfl
@[simp] theorem fwd2DPhases_oBar2 (T N : Nat) : fwd2DPhases T N oBar2 = T * N := rfl
@[simp] theorem fwd2DPhases_oBar8 (T N : Nat) : fwd2DPhases T N oBar8 = T := rfl
@[simp] theorem fwd2DPhases_oBar9 (T N : Nat) : fwd2DPhases T N oBar9 = T * (N - 1) := rfl
@[simp] theorem fwd2DPhases_oBar10 (T N : Nat) : fwd2DPhases T N oBar10 = T * (N - 1) := rfl
@[simp] theorem fwd2DPhases_oQFull (T N : Nat) : fwd2DPhases T N oQFull = T := rfl
@[simp] theorem fwd2DPhases_oBarO (T N : Nat) : fwd2DPhases T N oBarO = T := rfl
@[simp] theorem fwd2DPhases_oVFull0 (T N : Nat) : fwd2DPhases T N (oVFull 0) = stagePhases (T * N) 0 := rfl
@[simp] theorem fwd2DPhases_oVFull1 (T N : Nat) : fwd2DPhases T N (oVFull 1) = stagePhases (T * N) 1 := rfl
@[simp] theorem fwd2DPhases_oVEmpty0 (T N : Nat) : fwd2DPhases T N (oVEmpty 0) = stagePhases (T * N) 0 := rfl
@[simp] theorem fwd2DPhases_oVEmpty1 (T N : Nat) : fwd2DPhases T N (oVEmpty 1) = stagePhases (T * N) 1 := rfl
@[simp] theorem fwd2DPhases_oKFull0 (T N : Nat) : fwd2DPhases T N (oKFull 0) = stagePhases (T * N) 0 := rfl
@[simp] theorem fwd2DPhases_oKFull1 (T N : Nat) : fwd2DPhases T N (oKFull 1) = stagePhases (T * N) 1 := rfl
@[simp] theorem fwd2DPhases_oKEmpty0 (T N : Nat) : fwd2DPhases T N (oKEmpty 0) = stagePhases (T * N) 0 := rfl
@[simp] theorem fwd2DPhases_oKEmpty1 (T N : Nat) : fwd2DPhases T N (oKEmpty 1) = stagePhases (T * N) 1 := rfl
@[simp] theorem fwd2DPhases_oVtFull0 (T N : Nat) : fwd2DPhases T N (oVtFull 0) = stagePhases (T * N) 0 := rfl
@[simp] theorem fwd2DPhases_oVtFull1 (T N : Nat) : fwd2DPhases T N (oVtFull 1) = stagePhases (T * N) 1 := rfl
@[simp] theorem fwd2DPhases_oVtEmpty0 (T N : Nat) : fwd2DPhases T N (oVtEmpty 0) = stagePhases (T * N) 0 := rfl
@[simp] theorem fwd2DPhases_oVtEmpty1 (T N : Nat) : fwd2DPhases T N (oVtEmpty 1) = stagePhases (T * N) 1 := rfl

private theorem fwd2DPhases_oCopy (T N slot : Nat) :
    fwd2DPhases T N (oCopy slot) =
      if (∃ k < T, oCopy slot = oCopy (slotV0 k) ∨ oCopy slot = oCopy (slotK0 k) ∨ oCopy slot = oCopy (slotQ k)) ∨
         (∃ k < T, ∃ m < N - 1, oCopy slot = oCopy (slotV1 k m) ∨ oCopy slot = oCopy (slotK1 k m)) then 1 else 0 := by
  unfold fwd2DPhases oCopy
  have hmod : (5 * (2 * slot) + 2) % 5 = 2 := by omega
  have hne : ∀ x, x % 5 ≠ 2 → (5 * (2 * slot) + 2 == x) = false := fun x hx => by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hne oBar0 (by decide), hne oBar1 (by decide), hne oBar2 (by decide), hne oBar8 (by decide),
    hne oBar9 (by decide), hne oBar10 (by decide), hne oQFull (by decide), hne oBarO (by decide),
    hne (oVFull 0) (by decide), hne (oVFull 1) (by decide), hne (oVEmpty 0) (by decide), hne (oVEmpty 1) (by decide),
    hne (oKFull 0) (by decide), hne (oKFull 1) (by decide), hne (oKEmpty 0) (by decide), hne (oKEmpty 1) (by decide),
    hne (oVtFull 0) (by decide), hne (oVtFull 1) (by decide), hne (oVtEmpty 0) (by decide), hne (oVtEmpty 1) (by decide),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, hmod, beq_self_eq_true]

private theorem fwd2DPhases_oWg (T N w idx : Nat) :
    fwd2DPhases T N (oWg w idx) =
      if ∃ i < 2 * (T * N), oWg w idx = oWg 1 i ∨ oWg w idx = oWg 2 i then 1 else 0 := by
  unfold fwd2DPhases oWg
  have hmod : (5 * Nat.pair w idx + 3) % 5 = 3 := by omega
  have hne : ∀ x, x % 5 ≠ 3 → (5 * Nat.pair w idx + 3 == x) = false := fun x hx => by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hne oBar0 (by decide), hne oBar1 (by decide), hne oBar2 (by decide), hne oBar8 (by decide),
    hne oBar9 (by decide), hne oBar10 (by decide), hne oQFull (by decide), hne oBarO (by decide),
    hne (oVFull 0) (by decide), hne (oVFull 1) (by decide), hne (oVEmpty 0) (by decide), hne (oVEmpty 1) (by decide),
    hne (oKFull 0) (by decide), hne (oKFull 1) (by decide), hne (oKEmpty 0) (by decide), hne (oKEmpty 1) (by decide),
    hne (oVtFull 0) (by decide), hne (oVtFull 1) (by decide), hne (oVtEmpty 0) (by decide), hne (oVtEmpty 1) (by decide),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, hmod, show (3 == 2) = false from rfl, beq_self_eq_true]

private theorem fwd2DPhases_oWg1 {T N idx : Nat} (h : idx < 2 * (T * N)) :
    fwd2DPhases T N (oWg 1 idx) = 1 := by
  rw [fwd2DPhases_oWg]; exact ite_eq_left ⟨idx, h, Or.inl rfl⟩

private theorem fwd2DPhases_oWg2 {T N idx : Nat} (h : idx < 2 * (T * N)) :
    fwd2DPhases T N (oWg 2 idx) = 1 := by
  rw [fwd2DPhases_oWg]; exact ite_eq_left ⟨idx, h, Or.inr rfl⟩

private theorem fwd2DPhases_slotV0 {T N k : Nat} (hk : k < T) :
    fwd2DPhases T N (oCopy (slotV0 k)) = 1 := by
  rw [fwd2DPhases_oCopy]; exact if_pos (Or.inl ⟨k, hk, Or.inl rfl⟩)

private theorem fwd2DPhases_slotK0 {T N k : Nat} (hk : k < T) :
    fwd2DPhases T N (oCopy (slotK0 k)) = 1 := by
  rw [fwd2DPhases_oCopy]; exact if_pos (Or.inl ⟨k, hk, Or.inr (Or.inl rfl)⟩)

private theorem fwd2DPhases_slotQ {T N k : Nat} (hk : k < T) :
    fwd2DPhases T N (oCopy (slotQ k)) = 1 := by
  rw [fwd2DPhases_oCopy]; exact if_pos (Or.inl ⟨k, hk, Or.inr (Or.inr rfl)⟩)

private theorem fwd2DPhases_slotV1 {T N k m : Nat} (hk : k < T) (hm : m < N - 1) :
    fwd2DPhases T N (oCopy (slotV1 k m)) = 1 := by
  rw [fwd2DPhases_oCopy]; exact if_pos (Or.inr ⟨k, hk, m, hm, Or.inl rfl⟩)

private theorem fwd2DPhases_slotK1 {T N k m : Nat} (hk : k < T) (hm : m < N - 1) :
    fwd2DPhases T N (oCopy (slotK1 k m)) = 1 := by
  rw [fwd2DPhases_oCopy]; exact if_pos (Or.inr ⟨k, hk, m, hm, Or.inr rfl⟩)

@[simp] private theorem fwd2DPhases_oVEmpty_mod (T N b : Nat) :
    fwd2DPhases T N (oVEmpty (b % 2)) = stagePhases (T * N) (b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

@[simp] private theorem fwd2DPhases_oVFull_mod (T N b : Nat) :
    fwd2DPhases T N (oVFull (b % 2)) = stagePhases (T * N) (b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

@[simp] private theorem fwd2DPhases_oKEmpty_mod (T N b : Nat) :
    fwd2DPhases T N (oKEmpty (b % 2)) = stagePhases (T * N) (b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

@[simp] private theorem fwd2DPhases_oKFull_mod (T N b : Nat) :
    fwd2DPhases T N (oKFull (b % 2)) = stagePhases (T * N) (b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

@[simp] private theorem fwd2DPhases_oVtEmpty_mod (T N b : Nat) :
    fwd2DPhases T N (oVtEmpty (b % 2)) = stagePhases (T * N) (b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

@[simp] private theorem fwd2DPhases_oVtFull_mod (T N b : Nat) :
    fwd2DPhases T N (oVtFull (b % 2)) = stagePhases (T * N) (b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

@[simp] private theorem fwd2DPhases_oKEmpty_oth (T N b : Nat) :
    fwd2DPhases T N (oKEmpty (1 - b % 2)) = stagePhases (T * N) (1 - b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

@[simp] private theorem fwd2DPhases_oVtEmpty_oth (T N b : Nat) :
    fwd2DPhases T N (oVtEmpty (1 - b % 2)) = stagePhases (T * N) (1 - b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

@[simp] private theorem fwd2DPhases_oVEmpty_oth (T N b : Nat) :
    fwd2DPhases T N (oVEmpty (1 - b % 2)) = stagePhases (T * N) (1 - b % 2) := by
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

private theorem fwd2DPhases_stage_lt {B b : Nat} (hb : b < B) :
    ((b / 2 : Nat) : ℤ) < (stagePhases B (b % 2) : ℤ) := by
  unfold stagePhases; omega

private theorem fwd2DPhases_stage_prev_lt {B b : Nat} (hb : b ≤ B) :
    ((b / 2 : Nat) : ℤ) - 1 < (stagePhases B (b % 2) : ℤ) := by
  unfold stagePhases; omega

private theorem fwd2DPhases_stage_oth_lt (B : Nat) :
    (((B + 1) / 2 : Nat) : ℤ) - 1 < (stagePhases B (1 - B % 2) : ℤ) := by
  unfold stagePhases; omega

private theorem b_lt_TN {T N k m : Nat} (hk : k < T) (hm : m < N) : k * N + m < T * N := by
  have h1 : (k + 1) * N ≤ T * N := Nat.mul_le_mul_right N hk
  rw [Nat.add_mul, one_mul] at h1; omega

private theorem bar9_lt {T N k m : Nat} (hk : k < T) (hm : m < N - 1) : k * (N - 1) + m < T * (N - 1) := by
  have h1 : (k + 1) * (N - 1) ≤ T * (N - 1) := Nat.mul_le_mul_right (N - 1) hk
  rw [Nat.add_mul, one_mul] at h1; omega

def BoundsOk (T N : Nat) (x : RAct) : Prop :=
  match x.1 with
  | .contrib o a => 0 < a ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ fwd2DPhases T N o
  | .waitParity o _ => x.2.1 < fwd2DPhases T N o
  | .waitRound o => x.2.1 < fwd2DPhases T N o

private theorem boundsOk_prod0 {T N : Nat} (hN : 1 ≤ N) : ∀ x ∈ prod0Prog T N, BoundsOk T N x := by
  intro x hx
  unfold prod0Prog actBarSync at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ((rfl | rfl) | ⟨k, hk, hxk⟩) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [BoundsOk]
  · simp [BoundsOk]
  · have hb0 : k * N < T * N := by simpa using b_lt_TN hk (m := 0) (by omega)
    have hbL : k * N + (N - 1) < T * N := b_lt_TN hk (by omega)
    unfold prod0Tile actBarSync at hxk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hxk
    rcases hxk with (((((rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)) | (rfl|rfl|rfl))) |
      ⟨m, hm, ((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)) | rfl⟩) |
      (((rfl|rfl|rfl) | (rfl|rfl)) | rfl)
    · simp only [BoundsOk, actWaitP, fwd2DPhases_oVEmpty_mod]; exact fwd2DPhases_stage_prev_lt (by omega)
    · simp only [BoundsOk, actContrib, fwd2DPhases_oVFull_mod]; have := fwd2DPhases_stage_lt hb0; omega
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_slotV0 hk]; omega
    · simp only [BoundsOk, actWaitP, fwd2DPhases_oKEmpty_mod]; exact fwd2DPhases_stage_prev_lt (by omega)
    · simp only [BoundsOk, actContrib, fwd2DPhases_oKFull_mod]; have := fwd2DPhases_stage_lt hb0; omega
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_slotK0 hk]; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk, actContrib]; omega
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_slotQ hk]; omega
    · simp [BoundsOk, actWaitP]; omega
    -- inner m < N - 1:
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actWaitP, fwd2DPhases_oVEmpty_mod]; exact fwd2DPhases_stage_prev_lt (by omega)
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actContrib, fwd2DPhases_oVFull_mod]; have := fwd2DPhases_stage_lt hbn; omega
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_slotV1 hk hm]; omega
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actWaitP, fwd2DPhases_oKEmpty_mod]; exact fwd2DPhases_stage_prev_lt (by omega)
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actContrib, fwd2DPhases_oKFull_mod]; have := fwd2DPhases_stage_lt hbn; omega
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_slotK1 hk hm]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actWaitP, fwd2DPhases_oVFull_mod]; exact fwd2DPhases_stage_lt hb
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actWaitP, fwd2DPhases_oVtEmpty_mod]; exact fwd2DPhases_stage_prev_lt (by omega)
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actContrib, fwd2DPhases_oVtFull_mod]; have := fwd2DPhases_stage_lt hb; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega); simp [BoundsOk]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega); simp [BoundsOk]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actContrib, fwd2DPhases_oVEmpty_mod]; have := fwd2DPhases_stage_lt hb; omega
    -- tail:
    · simp only [BoundsOk, actWaitP, fwd2DPhases_oVFull_mod]; exact fwd2DPhases_stage_lt hbL
    · simp only [BoundsOk, actWaitP, fwd2DPhases_oVtEmpty_mod]; exact fwd2DPhases_stage_prev_lt (by omega)
    · simp only [BoundsOk, actContrib, fwd2DPhases_oVtFull_mod]; have := fwd2DPhases_stage_lt hbL; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk]; omega
    · simp only [BoundsOk, actContrib, fwd2DPhases_oVEmpty_mod]; have := fwd2DPhases_stage_lt hbL; omega
  -- post-loop drain:
  · simp [BoundsOk, actWaitP]
  · simp only [BoundsOk, actWaitP, fwd2DPhases_oKEmpty_mod]; exact fwd2DPhases_stage_prev_lt (le_refl _)
  · simp only [BoundsOk, actWaitP, fwd2DPhases_oKEmpty_oth]; exact fwd2DPhases_stage_oth_lt (T * N)
  · simp only [BoundsOk, actWaitP, fwd2DPhases_oVtEmpty_mod]; exact fwd2DPhases_stage_prev_lt (le_refl _)
  · simp only [BoundsOk, actWaitP, fwd2DPhases_oVtEmpty_oth]; exact fwd2DPhases_stage_oth_lt (T * N)
  · simp only [BoundsOk, actWaitP, fwd2DPhases_oVEmpty_mod]; exact fwd2DPhases_stage_prev_lt (le_refl _)
  · simp only [BoundsOk, actWaitP, fwd2DPhases_oVEmpty_oth]; exact fwd2DPhases_stage_oth_lt (T * N)

private theorem boundsOk_wg1 {T N : Nat} (hN : 1 ≤ N) : ∀ x ∈ wg1Prog true T N, BoundsOk T N x := by
  intro x hx
  unfold wg1Prog actBarSync at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ((rfl | rfl) | (rfl | rfl)) | ⟨k, hk, hxk⟩
  · simp [BoundsOk]
  · simp [BoundsOk]
  · simp [BoundsOk, actContrib]
  · simp [BoundsOk, actContrib]; exact Nat.cast_nonneg _
  · have hb0 : k * N < T * N := by simpa using b_lt_TN hk (m := 0) (by omega)
    have hbL : k * N + (N - 1) < T * N := b_lt_TN hk (by omega)
    unfold wg1Tile actBarSync at hxk
    simp only [ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hxk
    rcases hxk with (((rfl|rfl|rfl|rfl) | rfl) |
      ⟨m, hm, ((((rfl | (rfl|rfl)) | (rfl|rfl|rfl|rfl|rfl)) | rfl) | (rfl|rfl))⟩) |
      ((((rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)) | rfl))
    · simp [BoundsOk, actWaitP]; omega
    · simp only [BoundsOk, actWaitP, fwd2DPhases_oKFull_mod]; exact fwd2DPhases_stage_lt hb0
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_oWg1 (by omega)]; omega
    · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_oWg1 (by omega)]; omega
    · simp only [BoundsOk, actContrib, fwd2DPhases_oKEmpty_mod]; have := fwd2DPhases_stage_lt hb0; omega
    -- inner m < N - 1:
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actWaitP, fwd2DPhases_oKFull_mod]; exact fwd2DPhases_stage_lt hbn
    · have hr := bar9_lt hk hm; simp [BoundsOk]; omega
    · have hr := bar9_lt hk hm; simp [BoundsOk]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actContrib]; rw [fwd2DPhases_oWg1 (by omega)]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actWaitP, fwd2DPhases_oVtFull_mod]; exact fwd2DPhases_stage_lt hb
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actContrib]; rw [fwd2DPhases_oWg1 (by omega)]; omega
    · have hr := bar9_lt hk hm; simp [BoundsOk, actContrib]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_oWg1 (by omega)]; omega
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actContrib, fwd2DPhases_oKEmpty_mod]; have := fwd2DPhases_stage_lt hbn; omega
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_oWg1 (by omega)]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actContrib, fwd2DPhases_oVtEmpty_mod]; have := fwd2DPhases_stage_lt hb; omega
    -- tail:
    · simp [BoundsOk, actContrib]; omega
    · simp only [BoundsOk, actWaitP, fwd2DPhases_oVtFull_mod]; exact fwd2DPhases_stage_lt hbL
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_oWg1 (by omega)]; omega
    · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_oWg1 (by omega)]; omega
    · simp only [BoundsOk, actContrib, fwd2DPhases_oVtEmpty_mod]; have := fwd2DPhases_stage_lt hbL; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk, actContrib]; omega

private theorem boundsOk_wg2 {T N : Nat} (hN : 1 ≤ N) : ∀ x ∈ wg2Prog true true true T N, BoundsOk T N x := by
  intro x hx
  unfold wg2Prog actBarSync at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ((rfl | rfl) | rfl) | ⟨k, hk, hxk⟩
  · simp [BoundsOk]
  · simp [BoundsOk]
  · simp [BoundsOk, actContrib]
  · have hb0 : k * N < T * N := by simpa using b_lt_TN hk (m := 0) (by omega)
    have hbL : k * N + (N - 1) < T * N := b_lt_TN hk (by omega)
    unfold wg2Tile actBarSync at hxk
    simp only [ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hxk
    rcases hxk with (((rfl|rfl|rfl|rfl) | rfl) |
      ⟨m, hm, ((((rfl|rfl) | (rfl|rfl|rfl|rfl)) | rfl) | (rfl|rfl))⟩) |
      ((((((rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)) | rfl) | (rfl|rfl)) | rfl))
    · simp [BoundsOk, actWaitP]; omega
    · simp only [BoundsOk, actWaitP, fwd2DPhases_oKFull_mod]; exact fwd2DPhases_stage_lt hb0
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_oWg2 (by omega)]; omega
    · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_oWg2 (by omega)]; omega
    · simp only [BoundsOk, actContrib, fwd2DPhases_oKEmpty_mod]; have := fwd2DPhases_stage_lt hb0; omega
    -- inner m < N - 1:
    · have hr := bar9_lt hk hm; simp [BoundsOk]; omega
    · have hr := bar9_lt hk hm; simp [BoundsOk]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actContrib]; rw [fwd2DPhases_oWg2 (by omega)]; omega
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actContrib]; rw [fwd2DPhases_oWg2 (by omega)]; omega
    · have hr := bar9_lt hk hm; simp [BoundsOk, actContrib]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_oWg2 (by omega)]; omega
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actContrib, fwd2DPhases_oKEmpty_mod]; have := fwd2DPhases_stage_lt hbn; omega
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_oWg2 (by omega)]; omega
    · have hb : k * N + m < T * N := b_lt_TN hk (by omega)
      simp only [BoundsOk, actContrib, fwd2DPhases_oVtEmpty_mod]; have := fwd2DPhases_stage_lt hb; omega
    -- tail:
    · simp [BoundsOk, actContrib]; omega
    · simp only [BoundsOk, actWaitP, fwd2DPhases_oVtFull_mod]; exact fwd2DPhases_stage_lt hbL
    · simp only [BoundsOk, actContrib]; rw [fwd2DPhases_oWg2 (by omega)]; omega
    · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_oWg2 (by omega)]; omega
    · simp only [BoundsOk, actContrib, fwd2DPhases_oVtEmpty_mod]; have := fwd2DPhases_stage_lt hbL; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk, actContrib]; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk]; omega
    · simp [BoundsOk, actContrib]; omega

private theorem boundsOk_all {T N : Nat} (hN : 1 ≤ N) :
    ∀ t : Fin (allThreadsR T N).size, ∀ x ∈ (allThreadsR T N)[t.1]'t.2, BoundsOk T N x := by
  intro t x hx
  have hmem : (allThreadsR T N)[t.1]'t.2 ∈ (allThreadsR T N).toList := by
    rw [← Array.getElem_toList]; exact List.getElem_mem _
  have hlist : (allThreadsR T N).toList =
      (List.range 384).map (ctaThreadProg T N) ++ (List.range T).flatMap (copyThreadsTile N) := rfl
  rw [hlist] at hmem
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hmem
  rcases hmem with ⟨tid, _, heq⟩ | ⟨k, hk, hcp⟩
  · rw [← heq] at hx; unfold ctaThreadProg at hx
    split_ifs at hx
    · exact boundsOk_prod0 hN x hx
    · refine boundsOk_prod0 hN x ?_
      unfold prodW0Prog at hx; unfold prod0Prog
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (h | ⟨k, hk, hxk⟩) | rfl
      · left; left; exact h
      · left; right; exact ⟨k, hk, prodW0Tile_sub N k x hxk⟩
      · right; left; rfl
    · refine boundsOk_prod0 hN x ?_
      unfold prodRestProg at hx; unfold prod0Prog
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (h | ⟨k, hk, hxk⟩) | rfl
      · left; left; exact h
      · left; right; exact ⟨k, hk, prodRestTile_sub N k x hxk⟩
      · right; left; rfl
    · exact boundsOk_wg1 hN x hx
    · refine boundsOk_wg1 hN x ?_
      unfold wg1Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg1Tile_false_sub N k x hxk⟩
    · refine boundsOk_wg2 hN x ?_
      unfold wg2Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg2Tile_sub true false false N k x hxk⟩
    · refine boundsOk_wg2 hN x ?_
      unfold wg2Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg2Tile_sub false false false N k x hxk⟩
    · refine boundsOk_wg2 hN x ?_
      unfold wg2Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg2Tile_sub false true true N k x hxk⟩
    · refine boundsOk_wg2 hN x ?_
      unfold wg2Prog at hx ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx ⊢
      rcases hx with h | ⟨k, hk, hxk⟩
      · left; exact h
      · right; exact ⟨k, hk, wg2Tile_sub false true false N k x hxk⟩
  · have hb0 : k * N < T * N := by simpa using b_lt_TN hk (m := 0) (by omega)
    unfold copyThreadsTile at hcp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hcp
    rcases hcp with (h | h | h) | ⟨m, hm, (h | h)⟩ <;> rw [h] at hx <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with rfl | rfl
      · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_slotV0 hk]; omega
      · simp only [BoundsOk, actContrib, fwd2DPhases_oVFull_mod]; have := fwd2DPhases_stage_lt hb0; omega
    · rcases hx with rfl | rfl
      · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_slotK0 hk]; omega
      · simp only [BoundsOk, actContrib, fwd2DPhases_oKFull_mod]; have := fwd2DPhases_stage_lt hb0; omega
    · rcases hx with rfl | rfl
      · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_slotQ hk]; omega
      · simp [BoundsOk, actContrib]; omega
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      rcases hx with rfl | rfl
      · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_slotV1 hk hm]; omega
      · simp only [BoundsOk, actContrib, fwd2DPhases_oVFull_mod]; have := fwd2DPhases_stage_lt hbn; omega
    · have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (m := m + 1) (by omega); omega
      rcases hx with rfl | rfl
      · simp only [BoundsOk, actWaitP]; rw [fwd2DPhases_slotK1 hk hm]; omega
      · simp only [BoundsOk, actContrib, fwd2DPhases_oKFull_mod]; have := fwd2DPhases_stage_lt hbn; omega

theorem fwd2D_enough {T N : Nat} (hN : 1 ≤ N) : (fwd2DModel T N).Enough (fwd2DPlan T N) := by
  intro o ⟨t, i⟩ hw
  have hact : (fwd2DModel T N).act t i = (((allThreadsR T N)[t.1]'t.2)[i]?).map (·.1) := by
    simp [SyncModel.act, fwd2DModel]
  rcases hget : ((allThreadsR T N)[t.1]'t.2)[i]? with _ | x
  · simp [SyncModel.waitObj?, SyncModel.actAt, hact, hget] at hw
  · have hxmem : x ∈ (allThreadsR T N)[t.1]'t.2 := List.mem_of_getElem? hget
    have hb := boundsOk_all hN t x hxmem
    have hnum : (fwd2DPlan T N).num (t, i) = x.2.1 := by simp [fwd2DPlan, hget]
    rw [hnum]
    simp only [SyncModel.waitObj?, SyncModel.actAt, hact, hget, Option.map_some] at hw
    unfold BoundsOk at hb
    cases hx1 : x.1 <;> simp only [hx1] at hw hb
    · cases hw
    · cases hw; exact hb
    · cases hw; exact hb

theorem fwd2D_need_pos (T N o J : Nat) : 0 < (fwd2DModel T N).need o J := by
  show 0 < fwd2DNeed o J
  unfold fwd2DNeed
  by_cases h1 : (o == oBar0) = true; · simp [h1]
  simp only [h1, ↓reduceIte]
  by_cases h2 : (o == oBar1) = true; · simp only [h2, ↓reduceIte]; split_ifs <;> omega
  simp only [h2, ↓reduceIte]
  by_cases h3 : (o == oBar2) = true; · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : (o == oBar8) = true; · simp [h4]
  simp only [h4, ↓reduceIte]
  by_cases h5 : (o == oBar9) = true; · simp [h5]
  simp only [h5, ↓reduceIte]
  by_cases h6 : (o == oBar10) = true; · simp [h6]
  simp only [h6, ↓reduceIte]
  by_cases h7 : (o == oQFull) = true; · simp [h7]
  simp only [h7, ↓reduceIte]
  by_cases h8 : (o == oBarO) = true; · simp [h8]
  simp only [h8, ↓reduceIte]
  by_cases h9 : (o == oKFull 0 || o == oKFull 1) = true; · simp [h9]
  simp only [h9, ↓reduceIte]
  by_cases h10 : (o == oKEmpty 0 || o == oKEmpty 1) = true; · simp [h10]
  simp only [h10, ↓reduceIte]
  by_cases h11 : (o == oVtFull 0 || o == oVtFull 1) = true; · simp [h11]
  simp only [h11, ↓reduceIte]
  by_cases h12 : (o == oVtEmpty 0 || o == oVtEmpty 1) = true; · simp [h12]
  simp only [h12, ↓reduceIte]
  by_cases h13 : (o == oVFull 0 || o == oVFull 1) = true; · simp [h13]
  simp only [h13, ↓reduceIte]
  by_cases h14 : (o == oVEmpty 0 || o == oVEmpty 1) = true; · simp [h14]
  simp only [h14, ↓reduceIte]
  by_cases h15 : (o % 5 == 3) = true; · simp [h15]
  simp [h15]

theorem fwd2D_exact_contrib {T N : Nat} (hN : 1 ≤ N) :
    ∀ o e, (fwd2DModel T N).contribObj? e = some o →
      0 < (fwd2DModel T N).amount e ∧ 0 ≤ (fwd2DPlan T N).num e ∧
      (fwd2DPlan T N).num e ≤ (fwd2DPlan T N).phases o := by
  intro o ⟨t, i⟩ hc
  have hact : (fwd2DModel T N).act t i = (((allThreadsR T N)[t.1]'t.2)[i]?).map (·.1) := by
    simp [SyncModel.act, fwd2DModel]
  rcases hget : ((allThreadsR T N)[t.1]'t.2)[i]? with _ | x
  · simp [SyncModel.contribObj?, SyncModel.actAt, hact, hget] at hc
  · have hxmem : x ∈ (allThreadsR T N)[t.1]'t.2 := List.mem_of_getElem? hget
    have hb := boundsOk_all hN t x hxmem
    have hnum : (fwd2DPlan T N).num (t, i) = x.2.1 := by simp [fwd2DPlan, hget]
    simp only [SyncModel.contribObj?, SyncModel.actAt, SyncModel.amount, hact, hget, Option.map_some] at hc ⊢
    unfold BoundsOk at hb
    cases hx1 : x.1 <;> simp only [hx1] at hc hb ⊢
    · cases hc; rw [hnum]; exact hb
    · cases hc
    · cases hc

/-! ## 8. Exact Contribution Sums (`Exact.sum` and `Exact.rest`) -/

section ExactSum
open Classical

def rContrib (o : Nat) (J : ℤ) : List RAct → Nat
  | [] => 0
  | (act, num, _) :: xs =>
    (match act with
     | .contrib o' a => if o' = o ∧ num = J then a else 0
     | _ => 0) + rContrib o J xs

@[simp] private theorem rContrib_nil (o : Nat) (J : ℤ) : rContrib o J [] = 0 := rfl
@[simp] private theorem rContrib_append (o : Nat) (J : ℤ) (xs ys : List RAct) :
    rContrib o J (xs ++ ys) = rContrib o J xs + rContrib o J ys := by
  induction xs with
  | nil => simp [rContrib]
  | cons x xs ih => rcases x with ⟨a, n, rk⟩; simp [rContrib, ih, Nat.add_assoc]
@[simp] private theorem rContrib_flatMap {α : Type} (o : Nat) (J : ℤ) (xs : List α) (f : α → List RAct) :
    rContrib o J (xs.flatMap f) = (xs.map fun x => rContrib o J (f x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, rContrib_append, ih]
@[simp] private theorem rContrib_cons_waitP (o o' : Nat) (J n : ℤ) (rk : Nat) (xs : List RAct) :
    rContrib o J (actWaitP o' n rk :: xs) = rContrib o J xs := by simp [rContrib, actWaitP]
@[simp] private theorem rContrib_cons_contrib (o o' a : Nat) (J n : ℤ) (rk : Nat) (xs : List RAct) :
    rContrib o J (actContrib o' a n rk :: xs) = (if o' = o ∧ n = J then a else 0) + rContrib o J xs := rfl
@[simp] private theorem rContrib_actBarSync (o o' : Nat) (J n : ℤ) (r1 r2 : Nat) :
    rContrib o J (actBarSync o' n r1 r2) = if o' = o ∧ n = J then 1 else 0 := by
  simp [actBarSync, rContrib]

private theorem sum_range_ite_eq (T J c : Nat) :
    ((List.range T).map fun k => if k = J then c else 0).sum = if J < T then c else 0 :=
  sum_map_range_eq_single

private theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private theorem sum_range_ite_succ (T J c : Nat) :
    ((List.range T).map fun k => if k + 1 = J then c else 0).sum = if 1 ≤ J ∧ J ≤ T then c else 0 := by
  by_cases hJ : J = 0
  · subst hJ; simp
  · have hiff : ∀ k, (k + 1 = J) ↔ k = J - 1 := fun k => by omega
    simp_rw [hiff, sum_range_ite_eq]
    by_cases h : J - 1 < T <;> simp [h] <;> omega

private theorem sum_range_ite_even (T J c : Nat) :
    ((List.range T).map fun k => if 2 * k = J then c else 0).sum = if J < 2 * T ∧ J % 2 = 0 then c else 0 := by
  by_cases hp : J % 2 = 0
  · have hiff : ∀ k, (2 * k = J) ↔ k = J / 2 := fun k => by omega
    simp_rw [hiff, sum_range_ite_eq]
    have hlt : (J / 2 < T) ↔ (J < 2 * T) := by omega
    simp [hp, hlt]
  · have hno : ∀ k, 2 * k ≠ J := fun k h => hp (by omega)
    simp [hp, hno, sum_map_range_zero]

private theorem sum_range_ite_odd (T J c : Nat) :
    ((List.range T).map fun k => if 2 * k + 1 = J then c else 0).sum = if J < 2 * T ∧ J % 2 = 1 then c else 0 := by
  by_cases hp : J % 2 = 1
  · have hiff : ∀ k, (2 * k + 1 = J) ↔ k = J / 2 := fun k => by omega
    simp_rw [hiff, sum_range_ite_eq]
    have hlt : (J / 2 < T) ↔ (J < 2 * T) := by omega
    simp [hp, hlt]
  · have hno : ∀ k, 2 * k + 1 ≠ J := fun k h => hp (by omega)
    simp [hp, hno, sum_map_range_zero]

private theorem sum_2d_head_inner {T N : Nat} (hN : 1 ≤ N) (f : Nat → Nat) :
    ((List.range T).map fun k =>
      f (k * N) + ((List.range (N - 1)).map fun m => f (k * N + m + 1)).sum).sum =
    ((List.range T).map fun k => ((List.range N).map fun m => f (k * N + m)).sum).sum := by
  congr 1; apply List.map_congr_left; intro k _
  have hN1 : List.range N = 0 :: (List.range (N - 1)).map (· + 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    exact List.range_succ_eq_map
  rw [hN1, List.map_cons, List.sum_cons, Nat.add_zero, List.map_map]
  simp only [Nat.add_assoc]; rfl

private theorem sum_2d_inner_tail {T N : Nat} (hN : 1 ≤ N) (f : Nat → Nat) :
    ((List.range T).map fun k =>
      ((List.range (N - 1)).map fun m => f (k * N + m)).sum + f (k * N + (N - 1))).sum =
    ((List.range T).map fun k => ((List.range N).map fun m => f (k * N + m)).sum).sum := by
  congr 1; apply List.map_congr_left; intro k _
  have hN1 : List.range N = List.range (N - 1) ++ [N - 1] := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    exact List.range_succ
  rw [hN1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private abbrev stageHit (T N : Nat) (f : Nat → Nat) (o J : Nat) : Prop :=
  (o = f 0 ∧ J < stagePhases (T * N) 0) ∨ (o = f 1 ∧ J < stagePhases (T * N) 1)

private theorem sum_2d_stage_obj {T N c : Nat} (hN : 1 ≤ N) (o : Nat) (J : Nat) (f : Nat → Nat)
    (hinj : ∀ s₁ s₂, s₁ < 2 → s₂ < 2 → f s₁ = f s₂ → s₁ = s₂) :
    ((List.range T).map fun k =>
      ((List.range N).map fun m =>
        if f ((k * N + m) % 2) = o ∧ ((k * N + m) / 2 : Nat) = J then c else 0).sum).sum =
    if stageHit T N f o J then c else 0 := by
  unfold stageHit
  by_cases h0 : o = f 0
  · subst h0
    have hiff : ∀ k m, (f ((k * N + m) % 2) = f 0 ∧ (k * N + m) / 2 = J) ↔
        ((k * N + m) % 2 = 0 ∧ (k * N + m) / 2 = J) := fun k m =>
      ⟨fun ⟨h1, h2⟩ => ⟨hinj _ 0 (by omega) (by omega) h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩⟩
    simp_rw [hiff]
    rw [sum_2d_stage hN (by omega : 0 < 2)]
    have hne : f 0 ≠ f 1 := fun h => by have := hinj 0 1 (by omega) (by omega) h; omega
    simp only [hne, false_and, or_false, true_and, stagePhases]
    have hlt : (2 * J + 0 < T * N) ↔ (J < (T * N + 1 - 0) / 2) := by omega
    simp only [hlt]
  · by_cases h1 : o = f 1
    · subst h1
      have hiff : ∀ k m, (f ((k * N + m) % 2) = f 1 ∧ (k * N + m) / 2 = J) ↔
          ((k * N + m) % 2 = 1 ∧ (k * N + m) / 2 = J) := fun k m =>
        ⟨fun ⟨ha, hb⟩ => ⟨hinj _ 1 (by omega) (by omega) ha, hb⟩, fun ⟨ha, hb⟩ => ⟨by rw [ha], hb⟩⟩
      simp_rw [hiff]
      rw [sum_2d_stage hN (by omega : 1 < 2)]
      simp only [h0, false_and, false_or, true_and, stagePhases]
      have hlt : (2 * J + 1 < T * N) ↔ (J < (T * N + 1 - 1) / 2) := by omega
      simp only [hlt]
    · have hzero : ∀ k m, ¬ (f ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J) := by
        intro k m ⟨ha, _⟩
        have : (k * N + m) % 2 = 0 ∨ (k * N + m) % 2 = 1 := by omega
        rcases this with hs | hs <;> rw [hs] at ha <;> exact (by first | exact h0 ha.symm | exact h1 ha.symm)
      simp [hzero, h0, h1]

private theorem sum_2d_rect {T M c J : Nat} :
    ((List.range T).map fun k =>
      ((List.range M).map fun m => if k * M + m = J then c else 0).sum).sum =
    if J < T * M then c else 0 := by
  by_cases hM : M = 0
  · subst hM; simp
  · exact sum_2d_exact (by omega)

private theorem sum_2d_rect_succ {T M c J : Nat} :
    ((List.range T).map fun k =>
      ((List.range M).map fun m => if k * M + m + 1 = J then c else 0).sum).sum =
    if 1 ≤ J ∧ J ≤ T * M then c else 0 := by
  by_cases hJ : J = 0
  · subst hJ; simp
  · have hiff : ∀ k m, (k * M + m + 1 = J) ↔ k * M + m = J - 1 := fun k m => by omega
    simp_rw [hiff, sum_2d_rect]
    by_cases h : J - 1 < T * M <;> simp [h] <;> omega

private abbrev copyHit (T N o : Nat) : Prop :=
  (∃ k < T, o = oCopy (slotV0 k) ∨ o = oCopy (slotK0 k) ∨ o = oCopy (slotQ k)) ∨
  (∃ k < T, ∃ m < N - 1, o = oCopy (slotV1 k m) ∨ o = oCopy (slotK1 k m))

private abbrev wgHit (T N w o : Nat) : Prop :=
  ∃ idx < 2 * (T * N), o = oWg w idx

private theorem sum_wg_tile {T N w o J : Nat} (hN : 1 ≤ N) :
    ((List.range T).map fun k =>
      (if oWg w (2 * (k * N)) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) +
      ((List.range (N - 1)).map fun m =>
        (if oWg w (2 * (k * N + m) + 1) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) +
        (if oWg w (2 * (k * N + m) + 2) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0)).sum +
      (if oWg w (2 * (k * N + (N - 1)) + 1) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0)).sum =
    if J = 0 ∧ wgHit T N w o then 1 else 0 := by
  unfold wgHit
  have hinj : ∀ a b, oWg w a = oWg w b → a = b := fun a b h => by
    unfold oWg at h
    have hp : Nat.pair w a = Nat.pair w b := by omega
    have hu := congrArg Nat.unpair hp; simp [Nat.unpair_pair] at hu; exact hu
  by_cases hJ : J = 0
  · subst hJ
    simp only [Nat.cast_zero, and_true, true_and]
    have hreorg : ∀ k,
        (if oWg w (2 * (k * N)) = o then 1 else 0) +
        ((List.range (N - 1)).map fun m =>
          (if oWg w (2 * (k * N + m) + 1) = o then 1 else 0) +
          (if oWg w (2 * (k * N + m) + 2) = o then 1 else 0)).sum +
        (if oWg w (2 * (k * N + (N - 1)) + 1) = o then 1 else 0) =
        ((if oWg w (2 * (k * N)) = o then 1 else 0) +
          ((List.range (N - 1)).map fun m => if oWg w (2 * (k * N + m + 1)) = o then 1 else 0).sum) +
        (((List.range (N - 1)).map fun m => if oWg w (2 * (k * N + m) + 1) = o then 1 else 0).sum +
          (if oWg w (2 * (k * N + (N - 1)) + 1) = o then 1 else 0)) := by
      intro k
      have hev : ∀ m, 2 * (k * N + m) + 2 = 2 * (k * N + m + 1) := fun m => by omega
      simp_rw [hev, sum_map_range_add]; omega
    simp_rw [hreorg]
    rw [sum_map_range_add, sum_2d_head_inner hN (fun b => if oWg w (2 * b) = o then 1 else 0),
        sum_2d_inner_tail hN (fun b => if oWg w (2 * b + 1) = o then 1 else 0)]
    by_cases hex : ∃ idx < 2 * (T * N), o = oWg w idx
    · rcases hex with ⟨idx, hidx, rfl⟩
      rw [ite_eq_left ⟨idx, hidx, rfl⟩]
      have hEv : ∀ k m, (oWg w (2 * (k * N + m)) = oWg w idx) ↔ (idx % 2 = 0 ∧ k * N + m = idx / 2) := by
        intro k m; constructor
        · intro h; have := hinj _ _ h; omega
        · rintro ⟨h1, h2⟩; congr 1; omega
      have hOd : ∀ k m, (oWg w (2 * (k * N + m) + 1) = oWg w idx) ↔ (idx % 2 = 1 ∧ k * N + m = idx / 2) := by
        intro k m; constructor
        · intro h; have := hinj _ _ h; omega
        · rintro ⟨h1, h2⟩; congr 1; omega
      simp_rw [hEv, hOd]
      have hp : idx % 2 = 0 ∨ idx % 2 = 1 := by omega
      rcases hp with hpar | hpar
      · simp only [hpar, true_and, show (0 : Nat) ≠ 1 by decide, false_and, ↓reduceIte, sum_map_range_zero, Nat.add_zero]
        rw [sum_2d_exact hN]; simp [show idx / 2 < T * N by omega]
      · simp only [hpar, true_and, show (1 : Nat) ≠ 0 by decide, false_and, ↓reduceIte, sum_map_range_zero, Nat.zero_add]
        rw [sum_2d_exact hN]; simp [show idx / 2 < T * N by omega]
    · rw [ite_eq_right hex]
      have h0e : ∀ k ∈ List.range T, ∀ m ∈ List.range N, oWg w (2 * (k * N + m)) ≠ o := by
        intro k hk m hm h; rw [List.mem_range] at hk hm
        have := b_lt_TN (N := N) hk hm; exact hex ⟨2 * (k * N + m), by omega, h.symm⟩
      have h0o : ∀ k ∈ List.range T, ∀ m ∈ List.range N, oWg w (2 * (k * N + m) + 1) ≠ o := by
        intro k hk m hm h; rw [List.mem_range] at hk hm
        have := b_lt_TN (N := N) hk hm; exact hex ⟨2 * (k * N + m) + 1, by omega, h.symm⟩
      have hs1 : ((List.range T).map fun k => ((List.range N).map fun m => if oWg w (2 * (k * N + m)) = o then 1 else 0).sum).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => 0) (fun k hk => by
          rw [List.map_congr_left (g := fun _ => 0) (fun m hm => by simp [h0e k hk m hm]), sum_map_range_zero]), sum_map_range_zero]
      have hs2 : ((List.range T).map fun k => ((List.range N).map fun m => if oWg w (2 * (k * N + m) + 1) = o then 1 else 0).sum).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => 0) (fun k hk => by
          rw [List.map_congr_left (g := fun _ => 0) (fun m hm => by simp [h0o k hk m hm]), sum_map_range_zero]), sum_map_range_zero]
      omega
  · have hJ' : (0 : ℤ) ≠ (J : ℤ) := by omega
    simp [hJ, hJ', sum_map_range_zero]

private theorem sum_copy_slots {T N o : Nat} (hT : T < 4294967296) (hNb : N < 4294967296) :
    ((List.range T).map fun k =>
      (if oCopy (slotV0 k) = o then 1 else 0) +
      (if oCopy (slotK0 k) = o then 1 else 0) +
      (if oCopy (slotQ k) = o then 1 else 0) +
      ((List.range (N - 1)).map fun m =>
        (if oCopy (slotV1 k m) = o then 1 else 0) +
        (if oCopy (slotK1 k m) = o then 1 else 0)).sum).sum =
    if copyHit T N o then 1 else 0 := by
  unfold copyHit
  have hdec : ∀ s₁ s₂, oCopy s₁ = oCopy s₂ → s₁ = s₂ := fun s₁ s₂ h => by unfold oCopy at h; omega
  have hV0_site : ∀ k, (slotV0 k % 67108864) / 1024 = 3099 := fun k => by unfold slotV0; omega
  have hK0_site : ∀ k, (slotK0 k % 67108864) / 1024 = 3111 := fun k => by unfold slotK0; omega
  have hQ_site  : ∀ k, (slotQ k  % 67108864) / 1024 = 3131 := fun k => by unfold slotQ; omega
  have hV1_site : ∀ k m, (slotV1 k m % 67108864) / 1024 = 3188 := fun k m => by unfold slotV1; omega
  have hK1_site : ∀ k m, (slotK1 k m % 67108864) / 1024 = 3200 := fun k m => by unfold slotK1; omega
  have hV0_inj : ∀ k₁ k₂, oCopy (slotV0 k₁) = oCopy (slotV0 k₂) → k₁ = k₂ := fun k₁ k₂ h => by
    have := hdec _ _ h; unfold slotV0 at this; omega
  have hK0_inj : ∀ k₁ k₂, oCopy (slotK0 k₁) = oCopy (slotK0 k₂) → k₁ = k₂ := fun k₁ k₂ h => by
    have := hdec _ _ h; unfold slotK0 at this; omega
  have hQ_inj : ∀ k₁ k₂, oCopy (slotQ k₁) = oCopy (slotQ k₂) → k₁ = k₂ := fun k₁ k₂ h => by
    have := hdec _ _ h; unfold slotQ at this; omega
  have hV1_inj : ∀ k₁ m₁ k₂ m₂, m₁ < N - 1 → m₂ < N - 1 →
      oCopy (slotV1 k₁ m₁) = oCopy (slotV1 k₂ m₂) → k₁ = k₂ ∧ m₁ = m₂ := fun k₁ m₁ k₂ m₂ hm₁ hm₂ h => by
    have := hdec _ _ h; unfold slotV1 at this; omega
  have hK1_inj : ∀ k₁ m₁ k₂ m₂, m₁ < N - 1 → m₂ < N - 1 →
      oCopy (slotK1 k₁ m₁) = oCopy (slotK1 k₂ m₂) → k₁ = k₂ ∧ m₁ = m₂ := fun k₁ m₁ k₂ m₂ hm₁ hm₂ h => by
    have := hdec _ _ h; unfold slotK1 at this; omega
  have hneq_site : ∀ s₁ s₂, (s₁ % 67108864) / 1024 ≠ (s₂ % 67108864) / 1024 → oCopy s₁ ≠ oCopy s₂ :=
    fun s₁ s₂ hne heq => hne (by rw [hdec _ _ heq])
  simp_rw [sum_map_range_add]
  have hsum_single : ∀ (f : Nat → Nat) (k₀ : Nat), k₀ < T → (∀ k₁ k₂, f k₁ = f k₂ → k₁ = k₂) →
      ((List.range T).map fun k => if f k = f k₀ then 1 else 0).sum = 1 := by
    intro f k₀ hk₀ hinj
    have hiff : ∀ k, (f k = f k₀) ↔ k = k₀ := fun k => ⟨hinj k k₀, fun h => by rw [h]⟩
    simp_rw [hiff, sum_map_range_eq_single]; simp [hk₀]
  have hsum_zero1 : ∀ (f : Nat → Nat), (∀ k < T, f k ≠ o) →
      ((List.range T).map fun k => if f k = o then 1 else 0).sum = 0 := by
    intro f hne
    rw [List.map_congr_left (g := fun _ => 0) (fun k hk => by rw [List.mem_range] at hk; simp [hne k hk]), sum_map_range_zero]
  have hsum_zero2 : ∀ (f : Nat → Nat → Nat), (∀ k < T, ∀ m < N - 1, f k m ≠ o) →
      ((List.range T).map fun k => ((List.range (N - 1)).map fun m => if f k m = o then 1 else 0).sum).sum = 0 := by
    intro f hne
    rw [List.map_congr_left (g := fun _ => 0) (fun k hk => by
      rw [List.mem_range] at hk
      rw [List.map_congr_left (g := fun _ => 0) (fun m hm => by rw [List.mem_range] at hm; simp [hne k hk m hm]), sum_map_range_zero]), sum_map_range_zero]
  have hsum_single2 : ∀ (f : Nat → Nat → Nat) (k₀ m₀ : Nat), k₀ < T → m₀ < N - 1 →
      (∀ k₁ m₁ k₂ m₂, m₁ < N - 1 → m₂ < N - 1 → f k₁ m₁ = f k₂ m₂ → k₁ = k₂ ∧ m₁ = m₂) →
      ((List.range T).map fun k => ((List.range (N - 1)).map fun m => if f k m = f k₀ m₀ then 1 else 0).sum).sum = 1 := by
    intro f k₀ m₀ hk₀ hm₀ hinj
    have hinner : ∀ k ∈ List.range T,
        ((List.range (N - 1)).map fun m => if f k m = f k₀ m₀ then 1 else 0).sum = if k = k₀ then 1 else 0 := by
      intro k _
      by_cases hk : k = k₀
      · subst hk
        have hiff : ∀ m ∈ List.range (N - 1), (if f k m = f k m₀ then 1 else 0) = if m = m₀ then 1 else 0 := by
          intro m hm; rw [List.mem_range] at hm
          by_cases hm' : m = m₀
          · subst hm'; simp
          · have : f k m ≠ f k m₀ := fun h => hm' (hinj k m k m₀ hm hm₀ h).2
            simp [hm', this]
        rw [List.map_congr_left hiff, sum_map_range_eq_single]; simp [hm₀]
      · rw [List.map_congr_left (g := fun _ => 0) (fun m hm => by
          rw [List.mem_range] at hm
          have : f k m ≠ f k₀ m₀ := fun h => hk (hinj k m k₀ m₀ hm hm₀ h).1
          simp [this]), sum_map_range_zero, ite_eq_right hk]
    rw [List.map_congr_left hinner, sum_map_range_eq_single]; simp [hk₀]
  by_cases hV0 : ∃ k < T, o = oCopy (slotV0 k)
  · rcases hV0 with ⟨k₀, hk₀, rfl⟩
    rw [ite_eq_left (Or.inl ⟨k₀, hk₀, Or.inl rfl⟩)]
    rw [hsum_single (fun k => oCopy (slotV0 k)) k₀ hk₀ hV0_inj,
        hsum_zero1 (fun k => oCopy (slotK0 k)) (fun k _ => hneq_site _ _ (by rw [hK0_site, hV0_site]; omega)),
        hsum_zero1 (fun k => oCopy (slotQ k)) (fun k _ => hneq_site _ _ (by rw [hQ_site, hV0_site]; omega)),
        hsum_zero2 (fun k m => oCopy (slotV1 k m)) (fun k _ m _ => hneq_site _ _ (by rw [hV1_site, hV0_site]; omega)),
        hsum_zero2 (fun k m => oCopy (slotK1 k m)) (fun k _ m _ => hneq_site _ _ (by rw [hK1_site, hV0_site]; omega))]
  by_cases hK0 : ∃ k < T, o = oCopy (slotK0 k)
  · rcases hK0 with ⟨k₀, hk₀, rfl⟩
    rw [ite_eq_left (Or.inl ⟨k₀, hk₀, Or.inr (Or.inl rfl)⟩)]
    rw [hsum_zero1 (fun k => oCopy (slotV0 k)) (fun k _ => hneq_site _ _ (by rw [hV0_site, hK0_site]; omega)),
        hsum_single (fun k => oCopy (slotK0 k)) k₀ hk₀ hK0_inj,
        hsum_zero1 (fun k => oCopy (slotQ k)) (fun k _ => hneq_site _ _ (by rw [hQ_site, hK0_site]; omega)),
        hsum_zero2 (fun k m => oCopy (slotV1 k m)) (fun k _ m _ => hneq_site _ _ (by rw [hV1_site, hK0_site]; omega)),
        hsum_zero2 (fun k m => oCopy (slotK1 k m)) (fun k _ m _ => hneq_site _ _ (by rw [hK1_site, hK0_site]; omega))]
  by_cases hQ : ∃ k < T, o = oCopy (slotQ k)
  · rcases hQ with ⟨k₀, hk₀, rfl⟩
    rw [ite_eq_left (Or.inl ⟨k₀, hk₀, Or.inr (Or.inr rfl)⟩)]
    rw [hsum_zero1 (fun k => oCopy (slotV0 k)) (fun k _ => hneq_site _ _ (by rw [hV0_site, hQ_site]; omega)),
        hsum_zero1 (fun k => oCopy (slotK0 k)) (fun k _ => hneq_site _ _ (by rw [hK0_site, hQ_site]; omega)),
        hsum_single (fun k => oCopy (slotQ k)) k₀ hk₀ hQ_inj,
        hsum_zero2 (fun k m => oCopy (slotV1 k m)) (fun k _ m _ => hneq_site _ _ (by rw [hV1_site, hQ_site]; omega)),
        hsum_zero2 (fun k m => oCopy (slotK1 k m)) (fun k _ m _ => hneq_site _ _ (by rw [hK1_site, hQ_site]; omega))]
  by_cases hV1 : ∃ k < T, ∃ m < N - 1, o = oCopy (slotV1 k m)
  · rcases hV1 with ⟨k₀, hk₀, m₀, hm₀, rfl⟩
    rw [ite_eq_left (Or.inr ⟨k₀, hk₀, m₀, hm₀, Or.inl rfl⟩)]
    rw [hsum_zero1 (fun k => oCopy (slotV0 k)) (fun k _ => hneq_site _ _ (by rw [hV0_site, hV1_site]; omega)),
        hsum_zero1 (fun k => oCopy (slotK0 k)) (fun k _ => hneq_site _ _ (by rw [hK0_site, hV1_site]; omega)),
        hsum_zero1 (fun k => oCopy (slotQ k)) (fun k _ => hneq_site _ _ (by rw [hQ_site, hV1_site]; omega)),
        hsum_single2 (fun k m => oCopy (slotV1 k m)) k₀ m₀ hk₀ hm₀ hV1_inj,
        hsum_zero2 (fun k m => oCopy (slotK1 k m)) (fun k _ m _ => hneq_site _ _ (by rw [hK1_site, hV1_site]; omega))]
  by_cases hK1 : ∃ k < T, ∃ m < N - 1, o = oCopy (slotK1 k m)
  · rcases hK1 with ⟨k₀, hk₀, m₀, hm₀, rfl⟩
    rw [ite_eq_left (Or.inr ⟨k₀, hk₀, m₀, hm₀, Or.inr rfl⟩)]
    rw [hsum_zero1 (fun k => oCopy (slotV0 k)) (fun k _ => hneq_site _ _ (by rw [hV0_site, hK1_site]; omega)),
        hsum_zero1 (fun k => oCopy (slotK0 k)) (fun k _ => hneq_site _ _ (by rw [hK0_site, hK1_site]; omega)),
        hsum_zero1 (fun k => oCopy (slotQ k)) (fun k _ => hneq_site _ _ (by rw [hQ_site, hK1_site]; omega)),
        hsum_zero2 (fun k m => oCopy (slotV1 k m)) (fun k _ m _ => hneq_site _ _ (by rw [hV1_site, hK1_site]; omega)),
        hsum_single2 (fun k m => oCopy (slotK1 k m)) k₀ m₀ hk₀ hm₀ hK1_inj]
  · have hno : ¬ ((∃ k < T, o = oCopy (slotV0 k) ∨ o = oCopy (slotK0 k) ∨ o = oCopy (slotQ k)) ∨
                  (∃ k < T, ∃ m < N - 1, o = oCopy (slotV1 k m) ∨ o = oCopy (slotK1 k m))) := by
      rintro (⟨k, hk, h | h | h⟩ | ⟨k, hk, m, hm, h | h⟩)
      · exact hV0 ⟨k, hk, h⟩
      · exact hK0 ⟨k, hk, h⟩
      · exact hQ ⟨k, hk, h⟩
      · exact hV1 ⟨k, hk, m, hm, h⟩
      · exact hK1 ⟨k, hk, m, hm, h⟩
    rw [ite_eq_right hno]
    rw [hsum_zero1 (fun k => oCopy (slotV0 k)) (fun k hk h => hV0 ⟨k, hk, h.symm⟩),
        hsum_zero1 (fun k => oCopy (slotK0 k)) (fun k hk h => hK0 ⟨k, hk, h.symm⟩),
        hsum_zero1 (fun k => oCopy (slotQ k)) (fun k hk h => hQ ⟨k, hk, h.symm⟩),
        hsum_zero2 (fun k m => oCopy (slotV1 k m)) (fun k hk m hm h => hV1 ⟨k, hk, m, hm, h.symm⟩),
        hsum_zero2 (fun k m => oCopy (slotK1 k m)) (fun k hk m hm h => hK1 ⟨k, hk, m, hm, h.symm⟩)]

private theorem rContrib_prod0 {T N o J : Nat} (hN : 1 ≤ N) (hT : T < 4294967296) (hNb : N < 4294967296) :
    rContrib o (J : ℤ) (prod0Prog T N) =
      (if o = oBar0 ∧ J = 0 then 1 else 0) +
      (if o = oBar8 ∧ J < T then 1 else 0) +
      (if o = oQFull ∧ J < T then 1 else 0) +
      (if o = oBar2 ∧ J < T * N then 1 else 0) +
      (if stageHit T N oVFull o J then 1 else 0) +
      (if stageHit T N oKFull o J then 1 else 0) +
      (if stageHit T N oVtFull o J then 1 else 0) +
      (if stageHit T N oVEmpty o J then 1 else 0) +
      (if J = 0 ∧ copyHit T N o then 1 else 0) := by
  have h1 : ∀ k, rContrib o (J : ℤ) (prod0Tile N k) =
      (if oBar8 = o ∧ k = J then 1 else 0) +
      (if oQFull = o ∧ k = J then 1 else 0) +
      (((List.range (N - 1)).map fun m => if oBar2 = o ∧ k * N + m = J then 1 else 0).sum +
        (if oBar2 = o ∧ k * N + (N - 1) = J then 1 else 0)) +
      ((if oVFull (k * N % 2) = o ∧ k * N / 2 = J then 1 else 0) +
        ((List.range (N - 1)).map fun m => if oVFull ((k * N + m + 1) % 2) = o ∧ (k * N + m + 1) / 2 = J then 1 else 0).sum) +
      ((if oKFull (k * N % 2) = o ∧ k * N / 2 = J then 1 else 0) +
        ((List.range (N - 1)).map fun m => if oKFull ((k * N + m + 1) % 2) = o ∧ (k * N + m + 1) / 2 = J then 1 else 0).sum) +
      (((List.range (N - 1)).map fun m => if oVtFull ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J then 1 else 0).sum +
        (if oVtFull ((k * N + (N - 1)) % 2) = o ∧ (k * N + (N - 1)) / 2 = J then 1 else 0)) +
      (((List.range (N - 1)).map fun m => if oVEmpty ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J then 1 else 0).sum +
        (if oVEmpty ((k * N + (N - 1)) % 2) = o ∧ (k * N + (N - 1)) / 2 = J then 1 else 0)) +
      (if J = 0 then (if oCopy (slotV0 k) = o then 1 else 0) + (if oCopy (slotK0 k) = o then 1 else 0) +
        (if oCopy (slotQ k) = o then 1 else 0) +
        ((List.range (N - 1)).map fun m => (if oCopy (slotV1 k m) = o then 1 else 0) + (if oCopy (slotK1 k m) = o then 1 else 0)).sum
        else 0) := by
    intro k
    unfold prod0Tile
    simp only [rContrib_append, rContrib_flatMap, rContrib_actBarSync, rContrib_cons_waitP,
      rContrib_cons_contrib, rContrib_nil, Nat.add_zero, Nat.cast_inj]
    simp_rw [sum_map_range_add]
    by_cases hJ : J = 0
    · subst hJ; simp only [Nat.cast_zero, ↓reduceIte, and_true]; omega
    · have hJ' : (0 : ℤ) ≠ (J : ℤ) := by omega
      simp only [hJ, hJ', and_false, ↓reduceIte, sum_map_range_zero]; omega
  unfold prod0Prog
  simp only [rContrib_append, rContrib_flatMap, rContrib_actBarSync, rContrib_cons_waitP,
    rContrib_cons_contrib, rContrib_nil, Nat.add_zero, h1]
  rw [sum_map_range_add, sum_map_range_add, sum_map_range_add, sum_map_range_add,
      sum_map_range_add, sum_map_range_add, sum_map_range_add]
  rw [sum_2d_inner_tail hN (fun b => if oBar2 = o ∧ b = J then 1 else 0),
      sum_2d_head_inner hN (fun b => if oVFull (b % 2) = o ∧ b / 2 = J then 1 else 0),
      sum_2d_head_inner hN (fun b => if oKFull (b % 2) = o ∧ b / 2 = J then 1 else 0),
      sum_2d_inner_tail hN (fun b => if oVtFull (b % 2) = o ∧ b / 2 = J then 1 else 0),
      sum_2d_inner_tail hN (fun b => if oVEmpty (b % 2) = o ∧ b / 2 = J then 1 else 0)]
  have hBar8 : ((List.range T).map fun k => if oBar8 = o ∧ k = J then 1 else 0).sum = if o = oBar8 ∧ J < T then 1 else 0 := by
    by_cases ho : o = oBar8
    · subst ho; simp [sum_range_ite_eq]
    · have : oBar8 ≠ o := Ne.symm ho; simp [ho, this]
  have hQFull : ((List.range T).map fun k => if oQFull = o ∧ k = J then 1 else 0).sum = if o = oQFull ∧ J < T then 1 else 0 := by
    by_cases ho : o = oQFull
    · subst ho; simp [sum_range_ite_eq]
    · have : oQFull ≠ o := Ne.symm ho; simp [ho, this]
  have hBar2 : ((List.range T).map fun k => ((List.range N).map fun m => if oBar2 = o ∧ k * N + m = J then 1 else 0).sum).sum =
      if o = oBar2 ∧ J < T * N then 1 else 0 := by
    by_cases ho : o = oBar2
    · subst ho; simp [sum_2d_exact hN]
    · have : oBar2 ≠ o := Ne.symm ho; simp [ho, this]
  have hVF := sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oVFull (fun _ _ _ _ h => by unfold oVFull at h; omega)
  have hKF := sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oKFull (fun _ _ _ _ h => by unfold oKFull at h; omega)
  have hVtF := sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oVtFull (fun _ _ _ _ h => by unfold oVtFull at h; omega)
  have hVE := sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oVEmpty (fun _ _ _ _ h => by unfold oVEmpty at h; omega)
  have hCp := sum_copy_slots (T := T) (N := N) (o := o) hT hNb
  have hBar0 : (if oBar0 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) = if o = oBar0 ∧ J = 0 then 1 else 0 := by
    by_cases h : o = oBar0 ∧ J = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (oBar0 = o ∧ (0 : ℤ) = (J : ℤ)) := fun ⟨h1, h2⟩ => h ⟨h1.symm, by omega⟩
      simp [h, h']
  rw [hBar8, hQFull, hBar2, hVF, hKF, hVtF, hVE, hBar0]
  by_cases hJ : J = 0
  · subst hJ; simp only [↓reduceIte, true_and, hCp]; omega
  · simp [hJ]; try omega

private theorem rContrib_prodW0 {T N o J : Nat} (hN : 1 ≤ N) :
    rContrib o (J : ℤ) (prodW0Prog T N) =
      (if o = oBar0 ∧ J = 0 then 1 else 0) +
      (if o = oBar8 ∧ J < T then 1 else 0) +
      (if o = oBar2 ∧ J < T * N then 1 else 0) +
      (if stageHit T N oVtFull o J then 1 else 0) := by
  have h1 : ∀ k, rContrib o (J : ℤ) (prodW0Tile N k) =
      (if oBar8 = o ∧ k = J then 1 else 0) +
      (((List.range (N - 1)).map fun m => if oBar2 = o ∧ k * N + m = J then 1 else 0).sum +
        (if oBar2 = o ∧ k * N + (N - 1) = J then 1 else 0)) +
      (((List.range (N - 1)).map fun m => if oVtFull ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J then 1 else 0).sum +
        (if oVtFull ((k * N + (N - 1)) % 2) = o ∧ (k * N + (N - 1)) / 2 = J then 1 else 0)) := by
    intro k
    unfold prodW0Tile
    simp only [rContrib_append, rContrib_flatMap, rContrib_actBarSync, rContrib_cons_waitP,
      rContrib_cons_contrib, rContrib_nil, Nat.add_zero, Nat.cast_inj]
    simp_rw [sum_map_range_add]; omega
  unfold prodW0Prog
  simp only [rContrib_append, rContrib_flatMap, rContrib_actBarSync, rContrib_cons_waitP,
    rContrib_cons_contrib, rContrib_nil, Nat.add_zero, h1]
  rw [sum_map_range_add, sum_map_range_add]
  rw [sum_2d_inner_tail hN (fun b => if oBar2 = o ∧ b = J then 1 else 0),
      sum_2d_inner_tail hN (fun b => if oVtFull (b % 2) = o ∧ b / 2 = J then 1 else 0)]
  have hBar8 : ((List.range T).map fun k => if oBar8 = o ∧ k = J then 1 else 0).sum = if o = oBar8 ∧ J < T then 1 else 0 := by
    by_cases ho : o = oBar8
    · subst ho; simp [sum_range_ite_eq]
    · have : oBar8 ≠ o := Ne.symm ho; simp [ho, this]
  have hBar2 : ((List.range T).map fun k => ((List.range N).map fun m => if oBar2 = o ∧ k * N + m = J then 1 else 0).sum).sum =
      if o = oBar2 ∧ J < T * N then 1 else 0 := by
    by_cases ho : o = oBar2
    · subst ho; simp [sum_2d_exact hN]
    · have : oBar2 ≠ o := Ne.symm ho; simp [ho, this]
  have hVtF := sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oVtFull (fun _ _ _ _ h => by unfold oVtFull at h; omega)
  have hBar0 : (if oBar0 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) = if o = oBar0 ∧ J = 0 then 1 else 0 := by
    by_cases h : o = oBar0 ∧ J = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (oBar0 = o ∧ (0 : ℤ) = (J : ℤ)) := fun ⟨h1, h2⟩ => h ⟨h1.symm, by omega⟩
      simp [h, h']
  rw [hBar8, hBar2, hVtF, hBar0]; omega

private theorem rContrib_prodRest {T N o J : Nat} (hN : 1 ≤ N) :
    rContrib o (J : ℤ) (prodRestProg T N) =
      (if o = oBar0 ∧ J = 0 then 1 else 0) +
      (if o = oBar2 ∧ J < T * N then 1 else 0) +
      (if stageHit T N oVtFull o J then 1 else 0) := by
  have h1 : ∀ k, rContrib o (J : ℤ) (prodRestTile N k) =
      (((List.range (N - 1)).map fun m => if oBar2 = o ∧ k * N + m = J then 1 else 0).sum +
        (if oBar2 = o ∧ k * N + (N - 1) = J then 1 else 0)) +
      (((List.range (N - 1)).map fun m => if oVtFull ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J then 1 else 0).sum +
        (if oVtFull ((k * N + (N - 1)) % 2) = o ∧ (k * N + (N - 1)) / 2 = J then 1 else 0)) := by
    intro k
    unfold prodRestTile
    simp only [rContrib_append, rContrib_flatMap, rContrib_actBarSync, rContrib_cons_waitP,
      rContrib_cons_contrib, rContrib_nil, Nat.add_zero, Nat.cast_inj]
    simp_rw [sum_map_range_add]; omega
  unfold prodRestProg
  simp only [rContrib_append, rContrib_flatMap, rContrib_actBarSync, rContrib_cons_waitP,
    rContrib_cons_contrib, rContrib_nil, Nat.add_zero, h1]
  rw [sum_map_range_add]
  rw [sum_2d_inner_tail hN (fun b => if oBar2 = o ∧ b = J then 1 else 0),
      sum_2d_inner_tail hN (fun b => if oVtFull (b % 2) = o ∧ b / 2 = J then 1 else 0)]
  have hBar2 : ((List.range T).map fun k => ((List.range N).map fun m => if oBar2 = o ∧ k * N + m = J then 1 else 0).sum).sum =
      if o = oBar2 ∧ J < T * N then 1 else 0 := by
    by_cases ho : o = oBar2
    · subst ho; simp [sum_2d_exact hN]
    · have : oBar2 ≠ o := Ne.symm ho; simp [ho, this]
  have hVtF := sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oVtFull (fun _ _ _ _ h => by unfold oVtFull at h; omega)
  have hBar0 : (if oBar0 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) = if o = oBar0 ∧ J = 0 then 1 else 0 := by
    by_cases h : o = oBar0 ∧ J = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (oBar0 = o ∧ (0 : ℤ) = (J : ℤ)) := fun ⟨h1, h2⟩ => h ⟨h1.symm, by omega⟩
      simp [h, h']
  rw [hBar2, hVtF, hBar0]; omega

private theorem rContrib_wg1 {T N o J : Nat} (isLeader : Bool) (hN : 1 ≤ N) :
    rContrib o (J : ℤ) (wg1Prog isLeader T N) =
      (if o = oBar0 ∧ J = 0 then 1 else 0) +
      (if o = oBar8 ∧ J ≤ T then 1 else 0) +
      ((if o = oBar9 ∧ J = 0 then 1 else 0) + (if o = oBar9 ∧ J < T * (N - 1) then 1 else 0)) +
      (if o = oBar10 ∧ J < T * (N - 1) then 1 else 0) +
      (if o = oBar1 ∧ J < 2 * T then 1 else 0) +
      (if isLeader ∧ stageHit T N oKEmpty o J then 1 else 0) +
      (if stageHit T N oVtEmpty o J then 1 else 0) +
      (if J = 0 ∧ wgHit T N 1 o then 1 else 0) := by
  have h1 : ∀ k, rContrib o (J : ℤ) (wg1Tile isLeader N k) =
      (if oBar8 = o ∧ k + 1 = J then 1 else 0) +
      ((List.range (N - 1)).map fun m => if oBar9 = o ∧ k * (N - 1) + m = J then 1 else 0).sum +
      ((List.range (N - 1)).map fun m => if oBar10 = o ∧ k * (N - 1) + m = J then 1 else 0).sum +
      ((if oBar1 = o ∧ 2 * k = J then 1 else 0) + (if oBar1 = o ∧ 2 * k + 1 = J then 1 else 0)) +
      ((if isLeader = true ∧ oKEmpty (k * N % 2) = o ∧ k * N / 2 = J then 1 else 0) +
        ((List.range (N - 1)).map fun m => if isLeader = true ∧ oKEmpty ((k * N + m + 1) % 2) = o ∧ (k * N + m + 1) / 2 = J then 1 else 0).sum) +
      (((List.range (N - 1)).map fun m => if oVtEmpty ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J then 1 else 0).sum +
        (if oVtEmpty ((k * N + (N - 1)) % 2) = o ∧ (k * N + (N - 1)) / 2 = J then 1 else 0)) +
      ((if oWg 1 (2 * (k * N)) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) +
        ((List.range (N - 1)).map fun m =>
          (if oWg 1 (2 * (k * N + m) + 1) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) +
          (if oWg 1 (2 * (k * N + m) + 2) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0)).sum +
        (if oWg 1 (2 * (k * N + (N - 1)) + 1) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0)) := by
    intro k
    unfold wg1Tile
    cases isLeader <;> (
      simp only [Bool.false_eq_true, ite_false, ite_true, rContrib_append, rContrib_flatMap, rContrib_actBarSync,
        rContrib_cons_waitP, rContrib_cons_contrib, rContrib_nil, Nat.add_zero, Nat.cast_inj, true_and, false_and]
      simp_rw [sum_map_range_add]
      try simp only [sum_map_range_zero]
      omega)
  unfold wg1Prog
  simp only [rContrib_append, rContrib_flatMap, rContrib_actBarSync, rContrib_cons_waitP,
    rContrib_cons_contrib, rContrib_nil, Nat.add_zero, h1]
  rw [sum_map_range_add, sum_map_range_add, sum_map_range_add, sum_map_range_add, sum_map_range_add, sum_map_range_add]
  rw [sum_map_range_add (fun k => if oBar1 = o ∧ 2 * k = J then 1 else 0) (fun k => if oBar1 = o ∧ 2 * k + 1 = J then 1 else 0)]
  rw [sum_2d_head_inner hN (fun b => if isLeader = true ∧ oKEmpty (b % 2) = o ∧ b / 2 = J then 1 else 0),
      sum_2d_inner_tail hN (fun b => if oVtEmpty (b % 2) = o ∧ b / 2 = J then 1 else 0),
      sum_wg_tile (w := 1) hN]
  have hBar8 : (if oBar8 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) +
      ((List.range T).map fun k => if oBar8 = o ∧ k + 1 = J then 1 else 0).sum = if o = oBar8 ∧ J ≤ T then 1 else 0 := by
    by_cases ho : o = oBar8
    · subst ho; simp only [true_and, sum_range_ite_succ]
      by_cases hJ : J = 0
      · subst hJ; simp
      · have hJ' : (0 : ℤ) ≠ (J : ℤ) := by omega
        by_cases hle : J ≤ T <;> simp [hJ, hJ', hle] <;> omega
    · have : oBar8 ≠ o := Ne.symm ho; simp [ho, this]
  have hBar9 : ((List.range T).map fun k => ((List.range (N - 1)).map fun m => if oBar9 = o ∧ k * (N - 1) + m = J then 1 else 0).sum).sum =
      if o = oBar9 ∧ J < T * (N - 1) then 1 else 0 := by
    by_cases ho : o = oBar9
    · subst ho; simp [sum_2d_rect]
    · have : oBar9 ≠ o := Ne.symm ho; simp [ho, this]
  have hBar10 : ((List.range T).map fun k => ((List.range (N - 1)).map fun m => if oBar10 = o ∧ k * (N - 1) + m = J then 1 else 0).sum).sum =
      if o = oBar10 ∧ J < T * (N - 1) then 1 else 0 := by
    by_cases ho : o = oBar10
    · subst ho; simp [sum_2d_rect]
    · have : oBar10 ≠ o := Ne.symm ho; simp [ho, this]
  have hBar1 : ((List.range T).map fun k => if oBar1 = o ∧ 2 * k = J then 1 else 0).sum +
      ((List.range T).map fun k => if oBar1 = o ∧ 2 * k + 1 = J then 1 else 0).sum = if o = oBar1 ∧ J < 2 * T then 1 else 0 := by
    by_cases ho : o = oBar1
    · subst ho; simp only [true_and, sum_range_ite_even, sum_range_ite_odd]
      by_cases hlt : J < 2 * T
      · have : J % 2 = 0 ∨ J % 2 = 1 := by omega
        rcases this with hp | hp <;> simp [hlt, hp]
      · simp [hlt]
    · have : oBar1 ≠ o := Ne.symm ho; simp [ho, this]
  have hKE : ((List.range T).map fun k => ((List.range N).map fun m =>
      if isLeader = true ∧ oKEmpty ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J then 1 else 0).sum).sum =
      if isLeader = true ∧ stageHit T N oKEmpty o J then 1 else 0 := by
    cases isLeader
    · simp
    · simp only [true_and]
      exact sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oKEmpty (fun _ _ _ _ h => by unfold oKEmpty at h; omega)
  have hVtE := sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oVtEmpty (fun _ _ _ _ h => by unfold oVtEmpty at h; omega)
  have hBar0 : (if oBar0 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) = if o = oBar0 ∧ J = 0 then 1 else 0 := by
    by_cases h : o = oBar0 ∧ J = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (oBar0 = o ∧ (0 : ℤ) = (J : ℤ)) := fun ⟨h1, h2⟩ => h ⟨h1.symm, by omega⟩
      simp [h, h']
  have hBar90 : (if oBar9 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) = if o = oBar9 ∧ J = 0 then 1 else 0 := by
    by_cases h : o = oBar9 ∧ J = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (oBar9 = o ∧ (0 : ℤ) = (J : ℤ)) := fun ⟨h1, h2⟩ => h ⟨h1.symm, by omega⟩
      simp [h, h']
  rw [hBar9, hBar10, hKE, hVtE, hBar0, hBar90]; omega

private theorem rContrib_wg2 {T N o J : Nat} (isL isLW isTMA : Bool) (hN : 1 ≤ N) :
    rContrib o (J : ℤ) (wg2Prog isL isLW isTMA T N) =
      (if o = oBar0 ∧ J = 0 then 1 else 0) +
      (if o = oBar8 ∧ J ≤ T then 1 else 0) +
      (if o = oBar9 ∧ 1 ≤ J ∧ J ≤ T * (N - 1) then 1 else 0) +
      (if o = oBar10 ∧ J < T * (N - 1) then 1 else 0) +
      ((if o = oBar1 ∧ J < 2 * T then 1 else 0) + (if isLW ∧ o = oBar1 ∧ J < 2 * T ∧ J % 2 = 1 then 1 else 0)) +
      (if isL ∧ stageHit T N oKEmpty o J then 1 else 0) +
      (if stageHit T N oVtEmpty o J then 1 else 0) +
      (if isTMA ∧ o = oBarO ∧ J < T then 1 else 0) +
      (if J = 0 ∧ wgHit T N 2 o then 1 else 0) := by
  have h1 : ∀ k, rContrib o (J : ℤ) (wg2Tile isL isLW isTMA N k) =
      (if oBar8 = o ∧ k + 1 = J then 1 else 0) +
      ((List.range (N - 1)).map fun m => if oBar9 = o ∧ k * (N - 1) + m + 1 = J then 1 else 0).sum +
      ((List.range (N - 1)).map fun m => if oBar10 = o ∧ k * (N - 1) + m = J then 1 else 0).sum +
      ((if oBar1 = o ∧ 2 * k = J then 1 else 0) + (if oBar1 = o ∧ 2 * k + 1 = J then 1 else 0)) +
      (if isLW = true ∧ oBar1 = o ∧ 2 * k + 1 = J then 1 else 0) +
      ((if isL = true ∧ oKEmpty (k * N % 2) = o ∧ k * N / 2 = J then 1 else 0) +
        ((List.range (N - 1)).map fun m => if isL = true ∧ oKEmpty ((k * N + m + 1) % 2) = o ∧ (k * N + m + 1) / 2 = J then 1 else 0).sum) +
      (((List.range (N - 1)).map fun m => if oVtEmpty ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J then 1 else 0).sum +
        (if oVtEmpty ((k * N + (N - 1)) % 2) = o ∧ (k * N + (N - 1)) / 2 = J then 1 else 0)) +
      (if isTMA = true ∧ oBarO = o ∧ k = J then 1 else 0) +
      ((if oWg 2 (2 * (k * N)) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) +
        ((List.range (N - 1)).map fun m =>
          (if oWg 2 (2 * (k * N + m) + 1) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) +
          (if oWg 2 (2 * (k * N + m) + 2) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0)).sum +
        (if oWg 2 (2 * (k * N + (N - 1)) + 1) = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0)) := by
    intro k
    have hBar9eq : ∀ m, (((k * (N - 1) + m : Nat) : ℤ) + 1 = (J : ℤ)) ↔ k * (N - 1) + m + 1 = J := fun m => by omega
    unfold wg2Tile
    cases isL <;> cases isLW <;> cases isTMA <;> (
      simp only [Bool.false_eq_true, ite_false, ite_true, rContrib_append, rContrib_flatMap, rContrib_actBarSync,
        rContrib_cons_waitP, rContrib_cons_contrib, rContrib_nil, Nat.add_zero, Nat.cast_inj, hBar9eq, true_and, false_and]
      simp_rw [sum_map_range_add]
      try simp only [sum_map_range_zero]
      omega)
  unfold wg2Prog
  simp only [rContrib_append, rContrib_flatMap, rContrib_actBarSync, rContrib_cons_waitP,
    rContrib_cons_contrib, rContrib_nil, Nat.add_zero, h1]
  rw [sum_map_range_add, sum_map_range_add, sum_map_range_add, sum_map_range_add,
      sum_map_range_add, sum_map_range_add, sum_map_range_add, sum_map_range_add]
  rw [sum_map_range_add (fun k => if oBar1 = o ∧ 2 * k = J then 1 else 0) (fun k => if oBar1 = o ∧ 2 * k + 1 = J then 1 else 0)]
  rw [sum_2d_head_inner hN (fun b => if isL = true ∧ oKEmpty (b % 2) = o ∧ b / 2 = J then 1 else 0),
      sum_2d_inner_tail hN (fun b => if oVtEmpty (b % 2) = o ∧ b / 2 = J then 1 else 0),
      sum_wg_tile (w := 2) hN]
  have hBar8 : (if oBar8 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) +
      ((List.range T).map fun k => if oBar8 = o ∧ k + 1 = J then 1 else 0).sum = if o = oBar8 ∧ J ≤ T then 1 else 0 := by
    by_cases ho : o = oBar8
    · subst ho; simp only [true_and, sum_range_ite_succ]
      by_cases hJ : J = 0
      · subst hJ; simp
      · have hJ' : (0 : ℤ) ≠ (J : ℤ) := by omega
        by_cases hle : J ≤ T <;> simp [hJ, hJ', hle] <;> omega
    · have : oBar8 ≠ o := Ne.symm ho; simp [ho, this]
  have hBar9 : ((List.range T).map fun k => ((List.range (N - 1)).map fun m => if oBar9 = o ∧ k * (N - 1) + m + 1 = J then 1 else 0).sum).sum =
      if o = oBar9 ∧ 1 ≤ J ∧ J ≤ T * (N - 1) then 1 else 0 := by
    by_cases ho : o = oBar9
    · subst ho; simp [sum_2d_rect_succ]
    · have : oBar9 ≠ o := Ne.symm ho; simp [ho, this]
  have hBar10 : ((List.range T).map fun k => ((List.range (N - 1)).map fun m => if oBar10 = o ∧ k * (N - 1) + m = J then 1 else 0).sum).sum =
      if o = oBar10 ∧ J < T * (N - 1) then 1 else 0 := by
    by_cases ho : o = oBar10
    · subst ho; simp [sum_2d_rect]
    · have : oBar10 ≠ o := Ne.symm ho; simp [ho, this]
  have hBar1 : ((List.range T).map fun k => if oBar1 = o ∧ 2 * k = J then 1 else 0).sum +
      ((List.range T).map fun k => if oBar1 = o ∧ 2 * k + 1 = J then 1 else 0).sum = if o = oBar1 ∧ J < 2 * T then 1 else 0 := by
    by_cases ho : o = oBar1
    · subst ho; simp only [true_and, sum_range_ite_even, sum_range_ite_odd]
      by_cases hlt : J < 2 * T
      · have : J % 2 = 0 ∨ J % 2 = 1 := by omega
        rcases this with hp | hp <;> simp [hlt, hp]
      · simp [hlt]
    · have : oBar1 ≠ o := Ne.symm ho; simp [ho, this]
  have hBar1W : ((List.range T).map fun k => if isLW = true ∧ oBar1 = o ∧ 2 * k + 1 = J then 1 else 0).sum =
      if isLW = true ∧ o = oBar1 ∧ J < 2 * T ∧ J % 2 = 1 then 1 else 0 := by
    cases isLW
    · simp
    · by_cases ho : o = oBar1
      · subst ho; simp [sum_range_ite_odd]
      · have : oBar1 ≠ o := Ne.symm ho; simp [ho, this]
  have hBarO : ((List.range T).map fun k => if isTMA = true ∧ oBarO = o ∧ k = J then 1 else 0).sum =
      if isTMA = true ∧ o = oBarO ∧ J < T then 1 else 0 := by
    cases isTMA
    · simp
    · by_cases ho : o = oBarO
      · subst ho; simp [sum_range_ite_eq]
      · have : oBarO ≠ o := Ne.symm ho; simp [ho, this]
  have hKE : ((List.range T).map fun k => ((List.range N).map fun m =>
      if isL = true ∧ oKEmpty ((k * N + m) % 2) = o ∧ (k * N + m) / 2 = J then 1 else 0).sum).sum =
      if isL = true ∧ stageHit T N oKEmpty o J then 1 else 0 := by
    cases isL
    · simp
    · simp only [true_and]
      exact sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oKEmpty (fun _ _ _ _ h => by unfold oKEmpty at h; omega)
  have hVtE := sum_2d_stage_obj (T := T) (N := N) (c := 1) hN o J oVtEmpty (fun _ _ _ _ h => by unfold oVtEmpty at h; omega)
  have hBar0 : (if oBar0 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) = if o = oBar0 ∧ J = 0 then 1 else 0 := by
    by_cases h : o = oBar0 ∧ J = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (oBar0 = o ∧ (0 : ℤ) = (J : ℤ)) := fun ⟨h1, h2⟩ => h ⟨h1.symm, by omega⟩
      simp [h, h']
  rw [hBar9, hBar10, hBar1W, hBarO, hKE, hVtE, hBar0]; omega

private theorem rContrib_copies {T N o J : Nat} (hN : 1 ≤ N) :
    (((List.range T).flatMap (copyThreadsTile N)).map (rContrib o (J : ℤ))).sum =
      (if o = oQFull ∧ J < T then 16384 else 0) +
      (if stageHit T N oVFull o J then 28672 else 0) +
      (if stageHit T N oKFull o J then 28672 else 0) := by
  rw [sum_map_flatMap]
  simp only [copyThreadsTile, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, sum_map_flatMap,
    rContrib_cons_waitP, rContrib_cons_contrib, rContrib_nil, Nat.add_zero, Int.ofNat_eq_natCast, Nat.cast_inj]
  have h1 : ∀ k,
      ((if oVFull (k * N % 2) = o ∧ k * N / 2 = J then 28672 else 0) +
      ((if oKFull (k * N % 2) = o ∧ k * N / 2 = J then 28672 else 0) +
      (if oQFull = o ∧ k = J then 16384 else 0)) +
      ((List.range (N - 1)).map fun m =>
        (if oVFull ((k * N + m + 1) % 2) = o ∧ (k * N + m + 1) / 2 = J then 28672 else 0) +
        (if oKFull ((k * N + m + 1) % 2) = o ∧ (k * N + m + 1) / 2 = J then 28672 else 0)).sum) =
      (if oQFull = o ∧ k = J then 16384 else 0) +
      ((if oVFull (k * N % 2) = o ∧ k * N / 2 = J then 28672 else 0) +
        ((List.range (N - 1)).map fun m => if oVFull ((k * N + m + 1) % 2) = o ∧ (k * N + m + 1) / 2 = J then 28672 else 0).sum) +
      ((if oKFull (k * N % 2) = o ∧ k * N / 2 = J then 28672 else 0) +
        ((List.range (N - 1)).map fun m => if oKFull ((k * N + m + 1) % 2) = o ∧ (k * N + m + 1) / 2 = J then 28672 else 0).sum) := by
    intro k; simp_rw [sum_map_range_add]; omega
  simp_rw [h1]
  rw [sum_map_range_add, sum_map_range_add]
  rw [sum_2d_head_inner hN (fun b => if oVFull (b % 2) = o ∧ b / 2 = J then 28672 else 0),
      sum_2d_head_inner hN (fun b => if oKFull (b % 2) = o ∧ b / 2 = J then 28672 else 0)]
  have hQ : ((List.range T).map fun k => if oQFull = o ∧ k = J then 16384 else 0).sum =
      if o = oQFull ∧ J < T then 16384 else 0 := by
    by_cases ho : o = oQFull
    · subst ho; simp [sum_range_ite_eq]
    · have : oQFull ≠ o := Ne.symm ho; simp [ho, this]
  have hVF := sum_2d_stage_obj (T := T) (N := N) (c := 28672) hN o J oVFull (fun _ _ _ _ h => by unfold oVFull at h; omega)
  have hKF := sum_2d_stage_obj (T := T) (N := N) (c := 28672) hN o J oKFull (fun _ _ _ _ h => by unfold oKFull at h; omega)
  rw [hQ, hVF, hKF]

private theorem rContrib_eq_sum_range (o : Nat) (J : ℤ) (l : List RAct) :
    rContrib o J l = ∑ i ∈ Finset.range l.length,
      match l[i]? with
      | some (.contrib o' a, n, _) => if o' = o ∧ n = J then a else 0
      | _ => 0 := by
  induction l with
  | nil => simp [rContrib]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [← ih, Nat.add_comm]
    rcases x with ⟨act, num, rk⟩
    cases act <;> rfl

private theorem events_contrib_sum_eq_R {thsR : Array (List RAct)}
    {M : SyncModel thsR.size} {P : SyncPlan thsR.size}
    (hprog : ∀ t : Fin thsR.size, M.prog t = (thsR[t.1]'t.2).map (·.1))
    (hnum : ∀ (t : Fin thsR.size) (i : Nat) (hi : i < (thsR[t.1]'t.2).length),
      P.num (t, i) = ((thsR[t.1]'t.2)[i]'hi).2.1)
    (o : Nat) (J : ℤ) :
    ∑ e ∈ M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = J), M.amount e =
      (thsR.toList.map (rContrib o J)).sum := by
  rw [Finset.sum_filter, SyncModel.events, Finset.sum_biUnion]
  · simp_rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    have hperT : ∀ t : Fin thsR.size,
        ∑ i ∈ Finset.range (M.prog t).length,
          (if M.contribObj? (t, i) = some o ∧ P.num (t, i) = J then M.amount (t, i) else 0) =
        rContrib o J (thsR[t.1]'t.2) := by
      intro t
      rw [rContrib_eq_sum_range, hprog t, List.length_map]
      apply Finset.sum_congr rfl
      intro i hi
      have hilt : i < (thsR[t.1]'t.2).length := Finset.mem_range.1 hi
      have hget : (thsR[t.1]'t.2)[i]? = some (thsR[t.1]'t.2)[i] := List.getElem?_eq_getElem hilt
      have hact : M.act t i = some ((thsR[t.1]'t.2)[i]'hilt).1 := by
        simp [SyncModel.act, hprog t, hilt]
      have hni : P.num (t, i) = ((thsR[t.1]'t.2)[i]'hilt).2.1 := hnum t i hilt
      rw [hget]
      rcases hxi : (thsR[t.1]'t.2)[i]'hilt with ⟨act, num, rk⟩
      rw [hxi] at hact hni
      cases act with
      | contrib o' amt =>
        simp only [SyncModel.contribObj?, SyncModel.actAt, SyncModel.amount, hact, hni, Option.some.injEq]
      | waitParity _ _ =>
        simp only [SyncModel.contribObj?, SyncModel.actAt, hact, reduceCtorEq, false_and, ite_false]
      | waitRound _ =>
        simp only [SyncModel.contribObj?, SyncModel.actAt, hact, reduceCtorEq, false_and, ite_false]
    simp_rw [hperT]
    trans (List.ofFn fun t : Fin thsR.size => rContrib o J (thsR[t.1]'t.2)).sum
    · rw [List.sum_ofFn]
    · congr 1
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList]
  · intro t₁ _ t₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨_, _, rfl⟩
    rcases he₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private theorem totalContrib_eq {T N o J : Nat} (hN : 1 ≤ N) (hT : T < 4294967296) (hNb : N < 4294967296) :
    ∑ e ∈ (fwd2DModel T N).events.filter
        (fun e => (fwd2DModel T N).contribObj? e = some o ∧ (fwd2DPlan T N).num e = (J : ℤ)),
      (fwd2DModel T N).amount e =
    (if o = oBar0 ∧ J = 0 then 384 else 0) +
    (if o = oBar1 ∧ J < 2 * T then (if J % 2 = 0 then 256 else 288) else 0) +
    (if o = oBar2 ∧ J < T * N then 128 else 0) +
    ((if o = oBar8 ∧ J < T then 32 else 0) + (if o = oBar8 ∧ J ≤ T then 256 else 0)) +
    ((if o = oBar9 ∧ J = 0 then 128 else 0) + (if o = oBar9 ∧ J < T * (N - 1) then 128 else 0) +
      (if o = oBar9 ∧ 1 ≤ J ∧ J ≤ T * (N - 1) then 128 else 0)) +
    (if o = oBar10 ∧ J < T * (N - 1) then 256 else 0) +
    (if o = oQFull ∧ J < T then 16385 else 0) +
    (if o = oBarO ∧ J < T then 1 else 0) +
    (if stageHit T N oVFull o J then 28673 else 0) +
    (if stageHit T N oKFull o J then 28673 else 0) +
    (if stageHit T N oVtFull o J then 128 else 0) +
    (if stageHit T N oVEmpty o J then 1 else 0) +
    (if stageHit T N oKEmpty o J then 2 else 0) +
    (if stageHit T N oVtEmpty o J then 256 else 0) +
    (if J = 0 ∧ copyHit T N o then 1 else 0) +
    (if J = 0 ∧ wgHit T N 1 o then 128 else 0) +
    (if J = 0 ∧ wgHit T N 2 o then 128 else 0) := by
  rw [events_contrib_sum_eq_R (thsR := allThreadsR T N) (fun _ => rfl)
        (fun t i hi => by simp [fwd2DPlan, List.getElem?_eq_getElem hi])]
  have hlist : (allThreadsR T N).toList =
      (List.range 384).map (ctaThreadProg T N) ++ (List.range T).flatMap (copyThreadsTile N) := rfl
  rw [hlist, List.map_append, List.sum_append, List.map_map, rContrib_copies hN]
  have hcta : ((List.range 384).map (rContrib o (J : ℤ) ∘ ctaThreadProg T N)).sum =
      rContrib o (J : ℤ) (prod0Prog T N) +
      31 * rContrib o (J : ℤ) (prodW0Prog T N) +
      96 * rContrib o (J : ℤ) (prodRestProg T N) +
      rContrib o (J : ℤ) (wg1Prog true T N) +
      127 * rContrib o (J : ℤ) (wg1Prog false T N) +
      rContrib o (J : ℤ) (wg2Prog true false false T N) +
      95 * rContrib o (J : ℤ) (wg2Prog false false false T N) +
      rContrib o (J : ℤ) (wg2Prog false true true T N) +
      31 * rContrib o (J : ℤ) (wg2Prog false true false T N) := by
    simpa [Function.comp_def, ctaThreadProg] using sum_range_384_roles
      (fun t => rContrib o (J : ℤ) (ctaThreadProg T N t))
      (rContrib o (J : ℤ) (prod0Prog T N))
      (rContrib o (J : ℤ) (prodW0Prog T N))
      (rContrib o (J : ℤ) (prodRestProg T N))
      (rContrib o (J : ℤ) (wg1Prog true T N))
      (rContrib o (J : ℤ) (wg1Prog false T N))
      (rContrib o (J : ℤ) (wg2Prog true false false T N))
      (rContrib o (J : ℤ) (wg2Prog false false false T N))
      (rContrib o (J : ℤ) (wg2Prog false true true T N))
      (rContrib o (J : ℤ) (wg2Prog false true false T N))
      (by simp [ctaThreadProg])
      (fun t h1 h2 => by simp [ctaThreadProg, show (t == 0) = false by rw [beq_eq_false_iff_ne]; omega, h2])
      (fun t h1 h2 => by simp [ctaThreadProg, show (t == 0) = false by rw [beq_eq_false_iff_ne]; omega, show ¬ t < 32 by omega, h2])
      (by simp [ctaThreadProg])
      (fun t h1 h2 => by simp [ctaThreadProg, show (t == 0) = false by rw [beq_eq_false_iff_ne]; omega, show ¬ t < 32 by omega, show ¬ t < 128 by omega, show (t == 128) = false by rw [beq_eq_false_iff_ne]; omega, h2])
      (by simp [ctaThreadProg])
      (fun t h1 h2 => by simp [ctaThreadProg, show (t == 0) = false by rw [beq_eq_false_iff_ne]; omega, show ¬ t < 32 by omega, show ¬ t < 128 by omega, show (t == 128) = false by rw [beq_eq_false_iff_ne]; omega, show ¬ t < 256 by omega, show (t == 256) = false by rw [beq_eq_false_iff_ne]; omega, h2])
      (by simp [ctaThreadProg])
      (fun t h1 h2 => by simp [ctaThreadProg, show (t == 0) = false by rw [beq_eq_false_iff_ne]; omega, show ¬ t < 32 by omega, show ¬ t < 128 by omega, show (t == 128) = false by rw [beq_eq_false_iff_ne]; omega, show ¬ t < 256 by omega, show (t == 256) = false by rw [beq_eq_false_iff_ne]; omega, show ¬ t < 352 by omega, show (t == 352) = false by rw [beq_eq_false_iff_ne]; omega])
  rw [hcta, rContrib_prod0 hN hT hNb, rContrib_prodW0 hN, rContrib_prodRest hN,
      rContrib_wg1 true hN, rContrib_wg1 false hN,
      rContrib_wg2 true false false hN, rContrib_wg2 false false false hN,
      rContrib_wg2 false true true hN, rContrib_wg2 false true false hN]
  have hBar1 : (if o = oBar1 ∧ J < 2 * T then (if J % 2 = 0 then 256 else 288) else 0) =
      256 * (if o = oBar1 ∧ J < 2 * T then 1 else 0) +
      32 * (if o = oBar1 ∧ J < 2 * T ∧ J % 2 = 1 then 1 else 0) := by
    by_cases h1 : o = oBar1 ∧ J < 2 * T
    · have : J % 2 = 0 ∨ J % 2 = 1 := by omega
      rcases this with hp | hp <;> simp [h1, hp]
    · simp [h1, show ¬ (o = oBar1 ∧ J < 2 * T ∧ J % 2 = 1) from fun ⟨a, b, _⟩ => h1 ⟨a, b⟩]
  have hite : ∀ (p : Prop) [Decidable p] (c : Nat), (if p then c else 0) = c * (if p then 1 else 0) :=
    fun p _ c => by by_cases hp : p <;> simp [hp]
  rw [hBar1]
  simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte]
  rw [hite (o = oBar0 ∧ J = 0) 384, hite (o = oBar2 ∧ J < T * N) 128,
      hite (o = oBar8 ∧ J < T) 32, hite (o = oBar8 ∧ J ≤ T) 256,
      hite (o = oBar9 ∧ J = 0) 128, hite (o = oBar9 ∧ J < T * (N - 1)) 128,
      hite (o = oBar9 ∧ 1 ≤ J ∧ J ≤ T * (N - 1)) 128,
      hite (o = oBar10 ∧ J < T * (N - 1)) 256,
      hite (o = oQFull ∧ J < T) 16385, hite (o = oQFull ∧ J < T) 16384,
      hite (stageHit T N oVFull o J) 28673, hite (stageHit T N oVFull o J) 28672,
      hite (stageHit T N oKFull o J) 28673, hite (stageHit T N oKFull o J) 28672,
      hite (stageHit T N oVtFull o J) 128, hite (stageHit T N oKEmpty o J) 2,
      hite (stageHit T N oVtEmpty o J) 256,
      hite (J = 0 ∧ wgHit T N 1 o) 128, hite (J = 0 ∧ wgHit T N 2 o) 128]
  omega

private theorem copyHit_mod5 {T N o : Nat} (h : copyHit T N o) : o % 5 = 2 := by
  rcases h with ⟨k, _, rfl | rfl | rfl⟩ | ⟨k, _, m, _, rfl | rfl⟩ <;> unfold oCopy <;> omega

private theorem wgHit_mod5 {T N w o : Nat} (h : wgHit T N w o) : o % 5 = 3 := by
  rcases h with ⟨idx, _, rfl⟩; unfold oWg; omega

private theorem wgHit_disj {T N o : Nat} (h1 : wgHit T N 1 o) (h2 : wgHit T N 2 o) : False := by
  rcases h1 with ⟨i1, _, rfl⟩; rcases h2 with ⟨i2, _, h⟩
  unfold oWg at h
  have hp : Nat.pair 1 i1 = Nat.pair 2 i2 := by omega
  have hu := congrArg Nat.unpair hp; simp [Nat.unpair_pair] at hu

theorem fwd2D_exact {T N : Nat} (hN : 1 ≤ N) (hT : T < 4294967296) (hNb : N < 4294967296) :
    (fwd2DModel T N).Exact (fwd2DPlan T N) := by
  have hZeroHit : ∀ o, o % 5 ≠ 2 → ¬ copyHit T N o := fun o hne hc => hne (copyHit_mod5 hc)
  have hZeroWg : ∀ o w, o % 5 ≠ 3 → ¬ wgHit T N w o := fun o _ hne hw => hne (wgHit_mod5 hw)
  have hCloseStatic : ∀ (o J : Nat), o % 5 ≠ 2 → o % 5 ≠ 3 →
      (if J = 0 ∧ copyHit T N o then 1 else 0) = 0 ∧
      (if J = 0 ∧ wgHit T N 1 o then 128 else 0) = 0 ∧
      (if J = 0 ∧ wgHit T N 2 o then 128 else 0) = 0 := fun o J h2 h3 =>
    ⟨by simp [hZeroHit o h2], by simp [hZeroWg o 1 h3], by simp [hZeroWg o 2 h3]⟩
  refine ⟨fwd2D_need_pos T N, fwd2D_exact_contrib hN, ?_, ?_⟩
  · -- Exact.sum
    intro o J hJ
    rw [totalContrib_eq hN hT hNb]
    dsimp only [fwd2DModel, fwd2DPlan] at hJ ⊢
    by_cases h1 : o = oBar0
    · subst h1; simp only [fwd2DPhases_oBar0] at hJ
      have hc := hCloseStatic oBar0 J (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty, show J = 0 by omega]
    by_cases h2 : o = oBar1
    · subst h2; simp only [fwd2DPhases_oBar1] at hJ
      have hc := hCloseStatic oBar1 J (by decide) (by decide)
      by_cases hp : J % 2 = 0 <;>
        (rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, hp, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty])
    by_cases h3 : o = oBar2
    · subst h3; simp only [fwd2DPhases_oBar2] at hJ
      have hc := hCloseStatic oBar2 J (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h4 : o = oBar8
    · subst h4; simp only [fwd2DPhases_oBar8] at hJ
      have hc := hCloseStatic oBar8 J (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, show J ≤ T by omega, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h5 : o = oBar9
    · subst h5; simp only [fwd2DPhases_oBar9] at hJ
      have hc := hCloseStatic oBar9 J (by decide) (by decide)
      by_cases hJ0 : J = 0
      · subst hJ0
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · have hge : 1 ≤ J ∧ J ≤ T * (N - 1) := by omega
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, hJ0, hge, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h6 : o = oBar10
    · subst h6; simp only [fwd2DPhases_oBar10] at hJ
      have hc := hCloseStatic oBar10 J (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h7 : o = oQFull
    · subst h7; simp only [fwd2DPhases_oQFull] at hJ
      have hc := hCloseStatic oQFull J (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h8 : o = oBarO
    · subst h8; simp only [fwd2DPhases_oBarO] at hJ
      have hc := hCloseStatic oBarO J (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h9 : o = oVFull 0 ∨ o = oVFull 1
    · rcases h9 with rfl | rfl
      · simp only [fwd2DPhases_oVFull0] at hJ
        have hc := hCloseStatic (oVFull 0) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · simp only [fwd2DPhases_oVFull1] at hJ
        have hc := hCloseStatic (oVFull 1) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h10 : o = oKFull 0 ∨ o = oKFull 1
    · rcases h10 with rfl | rfl
      · simp only [fwd2DPhases_oKFull0] at hJ
        have hc := hCloseStatic (oKFull 0) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · simp only [fwd2DPhases_oKFull1] at hJ
        have hc := hCloseStatic (oKFull 1) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h11 : o = oVtFull 0 ∨ o = oVtFull 1
    · rcases h11 with rfl | rfl
      · simp only [fwd2DPhases_oVtFull0] at hJ
        have hc := hCloseStatic (oVtFull 0) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · simp only [fwd2DPhases_oVtFull1] at hJ
        have hc := hCloseStatic (oVtFull 1) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h12 : o = oVEmpty 0 ∨ o = oVEmpty 1
    · rcases h12 with rfl | rfl
      · simp only [fwd2DPhases_oVEmpty0] at hJ
        have hc := hCloseStatic (oVEmpty 0) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · simp only [fwd2DPhases_oVEmpty1] at hJ
        have hc := hCloseStatic (oVEmpty 1) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h13 : o = oKEmpty 0 ∨ o = oKEmpty 1
    · rcases h13 with rfl | rfl
      · simp only [fwd2DPhases_oKEmpty0] at hJ
        have hc := hCloseStatic (oKEmpty 0) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · simp only [fwd2DPhases_oKEmpty1] at hJ
        have hc := hCloseStatic (oKEmpty 1) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h14 : o = oVtEmpty 0 ∨ o = oVtEmpty 1
    · rcases h14 with rfl | rfl
      · simp only [fwd2DPhases_oVtEmpty0] at hJ
        have hc := hCloseStatic (oVtEmpty 0) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · simp only [fwd2DPhases_oVtEmpty1] at hJ
        have hc := hCloseStatic (oVtEmpty 1) J (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2]; simp [hJ, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    have hns : ∀ (f : Nat → Nat), ¬ (o = f 0 ∨ o = f 1) → ¬ stageHit T N f o J := by
      intro f hne hs; rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne (Or.inl rfl)
      · exact hne (Or.inr rfl)
    have hnotStatic : (o == oBar0) = false ∧ (o == oBar1) = false ∧ (o == oBar2) = false ∧
        (o == oBar8) = false ∧ (o == oBar9) = false ∧ (o == oBar10) = false ∧
        (o == oQFull) = false ∧ (o == oBarO) = false ∧
        (o == oVFull 0) = false ∧ (o == oVFull 1) = false ∧
        (o == oKFull 0) = false ∧ (o == oKFull 1) = false ∧
        (o == oVtFull 0) = false ∧ (o == oVtFull 1) = false ∧
        (o == oVEmpty 0) = false ∧ (o == oVEmpty 1) = false ∧
        (o == oKEmpty 0) = false ∧ (o == oKEmpty 1) = false ∧
        (o == oVtEmpty 0) = false ∧ (o == oVtEmpty 1) = false := by
      refine ⟨beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2, beq_eq_false_iff_ne.2 h3,
        beq_eq_false_iff_ne.2 h4, beq_eq_false_iff_ne.2 h5, beq_eq_false_iff_ne.2 h6,
        beq_eq_false_iff_ne.2 h7, beq_eq_false_iff_ne.2 h8,
        beq_eq_false_iff_ne.2 (fun h => h9 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h9 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h10 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h10 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h11 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h11 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h12 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h12 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h13 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h13 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h14 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h14 (Or.inr h))⟩
    by_cases h15 : o % 5 = 2
    · have hph : fwd2DPhases T N o = if copyHit T N o then 1 else 0 := by
        unfold fwd2DPhases copyHit; simp [hnotStatic, h15]
      rw [hph] at hJ
      have hc : copyHit T N o := by by_contra hn; simp [hn] at hJ
      have hJ0 : J = 0 := by simp [hc] at hJ; omega
      subst hJ0
      simp [fwd2DNeed, hnotStatic, h1, h2, h3, h4, h5, h6, h7, h8, h15, hc,
        hns oVFull h9, hns oKFull h10, hns oVtFull h11, hns oVEmpty h12, hns oKEmpty h13, hns oVtEmpty h14,
        hZeroWg o 1 (by omega), hZeroWg o 2 (by omega)]
    by_cases h16 : o % 5 = 3
    · have hph : fwd2DPhases T N o = if wgHit T N 1 o ∨ wgHit T N 2 o then 1 else 0 := by
        unfold fwd2DPhases wgHit
        simp only [hnotStatic, h16, show (o % 5 == 2) = false by rw [beq_eq_false_iff_ne]; omega,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        have hiff : (∃ idx < 2 * (T * N), o = oWg 1 idx ∨ o = oWg 2 idx) ↔
            ((∃ idx < 2 * (T * N), o = oWg 1 idx) ∨ (∃ idx < 2 * (T * N), o = oWg 2 idx)) := by
          constructor
          · rintro ⟨i, hi, h | h⟩; exact Or.inl ⟨i, hi, h⟩; exact Or.inr ⟨i, hi, h⟩
          · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩); exact ⟨i, hi, Or.inl h⟩; exact ⟨i, hi, Or.inr h⟩
        simp [hiff]
      rw [hph] at hJ
      have hw : wgHit T N 1 o ∨ wgHit T N 2 o := by by_contra hn; simp [hn] at hJ
      have hJ0 : J = 0 := by simp [hw] at hJ; omega
      subst hJ0
      rcases hw with hw1 | hw2
      · have hnw2 : ¬ wgHit T N 2 o := fun h => wgHit_disj hw1 h
        simp [fwd2DNeed, hnotStatic, h1, h2, h3, h4, h5, h6, h7, h8, h16, hw1, hnw2,
          hns oVFull h9, hns oKFull h10, hns oVtFull h11, hns oVEmpty h12, hns oKEmpty h13, hns oVtEmpty h14,
          hZeroHit o (by omega)]
      · have hnw1 : ¬ wgHit T N 1 o := fun h => wgHit_disj h hw2
        simp [fwd2DNeed, hnotStatic, h1, h2, h3, h4, h5, h6, h7, h8, h16, hnw1, hw2,
          hns oVFull h9, hns oKFull h10, hns oVtFull h11, hns oVEmpty h12, hns oKEmpty h13, hns oVtEmpty h14,
          hZeroHit o (by omega)]
    · have hph : fwd2DPhases T N o = 0 := by
        unfold fwd2DPhases
        simp [hnotStatic, show (o % 5 == 2) = false by rw [beq_eq_false_iff_ne]; omega,
          show (o % 5 == 3) = false by rw [beq_eq_false_iff_ne]; omega]
      omega
  · -- Exact.rest
    intro o
    rw [totalContrib_eq hN hT hNb]
    rw [show (fwd2DPlan T N).phases o = fwd2DPhases T N o from rfl]
    change _ < fwd2DNeed o (fwd2DPhases T N o)
    by_cases h1 : o = oBar0
    · subst h1; have hc := hCloseStatic oBar0 (fwd2DPhases T N oBar0) (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oBar0]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h2 : o = oBar1
    · subst h2; have hc := hCloseStatic oBar1 (fwd2DPhases T N oBar1) (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oBar1]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h3 : o = oBar2
    · subst h3; have hc := hCloseStatic oBar2 (fwd2DPhases T N oBar2) (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oBar2]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h4 : o = oBar8
    · subst h4; have hc := hCloseStatic oBar8 (fwd2DPhases T N oBar8) (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oBar8]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h5 : o = oBar9
    · subst h5; have hc := hCloseStatic oBar9 (fwd2DPhases T N oBar9) (by decide) (by decide)
      by_cases hM : T * (N - 1) = 0
      · rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oBar9]; simp [hM, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · have hpos : 1 ≤ T * (N - 1) := by omega
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oBar9]; simp [hM, hpos, stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h6 : o = oBar10
    · subst h6; have hc := hCloseStatic oBar10 (fwd2DPhases T N oBar10) (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oBar10]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h7 : o = oQFull
    · subst h7; have hc := hCloseStatic oQFull (fwd2DPhases T N oQFull) (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oQFull]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h8 : o = oBarO
    · subst h8; have hc := hCloseStatic oBarO (fwd2DPhases T N oBarO) (by decide) (by decide)
      rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oBarO]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
        oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h9 : o = oVFull 0 ∨ o = oVFull 1
    · rcases h9 with rfl | rfl
      · have hc := hCloseStatic (oVFull 0) (fwd2DPhases T N (oVFull 0)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oVFull0]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · have hc := hCloseStatic (oVFull 1) (fwd2DPhases T N (oVFull 1)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oVFull1]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h10 : o = oKFull 0 ∨ o = oKFull 1
    · rcases h10 with rfl | rfl
      · have hc := hCloseStatic (oKFull 0) (fwd2DPhases T N (oKFull 0)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oKFull0]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · have hc := hCloseStatic (oKFull 1) (fwd2DPhases T N (oKFull 1)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oKFull1]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h11 : o = oVtFull 0 ∨ o = oVtFull 1
    · rcases h11 with rfl | rfl
      · have hc := hCloseStatic (oVtFull 0) (fwd2DPhases T N (oVtFull 0)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oVtFull0]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · have hc := hCloseStatic (oVtFull 1) (fwd2DPhases T N (oVtFull 1)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oVtFull1]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h12 : o = oVEmpty 0 ∨ o = oVEmpty 1
    · rcases h12 with rfl | rfl
      · have hc := hCloseStatic (oVEmpty 0) (fwd2DPhases T N (oVEmpty 0)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oVEmpty0]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · have hc := hCloseStatic (oVEmpty 1) (fwd2DPhases T N (oVEmpty 1)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oVEmpty1]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h13 : o = oKEmpty 0 ∨ o = oKEmpty 1
    · rcases h13 with rfl | rfl
      · have hc := hCloseStatic (oKEmpty 0) (fwd2DPhases T N (oKEmpty 0)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oKEmpty0]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · have hc := hCloseStatic (oKEmpty 1) (fwd2DPhases T N (oKEmpty 1)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oKEmpty1]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    by_cases h14 : o = oVtEmpty 0 ∨ o = oVtEmpty 1
    · rcases h14 with rfl | rfl
      · have hc := hCloseStatic (oVtEmpty 0) (fwd2DPhases T N (oVtEmpty 0)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oVtEmpty0]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
      · have hc := hCloseStatic (oVtEmpty 1) (fwd2DPhases T N (oVtEmpty 1)) (by decide) (by decide)
        rw [hc.1, hc.2.1, hc.2.2, fwd2DPhases_oVtEmpty1]; simp [stageHit, fwd2DNeed, oBar0, oBar1, oBar2, oBar8, oBar9, oBar10, oQFull, oBarO,
          oVFull, oKFull, oVtFull, oVEmpty, oKEmpty, oVtEmpty]
    have hns : ∀ (f : Nat → Nat), ¬ (o = f 0 ∨ o = f 1) → ¬ stageHit T N f o (fwd2DPhases T N o) := by
      intro f hne hs; rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne (Or.inl rfl)
      · exact hne (Or.inr rfl)
    have hnotStatic : (o == oBar0) = false ∧ (o == oBar1) = false ∧ (o == oBar2) = false ∧
        (o == oBar8) = false ∧ (o == oBar9) = false ∧ (o == oBar10) = false ∧
        (o == oQFull) = false ∧ (o == oBarO) = false ∧
        (o == oVFull 0) = false ∧ (o == oVFull 1) = false ∧
        (o == oKFull 0) = false ∧ (o == oKFull 1) = false ∧
        (o == oVtFull 0) = false ∧ (o == oVtFull 1) = false ∧
        (o == oVEmpty 0) = false ∧ (o == oVEmpty 1) = false ∧
        (o == oKEmpty 0) = false ∧ (o == oKEmpty 1) = false ∧
        (o == oVtEmpty 0) = false ∧ (o == oVtEmpty 1) = false := by
      refine ⟨beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2, beq_eq_false_iff_ne.2 h3,
        beq_eq_false_iff_ne.2 h4, beq_eq_false_iff_ne.2 h5, beq_eq_false_iff_ne.2 h6,
        beq_eq_false_iff_ne.2 h7, beq_eq_false_iff_ne.2 h8,
        beq_eq_false_iff_ne.2 (fun h => h9 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h9 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h10 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h10 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h11 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h11 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h12 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h12 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h13 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h13 (Or.inr h)),
        beq_eq_false_iff_ne.2 (fun h => h14 (Or.inl h)), beq_eq_false_iff_ne.2 (fun h => h14 (Or.inr h))⟩
    have hcp : ¬ (fwd2DPhases T N o = 0 ∧ copyHit T N o) := by
      rintro ⟨h0, hc⟩
      have hm := copyHit_mod5 hc
      have : fwd2DPhases T N o = 1 := by
        unfold fwd2DPhases
        simp only [hnotStatic, hm, beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact ite_eq_left hc
      omega
    have hwg1 : ¬ (fwd2DPhases T N o = 0 ∧ wgHit T N 1 o) := by
      rintro ⟨h0, hw⟩
      have hm := wgHit_mod5 hw
      have : fwd2DPhases T N o = 1 := by
        unfold fwd2DPhases
        simp only [hnotStatic, hm, show (3 == 2) = false from rfl, beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rcases hw with ⟨i, hi, heq⟩
        exact ite_eq_left (⟨i, hi, Or.inl heq⟩ : ∃ idx < 2 * (T * N), o = oWg 1 idx ∨ o = oWg 2 idx)
      omega
    have hwg2 : ¬ (fwd2DPhases T N o = 0 ∧ wgHit T N 2 o) := by
      rintro ⟨h0, hw⟩
      have hm := wgHit_mod5 hw
      have : fwd2DPhases T N o = 1 := by
        unfold fwd2DPhases
        simp only [hnotStatic, hm, show (3 == 2) = false from rfl, beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rcases hw with ⟨i, hi, heq⟩
        exact ite_eq_left (⟨i, hi, Or.inr heq⟩ : ∃ idx < 2 * (T * N), o = oWg 1 idx ∨ o = oWg 2 idx)
      omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, hns oVFull h9, hns oKFull h10, hns oVtFull h11,
      hns oVEmpty h12, hns oKEmpty h13, hns oVtEmpty h14, hcp, hwg1, hwg2, false_and, ↓reduceIte, Nat.add_zero]
    exact fwd2D_need_pos T N o (fwd2DPhases T N o)

end ExactSum

/-! ## 9. Constant-Length Milestone Indexing, Role Classification & `WellNumberedHB` -/

section Milestones

private theorem before_of_prog_lt {K : Nat} {M : SyncModel K} {P : SyncPlan K} {t : Fin K} {i j : Nat}
    (hij : i < j) (hj : j < (M.prog t).length) :
    M.Before P (t, i) (t, j) :=
  SyncModel.Before.of_prog hij hj

private theorem before_of_phase {K : Nat} {M : SyncModel K} {P : SyncPlan K} {a b : SyncEv K} {o : Nat}
    (ha : M.contribObj? a = some o) (hb : M.waitObj? b = some o) (hn : P.num a = P.num b) :
    M.Before P a b := fun _ hts => hts a b (SyncModel.Edge.phase ha hb hn)

private theorem before_trans {K : Nat} {M : SyncModel K} {P : SyncPlan K} {a b c : SyncEv K}
    (h1 : M.Before P a b) (h2 : M.Before P b c) : M.Before P a c :=
  fun ts hts => lt_trans (h1 ts hts) (h2 ts hts)

private theorem getElem?_append_left {α : Type} {xs ys : List α} {i : Nat} (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega), List.getElem_append_left hi,
      List.getElem?_eq_getElem hi]

private theorem getElem?_append_right {α : Type} {xs ys : List α} {i : Nat} (hi : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? := by
  by_cases hlt : i < xs.length + ys.length
  · rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega), List.getElem_append_right hi,
        List.getElem?_eq_getElem (by omega)]
  · rw [List.getElem?_eq_none (by rw [List.length_append]; omega), List.getElem?_eq_none (by omega)]

private theorem getElem?_pre_flatMap_post {α : Type} {pre post : List α} {n L : Nat} {f : Nat → List α}
    (hlen : ∀ k < n, (f k).length = L) {k j : Nat} (hk : k < n) (hj : j < L) :
    (pre ++ (List.range n).flatMap f ++ post)[pre.length + k * L + j]? = (f k)[j]? := by
  have hfl : ((List.range n).flatMap f).length = n * L := by
    rw [flatMap_length_const (L := L) (fun x hx => hlen x (by rw [List.mem_range] at hx; omega))]; simp
  have hlt : k * L + j < n * L := by
    have : (k + 1) * L ≤ n * L := Nat.mul_le_mul_right L hk
    rw [Nat.add_mul, one_mul] at this; omega
  rw [getElem?_append_left (by rw [List.length_append, hfl]; omega),
      getElem?_append_right (by omega),
      show pre.length + k * L + j - pre.length = k * L + j by omega]
  exact getElem?_flatMap_const hlen hk hj

private theorem getElem?_pre_flatMap_post_left {α : Type} {pre post : List α} {n : Nat} {f : Nat → List α}
    {j : Nat} (hj : j < pre.length) :
    (pre ++ (List.range n).flatMap f ++ post)[j]? = pre[j]? := by
  rw [getElem?_append_left (by rw [List.length_append]; omega), getElem?_append_left hj]

private theorem getElem?_pre_flatMap_post_right {α : Type} {pre post : List α} {n L : Nat} {f : Nat → List α}
    (hlen : ∀ k < n, (f k).length = L) {j : Nat} :
    (pre ++ (List.range n).flatMap f ++ post)[pre.length + n * L + j]? = post[j]? := by
  have hfl : ((List.range n).flatMap f).length = n * L := by
    rw [flatMap_length_const (L := L) (fun x hx => hlen x (by rw [List.mem_range] at hx; omega))]; simp
  rw [getElem?_append_right (by rw [List.length_append, hfl]; omega), List.length_append, hfl,
      show pre.length + n * L + j - (pre.length + n * L) = j by omega]

private theorem inv_pre_flatMap_post {α : Type} {pre post : List α} {n L : Nat} {f : Nat → List α}
    (hlen : ∀ k < n, (f k).length = L) {idx : Nat} {x : α}
    (hget : (pre ++ (List.range n).flatMap f ++ post)[idx]? = some x) :
    (idx < pre.length ∧ pre[idx]? = some x) ∨
    (∃ k < n, ∃ j < L, idx = pre.length + k * L + j ∧ (f k)[j]? = some x) ∨
    (pre.length + n * L ≤ idx ∧ post[idx - (pre.length + n * L)]? = some x) := by
  have hfl : ((List.range n).flatMap f).length = n * L := by
    rw [flatMap_length_const (L := L) (fun x hx => hlen x (by rw [List.mem_range] at hx; omega))]; simp
  by_cases h1 : idx < pre.length
  · left; refine ⟨h1, ?_⟩
    rw [getElem?_pre_flatMap_post_left h1] at hget; exact hget
  · by_cases h2 : idx < pre.length + n * L
    · right; left
      have hLpos : 0 < L := by
        by_contra hL0; have hL : L = 0 := by omega
        subst hL; rw [Nat.mul_zero, Nat.add_zero] at h2; omega
      let rem := idx - pre.length
      have hrem : rem < n * L := by omega
      have hk : rem / L < n := (Nat.div_lt_iff_lt_mul hLpos).2 hrem
      have hj : rem % L < L := Nat.mod_lt rem hLpos
      have hidx : idx = pre.length + (rem / L) * L + (rem % L) := by
        have hdm := Nat.div_add_mod rem L; rw [Nat.mul_comm] at hdm; omega
      refine ⟨rem / L, hk, rem % L, hj, hidx, ?_⟩
      rw [hidx, getElem?_pre_flatMap_post hlen hk hj] at hget; exact hget
    · right; right; refine ⟨by omega, ?_⟩
      rw [getElem?_append_right (by rw [List.length_append, hfl]; omega),
          List.length_append, hfl] at hget
      exact hget

private theorem inv_pre_flatMap {α : Type} {pre : List α} {n L : Nat} {f : Nat → List α}
    (hlen : ∀ k < n, (f k).length = L) {idx : Nat} {x : α}
    (hget : (pre ++ (List.range n).flatMap f)[idx]? = some x) :
    (idx < pre.length ∧ pre[idx]? = some x) ∨
    (∃ k < n, ∃ j < L, idx = pre.length + k * L + j ∧ (f k)[j]? = some x) := by
  have hget' : (pre ++ (List.range n).flatMap f ++ [])[idx]? = some x := by simpa using hget
  rcases inv_pre_flatMap_post hlen hget' with h | h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · simp at h

-- Exact constant lengths
abbrev Lprod0 (N : Nat) : Nat := 17 + 12 * (N - 1)
abbrev LprodW0 (N : Nat) : Nat := 8 + 5 * (N - 1)
abbrev LprodRest (N : Nat) : Nat := 6 + 5 * (N - 1)
abbrev Lwg1 (isL : Bool) (N : Nat) : Nat := (12 + if isL then 1 else 0) + (10 + if isL then 1 else 0) * (N - 1)
abbrev Lwg2 (isL isLW isTMA : Bool) (N : Nat) : Nat :=
  (12 + (if isL then 1 else 0) + (if isLW then 2 else 0) + (if isTMA then 1 else 0)) + (8 + if isL then 1 else 0) * (N - 1)

private theorem len_prod0Tile (N k : Nat) : (prod0Tile N k).length = Lprod0 N := by
  unfold prod0Tile actBarSync Lprod0
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_length_const (L := 12) (fun _ _ => by simp)]; simp; omega

private theorem len_prodW0Tile (N k : Nat) : (prodW0Tile N k).length = LprodW0 N := by
  unfold prodW0Tile actBarSync LprodW0
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_length_const (L := 5) (fun _ _ => by simp)]; simp; omega

private theorem len_prodRestTile (N k : Nat) : (prodRestTile N k).length = LprodRest N := by
  unfold prodRestTile actBarSync LprodRest
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_length_const (L := 5) (fun _ _ => by simp)]; simp; omega

private theorem len_wg1Tile (isL : Bool) (N k : Nat) : (wg1Tile isL N k).length = Lwg1 isL N := by
  unfold wg1Tile actBarSync Lwg1
  cases isL <;> (
    simp only [Bool.false_eq_true, ite_false, ite_true, List.length_append, List.length_cons, List.length_nil]
    first
    | (rw [flatMap_length_const (L := 11) (fun _ _ => by simp)]; simp; omega)
    | (rw [flatMap_length_const (L := 10) (fun _ _ => by simp)]; simp; omega))

private theorem len_wg2Tile (isL isLW isTMA : Bool) (N k : Nat) :
    (wg2Tile isL isLW isTMA N k).length = Lwg2 isL isLW isTMA N := by
  unfold wg2Tile actBarSync Lwg2
  cases isL <;> cases isLW <;> cases isTMA <;> (
    simp only [Bool.false_eq_true, ite_false, ite_true, List.length_append, List.length_cons, List.length_nil]
    first
    | (rw [flatMap_length_const (L := 9) (fun _ _ => by simp)]; simp; omega)
    | (rw [flatMap_length_const (L := 8) (fun _ _ => by simp)]; simp; omega))

private theorem len_copyThreadsTile (N k : Nat) : (copyThreadsTile N k).length = 3 + 2 * (N - 1) := by
  unfold copyThreadsTile
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_length_const (L := 2) (fun _ _ => rfl)]; simp; omega

private theorem len_allThreadsR (T N : Nat) : (allThreadsR T N).size = 384 + T * (3 + 2 * (N - 1)) := by
  unfold allThreadsR
  rw [List.size_toArray, List.length_append, List.length_map, List.length_range]
  rw [flatMap_length_const (L := 3 + 2 * (N - 1)) (fun k _ => len_copyThreadsTile N k)]
  simp

private theorem cta_lt_size (T N tid : Nat) (h : tid < 384) : tid < (allThreadsR T N).size := by
  rw [len_allThreadsR]; omega

private theorem allThreadsR_cta {T N tid : Nat} (h : tid < 384) :
    (allThreadsR T N)[tid]'(cta_lt_size T N tid h) = ctaThreadProg T N tid := by
  simp [allThreadsR, List.getElem_append_left, h]

private theorem allThreadsR_getElem?_eq {T N : Nat} (t : Fin (allThreadsR T N).size) :
    ((List.range 384).map (ctaThreadProg T N) ++ (List.range T).flatMap (copyThreadsTile N))[t.1]? =
    some ((allThreadsR T N)[t.1]'t.2) := by
  have hlt : t.1 < ((List.range 384).map (ctaThreadProg T N) ++ (List.range T).flatMap (copyThreadsTile N)).length := by
    simpa [allThreadsR] using t.2
  rw [List.getElem?_eq_getElem hlt]
  simp [allThreadsR]

private theorem classify_thread (T N : Nat) (t : Fin (allThreadsR T N).size) :
    ((allThreadsR T N)[t.1]'t.2 = prod0Prog T N) ∨
    ((allThreadsR T N)[t.1]'t.2 = prodW0Prog T N) ∨
    ((allThreadsR T N)[t.1]'t.2 = prodRestProg T N) ∨
    (∃ isL, (allThreadsR T N)[t.1]'t.2 = wg1Prog isL T N) ∨
    (∃ isL isLW isTMA, (allThreadsR T N)[t.1]'t.2 = wg2Prog isL isLW isTMA T N) ∨
    (∃ k < T,
      (allThreadsR T N)[t.1]'t.2 = [ actWaitP (oCopy (slotV0 k)) 0 (R (k * N) + 30), actContrib (oVFull (k * N % 2)) 28672 (k * N / 2 : Nat) (R (k * N) + 35) ] ∨
      (allThreadsR T N)[t.1]'t.2 = [ actWaitP (oCopy (slotK0 k)) 0 (R (k * N) + 60), actContrib (oKFull (k * N % 2)) 28672 (k * N / 2 : Nat) (R (k * N) + 65) ] ∨
      (allThreadsR T N)[t.1]'t.2 = [ actWaitP (oCopy (slotQ k)) 0 (R (k * N) + 100), actContrib oQFull 16384 (k : ℤ) (R (k * N) + 105) ] ∨
      ∃ m < N - 1,
        let b := k * N + m; let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
        (allThreadsR T N)[t.1]'t.2 = [ actWaitP (oCopy (slotV1 k m)) 0 (R b + 170), actContrib (oVFull sn) 28672 rn (R b + 175) ] ∨
        (allThreadsR T N)[t.1]'t.2 = [ actWaitP (oCopy (slotK1 k m)) 0 (R b + 200), actContrib (oKFull sn) 28672 rn (R b + 205) ]) := by
  by_cases hcta : t.1 < 384
  · rw [allThreadsR_cta hcta]
    unfold ctaThreadProg
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨true, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨true, false, false, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, false, false, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, true, true, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, true, false, rfl⟩))))
  · right; right; right; right; right
    have hget := allThreadsR_getElem?_eq t
    rcases inv_pre_flatMap (pre := (List.range 384).map (ctaThreadProg T N))
        (fun k _ => len_copyThreadsTile N k) hget with ⟨hlt, _⟩ | ⟨k, hk, j, hj, _, htile⟩
    · simp at hlt; omega
    · refine ⟨k, hk, ?_⟩
      unfold copyThreadsTile at htile
      rcases inv_pre_flatMap (pre := [ [ actWaitP (oCopy (slotV0 k)) 0 (R (k * N) + 30), actContrib (oVFull (k * N % 2)) 28672 (k * N / 2 : Nat) (R (k * N) + 35) ]
        , [ actWaitP (oCopy (slotK0 k)) 0 (R (k * N) + 60), actContrib (oKFull (k * N % 2)) 28672 (k * N / 2 : Nat) (R (k * N) + 65) ]
        , [ actWaitP (oCopy (slotQ k)) 0 (R (k * N) + 100), actContrib oQFull 16384 (k : ℤ) (R (k * N) + 105) ] ])
        (L := 2) (fun _ _ => rfl) htile with ⟨hj3, hpre⟩ | ⟨m, hm, j2, hj2, _, hinner⟩
      · simp only [List.length_cons, List.length_nil] at hj3
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp at hpre
        · exact Or.inl hpre.symm
        · exact Or.inr (Or.inl hpre.symm)
        · exact Or.inr (Or.inr (Or.inl hpre.symm))
      · right; right; right; refine ⟨m, hm, ?_⟩
        have : j2 = 0 ∨ j2 = 1 := by omega
        rcases this with rfl | rfl <;> simp at hinner
        · exact Or.inl hinner.symm
        · exact Or.inr hinner.symm

-- Canonical CTA thread handles (`@[irreducible]` prevents Lean from unfolding `List.range 384` at idx 256/352)
@[irreducible] def tProd0 (T N : Nat) : Fin (allThreadsR T N).size := ⟨0, cta_lt_size T N 0 (by omega)⟩
@[irreducible] def tWg1L  (T N : Nat) : Fin (allThreadsR T N).size := ⟨128, cta_lt_size T N 128 (by omega)⟩
@[irreducible] def tWg2L  (T N : Nat) : Fin (allThreadsR T N).size := ⟨256, cta_lt_size T N 256 (by omega)⟩
@[irreducible] def tWg2S  (T N : Nat) : Fin (allThreadsR T N).size := ⟨352, cta_lt_size T N 352 (by omega)⟩

private theorem tProd0_val (T N : Nat) : (tProd0 T N).1 = 0 := by unfold tProd0; rfl
private theorem tWg1L_val  (T N : Nat) : (tWg1L T N).1 = 128 := by unfold tWg1L; rfl
private theorem tWg2L_val  (T N : Nat) : (tWg2L T N).1 = 256 := by unfold tWg2L; rfl
private theorem tWg2S_val  (T N : Nat) : (tWg2S T N).1 = 352 := by unfold tWg2S; rfl

theorem prog_tProd0 (T N : Nat) : (allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2 = prod0Prog T N := by
  have h1 := allThreadsR_cta (T := T) (N := N) (tid := (tProd0 T N).1) (by rw [tProd0_val]; omega)
  exact h1.trans (by rw [tProd0_val]; unfold ctaThreadProg; simp)

theorem prog_tWg1L (T N : Nat) : (allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2 = wg1Prog true T N := by
  have h1 := allThreadsR_cta (T := T) (N := N) (tid := (tWg1L T N).1) (by rw [tWg1L_val]; omega)
  exact h1.trans (by rw [tWg1L_val]; unfold ctaThreadProg; simp)

theorem prog_tWg2L (T N : Nat) : (allThreadsR T N)[(tWg2L T N).1]'(tWg2L T N).2 = wg2Prog true false false T N := by
  have h1 := allThreadsR_cta (T := T) (N := N) (tid := (tWg2L T N).1) (by rw [tWg2L_val]; omega)
  exact h1.trans (by rw [tWg2L_val]; unfold ctaThreadProg; simp)

theorem prog_tWg2S (T N : Nat) : (allThreadsR T N)[(tWg2S T N).1]'(tWg2S T N).2 = wg2Prog false true true T N := by
  have h1 := allThreadsR_cta (T := T) (N := N) (tid := (tWg2S T N).1) (by rw [tWg2S_val]; omega)
  exact h1.trans (by rw [tWg2S_val]; unfold ctaThreadProg; simp)

private theorem ev_of_getElem? {T N : Nat} {t : Fin (allThreadsR T N).size} {i : Nat} {x : RAct}
    (h : ((allThreadsR T N)[t.1]'t.2)[i]? = some x) :
    (fwd2DModel T N).act t i = some x.1 ∧ (fwd2DPlan T N).num (t, i) = x.2.1 ∧
    i < ((fwd2DModel T N).prog t).length := by
  have hlt : i < ((allThreadsR T N)[t.1]'t.2).length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨by simp [SyncModel.act, fwd2DModel, h], by simp [fwd2DPlan, h], by simp [fwd2DModel, hlt]⟩

private theorem contrib_of_getElem? {T N o amt : Nat} {n : ℤ} {rk : Nat}
    {t : Fin (allThreadsR T N).size} {i : Nat}
    (h : ((allThreadsR T N)[t.1]'t.2)[i]? = some (.contrib o amt, n, rk)) :
    (fwd2DModel T N).contribObj? (t, i) = some o ∧ (fwd2DPlan T N).num (t, i) = n ∧
    i < ((fwd2DModel T N).prog t).length := by
  have ⟨hact, hnum, hlt⟩ := ev_of_getElem? h
  exact ⟨by simp [SyncModel.contribObj?, SyncModel.actAt, hact], hnum, hlt⟩

private theorem waitP_of_getElem? {T N o : Nat} {n : ℤ} {rk : Nat}
    {t : Fin (allThreadsR T N).size} {i : Nat}
    (h : ((allThreadsR T N)[t.1]'t.2)[i]? = some (actWaitP o n rk)) :
    (fwd2DModel T N).waitObj? (t, i) = some o ∧ (fwd2DPlan T N).num (t, i) = n ∧
    i < ((fwd2DModel T N).prog t).length := by
  have ⟨hact, hnum, hlt⟩ := ev_of_getElem? h
  exact ⟨by simp [SyncModel.waitObj?, SyncModel.actAt, hact, actWaitP], hnum, hlt⟩

private theorem waitR_of_getElem? {T N o : Nat} {n : ℤ} {rk : Nat}
    {t : Fin (allThreadsR T N).size} {i : Nat}
    (h : ((allThreadsR T N)[t.1]'t.2)[i]? = some (.waitRound o, n, rk)) :
    (fwd2DModel T N).waitObj? (t, i) = some o ∧ (fwd2DPlan T N).num (t, i) = n ∧
    i < ((fwd2DModel T N).prog t).length := by
  have ⟨hact, hnum, hlt⟩ := ev_of_getElem? h
  exact ⟨by simp [SyncModel.waitObj?, SyncModel.actAt, hact], hnum, hlt⟩

-- Clean head/body/tail views of each tile (exact `pre ++ flatMap ++ post` shape without `cons_append`)
private theorem prod0Tile_eq (N k : Nat) :
    prod0Tile N k =
      [ actWaitP (oVEmpty (k * N % 2)) ((k * N / 2 : Nat) - 1) (R (k * N) + 10)
      , actContrib (oVFull (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 20)
      , actContrib (oCopy (slotV0 k)) 1 0 (R (k * N) + 25)
      , actWaitP (oKEmpty (k * N % 2)) ((k * N / 2 : Nat) - 1) (R (k * N) + 40)
      , actContrib (oKFull (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 50)
      , actContrib (oCopy (slotK0 k)) 1 0 (R (k * N) + 55)
      , (.contrib oBar8 1, (k : ℤ), R (k * N) + 70)
      , (.waitRound oBar8, (k : ℤ), R (k * N) + 80)
      , actContrib oQFull 1 (k : ℤ) (R (k * N) + 90)
      , actContrib (oCopy (slotQ k)) 1 0 (R (k * N) + 95)
      , actWaitP oBarO ((k : ℤ) - 1) (R (k * N) + 120) ]
      ++ (List.range (N - 1)).flatMap (fun m =>
        let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
        let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
        [ actWaitP (oVEmpty sn) (rn - 1) (R b + 150)
        , actContrib (oVFull sn) 1 rn (R b + 160)
        , actContrib (oCopy (slotV1 k m)) 1 0 (R b + 165)
        , actWaitP (oKEmpty sn) (rn - 1) (R b + 180)
        , actContrib (oKFull sn) 1 rn (R b + 190)
        , actContrib (oCopy (slotK1 k m)) 1 0 (R b + 195)
        , actWaitP (oVFull sb) rb (R b + 300)
        , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
        , actContrib (oVtFull sb) 1 rb (R b + 450)
        , (.contrib oBar2 1, (b : ℤ), R b + 460)
        , (.waitRound oBar2, (b : ℤ), R b + 470)
        , actContrib (oVEmpty sb) 1 rb (R b + 490) ])
      ++ (let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
        [ actWaitP (oVFull sL) rL (R bL + 300)
        , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
        , actContrib (oVtFull sL) 1 rL (R bL + 450)
        , (.contrib oBar2 1, (bL : ℤ), R bL + 460)
        , (.waitRound oBar2, (bL : ℤ), R bL + 470)
        , actContrib (oVEmpty sL) 1 rL (R bL + 490) ]) := rfl

private theorem prodW0Tile_eq (N k : Nat) :
    prodW0Tile N k =
      [ (.contrib oBar8 1, (k : ℤ), R (k * N) + 70)
      , (.waitRound oBar8, (k : ℤ), R (k * N) + 80)
      , actWaitP oBarO ((k : ℤ) - 1) (R (k * N) + 120) ]
      ++ (List.range (N - 1)).flatMap (fun m =>
        let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
        [ actWaitP (oVFull sb) rb (R b + 300)
        , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
        , actContrib (oVtFull sb) 1 rb (R b + 450)
        , (.contrib oBar2 1, (b : ℤ), R b + 460)
        , (.waitRound oBar2, (b : ℤ), R b + 470) ])
      ++ (let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
        [ actWaitP (oVFull sL) rL (R bL + 300)
        , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
        , actContrib (oVtFull sL) 1 rL (R bL + 450)
        , (.contrib oBar2 1, (bL : ℤ), R bL + 460)
        , (.waitRound oBar2, (bL : ℤ), R bL + 470) ]) := rfl

private theorem prodRestTile_eq (N k : Nat) :
    prodRestTile N k =
      [ actWaitP oBarO ((k : ℤ) - 1) (R (k * N) + 120) ]
      ++ (List.range (N - 1)).flatMap (fun m =>
        let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
        [ actWaitP (oVFull sb) rb (R b + 300)
        , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
        , actContrib (oVtFull sb) 1 rb (R b + 450)
        , (.contrib oBar2 1, (b : ℤ), R b + 460)
        , (.waitRound oBar2, (b : ℤ), R b + 470) ])
      ++ (let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
        [ actWaitP (oVFull sL) rL (R bL + 300)
        , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
        , actContrib (oVtFull sL) 1 rL (R bL + 450)
        , (.contrib oBar2 1, (bL : ℤ), R bL + 460)
        , (.waitRound oBar2, (bL : ℤ), R bL + 470) ]) := rfl

private theorem wg1Tile_eq (isL : Bool) (N k : Nat) :
    wg1Tile isL N k =
      ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
       , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
       , actContrib (oWg 1 (2 * (k * N))) 1 0 (R (k * N) + 535)
       , actWaitP (oWg 1 (2 * (k * N))) 0 (R (k * N) + 545) ]
       ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else [])
      ++ (List.range (N - 1)).flatMap (fun m =>
        let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
        let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
        let rBar : ℤ := (k * (N - 1) + m : Nat)
        [ actWaitP (oKFull sn) rn (R b + 610)
        , (.contrib oBar9 1, rBar, R b + 620)
        , (.waitRound oBar9, rBar, R b + 630)
        , actContrib (oWg 1 (2 * b + 1)) 1 0 (R b + 645)
        , actWaitP (oVtFull sb) rb (R b + 670)
        , actContrib (oWg 1 (2 * b + 2)) 1 0 (R b + 690)
        , actContrib oBar10 1 rBar (R b + 720)
        , actWaitP (oWg 1 (2 * b + 1)) 0 (R b + 730) ]
        ++ (if isL then [ actContrib (oKEmpty sn) 1 rn (R b + 740) ] else [])
        ++ [ actWaitP (oWg 1 (2 * b + 2)) 0 (R b + 750)
           , actContrib (oVtEmpty sb) 1 rb (R b + 760) ])
      ++ (let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
        [ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
        , actWaitP (oVtFull sL) rL (R bL + 620)
        , actContrib (oWg 1 (2 * bL + 1)) 1 0 (R bL + 650)
        , actWaitP (oWg 1 (2 * bL + 1)) 0 (R bL + 700)
        , actContrib (oVtEmpty sL) 1 rL (R bL + 720)
        , (.contrib oBar1 1, ((2 * k : Nat) : ℤ), R bL + 750)
        , (.waitRound oBar1, ((2 * k : Nat) : ℤ), R bL + 760)
        , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ]) := by
  cases isL <;> rfl

private theorem wg2Tile_eq (isL isLW isTMA : Bool) (N k : Nat) :
    wg2Tile isL isLW isTMA N k =
      ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
       , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
       , actContrib (oWg 2 (2 * (k * N))) 1 0 (R (k * N) + 535)
       , actWaitP (oWg 2 (2 * (k * N))) 0 (R (k * N) + 545) ]
       ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else [])
      ++ (List.range (N - 1)).flatMap (fun m =>
        let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
        let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
        let rBar : ℤ := (k * (N - 1) + m : Nat)
        [ (.contrib oBar10 1, rBar, R b + 725)
        , (.waitRound oBar10, rBar, R b + 735)
        , actContrib (oWg 2 (2 * b + 1)) 1 0 (R b + 745)
        , actContrib (oWg 2 (2 * b + 2)) 1 0 (R b + 780)
        , actContrib oBar9 1 (rBar + 1) (R b + 810)
        , actWaitP (oWg 2 (2 * b + 1)) 0 (R b + 820) ]
        ++ (if isL then [ actContrib (oKEmpty sn) 1 rn (R b + 830) ] else [])
        ++ [ actWaitP (oWg 2 (2 * b + 2)) 0 (R b + 840)
           , actContrib (oVtEmpty sb) 1 rb (R b + 850) ])
      ++ (let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
        ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
         , actWaitP (oVtFull sL) rL (R bL + 620)
         , actContrib (oWg 2 (2 * bL + 1)) 1 0 (R bL + 650)
         , actWaitP (oWg 2 (2 * bL + 1)) 0 (R bL + 700)
         , actContrib (oVtEmpty sL) 1 rL (R bL + 720)
         , (.contrib oBar1 1, ((2 * k : Nat) : ℤ), R bL + 750)
         , (.waitRound oBar1, ((2 * k : Nat) : ℤ), R bL + 760)
         , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ]
         ++ (if isLW then [ (.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R bL + 790)
                          , (.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R bL + 810) ] else [])
         ++ (if isTMA then [ actContrib oBarO 1 (k : ℤ) (R bL + 830) ] else []))) := by
  cases isL <;> cases isLW <;> cases isTMA <;> rfl

private theorem wg1Prog_eq (isL : Bool) (T N : Nat) :
    wg1Prog isL T N =
      [(.contrib oBar0 1, 0, 10), (.waitRound oBar0, 0, 20), actContrib oBar8 1 0 30, actContrib oBar9 1 0 40]
      ++ (List.range T).flatMap (wg1Tile isL N) := rfl

private theorem wg2Prog_eq (isL isLW isTMA : Bool) (T N : Nat) :
    wg2Prog isL isLW isTMA T N =
      [(.contrib oBar0 1, 0, 10), (.waitRound oBar0, 0, 20), actContrib oBar8 1 0 30]
      ++ (List.range T).flatMap (wg2Tile isL isLW isTMA N) := rfl

-- Compact tile indexing lemmas
private theorem prod0Tile_get_head {N k j : Nat} (hj : j < 11) :
    (prod0Tile N k)[j]? =
      ([ actWaitP (oVEmpty (k * N % 2)) ((k * N / 2 : Nat) - 1) (R (k * N) + 10)
       , actContrib (oVFull (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 20)
       , actContrib (oCopy (slotV0 k)) 1 0 (R (k * N) + 25)
       , actWaitP (oKEmpty (k * N % 2)) ((k * N / 2 : Nat) - 1) (R (k * N) + 40)
       , actContrib (oKFull (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 50)
       , actContrib (oCopy (slotK0 k)) 1 0 (R (k * N) + 55)
       , (.contrib oBar8 1, (k : ℤ), R (k * N) + 70)
       , (.waitRound oBar8, (k : ℤ), R (k * N) + 80)
       , actContrib oQFull 1 (k : ℤ) (R (k * N) + 90)
       , actContrib (oCopy (slotQ k)) 1 0 (R (k * N) + 95)
       , actWaitP oBarO ((k : ℤ) - 1) (R (k * N) + 120) ])[j]? := by
  rw [prod0Tile_eq]; exact getElem?_pre_flatMap_post_left (by simp; omega)

private theorem prod0Tile_get_inner {N k m j : Nat} (hm : m < N - 1) (hj : j < 12) :
    (prod0Tile N k)[11 + m * 12 + j]? =
      let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
      let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
      ([ actWaitP (oVEmpty sn) (rn - 1) (R b + 150)
       , actContrib (oVFull sn) 1 rn (R b + 160)
       , actContrib (oCopy (slotV1 k m)) 1 0 (R b + 165)
       , actWaitP (oKEmpty sn) (rn - 1) (R b + 180)
       , actContrib (oKFull sn) 1 rn (R b + 190)
       , actContrib (oCopy (slotK1 k m)) 1 0 (R b + 195)
       , actWaitP (oVFull sb) rb (R b + 300)
       , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
       , actContrib (oVtFull sb) 1 rb (R b + 450)
       , (.contrib oBar2 1, (b : ℤ), R b + 460)
       , (.waitRound oBar2, (b : ℤ), R b + 470)
       , actContrib (oVEmpty sb) 1 rb (R b + 490) ])[j]? := by
  rw [prod0Tile_eq]; exact getElem?_pre_flatMap_post (L := 12) (fun _ _ => rfl) hm hj

private theorem prod0Tile_get_tail {N k j : Nat} :
    (prod0Tile N k)[11 + (N - 1) * 12 + j]? =
      let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
      ([ actWaitP (oVFull sL) rL (R bL + 300)
       , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
       , actContrib (oVtFull sL) 1 rL (R bL + 450)
       , (.contrib oBar2 1, (bL : ℤ), R bL + 460)
       , (.waitRound oBar2, (bL : ℤ), R bL + 470)
       , actContrib (oVEmpty sL) 1 rL (R bL + 490) ])[j]? := by
  rw [prod0Tile_eq]; exact getElem?_pre_flatMap_post_right (L := 12) (fun _ _ => rfl)

private theorem prodW0Tile_get_head {N k j : Nat} (hj : j < 3) :
    (prodW0Tile N k)[j]? =
      ([ (.contrib oBar8 1, (k : ℤ), R (k * N) + 70)
       , (.waitRound oBar8, (k : ℤ), R (k * N) + 80)
       , actWaitP oBarO ((k : ℤ) - 1) (R (k * N) + 120) ])[j]? := by
  rw [prodW0Tile_eq]; exact getElem?_pre_flatMap_post_left (by simp; omega)

private theorem prodW0Tile_get_inner {N k m j : Nat} (hm : m < N - 1) (hj : j < 5) :
    (prodW0Tile N k)[3 + m * 5 + j]? =
      let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
      ([ actWaitP (oVFull sb) rb (R b + 300)
       , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
       , actContrib (oVtFull sb) 1 rb (R b + 450)
       , (.contrib oBar2 1, (b : ℤ), R b + 460)
       , (.waitRound oBar2, (b : ℤ), R b + 470) ])[j]? := by
  rw [prodW0Tile_eq]; exact getElem?_pre_flatMap_post (L := 5) (fun _ _ => rfl) hm hj

private theorem prodW0Tile_get_tail {N k j : Nat} :
    (prodW0Tile N k)[3 + (N - 1) * 5 + j]? =
      let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
      ([ actWaitP (oVFull sL) rL (R bL + 300)
       , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
       , actContrib (oVtFull sL) 1 rL (R bL + 450)
       , (.contrib oBar2 1, (bL : ℤ), R bL + 460)
       , (.waitRound oBar2, (bL : ℤ), R bL + 470) ])[j]? := by
  rw [prodW0Tile_eq]; exact getElem?_pre_flatMap_post_right (L := 5) (fun _ _ => rfl)

private theorem prodRestTile_get_head {N k j : Nat} (hj : j < 1) :
    (prodRestTile N k)[j]? = ([ actWaitP oBarO ((k : ℤ) - 1) (R (k * N) + 120) ])[j]? := by
  rw [prodRestTile_eq]; exact getElem?_pre_flatMap_post_left (by simp; omega)

private theorem prodRestTile_get_inner {N k m j : Nat} (hm : m < N - 1) (hj : j < 5) :
    (prodRestTile N k)[1 + m * 5 + j]? =
      let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
      ([ actWaitP (oVFull sb) rb (R b + 300)
       , actWaitP (oVtEmpty sb) (rb - 1) (R b + 320)
       , actContrib (oVtFull sb) 1 rb (R b + 450)
       , (.contrib oBar2 1, (b : ℤ), R b + 460)
       , (.waitRound oBar2, (b : ℤ), R b + 470) ])[j]? := by
  rw [prodRestTile_eq]; exact getElem?_pre_flatMap_post (L := 5) (fun _ _ => rfl) hm hj

private theorem prodRestTile_get_tail {N k j : Nat} :
    (prodRestTile N k)[1 + (N - 1) * 5 + j]? =
      let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
      ([ actWaitP (oVFull sL) rL (R bL + 300)
       , actWaitP (oVtEmpty sL) (rL - 1) (R bL + 320)
       , actContrib (oVtFull sL) 1 rL (R bL + 450)
       , (.contrib oBar2 1, (bL : ℤ), R bL + 460)
       , (.waitRound oBar2, (bL : ℤ), R bL + 470) ])[j]? := by
  rw [prodRestTile_eq]; exact getElem?_pre_flatMap_post_right (L := 5) (fun _ _ => rfl)

private theorem wg1Tile_get_head {isL : Bool} {N k j : Nat} (hj : j < 4 + if isL then 1 else 0) :
    (wg1Tile isL N k)[j]? =
      ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
       , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
       , actContrib (oWg 1 (2 * (k * N))) 1 0 (R (k * N) + 535)
       , actWaitP (oWg 1 (2 * (k * N))) 0 (R (k * N) + 545) ]
       ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else [])[j]? := by
  rw [wg1Tile_eq]; exact getElem?_pre_flatMap_post_left (by cases isL <;> simp at hj ⊢ <;> omega)

private theorem wg1Tile_get_inner {isL : Bool} {N k m j : Nat} (hm : m < N - 1) (hj : j < 10 + if isL then 1 else 0) :
    (wg1Tile isL N k)[(4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + j]? =
      let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
      let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
      let rBar : ℤ := (k * (N - 1) + m : Nat)
      ([ actWaitP (oKFull sn) rn (R b + 610)
       , (.contrib oBar9 1, rBar, R b + 620)
       , (.waitRound oBar9, rBar, R b + 630)
       , actContrib (oWg 1 (2 * b + 1)) 1 0 (R b + 645)
       , actWaitP (oVtFull sb) rb (R b + 670)
       , actContrib (oWg 1 (2 * b + 2)) 1 0 (R b + 690)
       , actContrib oBar10 1 rBar (R b + 720)
       , actWaitP (oWg 1 (2 * b + 1)) 0 (R b + 730) ]
       ++ (if isL then [ actContrib (oKEmpty sn) 1 rn (R b + 740) ] else [])
       ++ [ actWaitP (oWg 1 (2 * b + 2)) 0 (R b + 750)
          , actContrib (oVtEmpty sb) 1 rb (R b + 760) ])[j]? := by
  have hpre : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
      , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
      , actContrib (oWg 1 (2 * (k * N))) 1 0 (R (k * N) + 535)
      , actWaitP (oWg 1 (2 * (k * N))) 0 (R (k * N) + 545) ]
      ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
      4 + if isL then 1 else 0 := by cases isL <;> simp
  rw [wg1Tile_eq, ← hpre]
  exact getElem?_pre_flatMap_post (L := 10 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp) hm hj

private theorem wg1Tile_get_tail {isL : Bool} {N k j : Nat} :
    (wg1Tile isL N k)[(4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + j]? =
      let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
      ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
       , actWaitP (oVtFull sL) rL (R bL + 620)
       , actContrib (oWg 1 (2 * bL + 1)) 1 0 (R bL + 650)
       , actWaitP (oWg 1 (2 * bL + 1)) 0 (R bL + 700)
       , actContrib (oVtEmpty sL) 1 rL (R bL + 720)
       , (.contrib oBar1 1, ((2 * k : Nat) : ℤ), R bL + 750)
       , (.waitRound oBar1, ((2 * k : Nat) : ℤ), R bL + 760)
       , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ])[j]? := by
  have hpre : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
      , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
      , actContrib (oWg 1 (2 * (k * N))) 1 0 (R (k * N) + 535)
      , actWaitP (oWg 1 (2 * (k * N))) 0 (R (k * N) + 545) ]
      ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
      4 + if isL then 1 else 0 := by cases isL <;> simp
  rw [wg1Tile_eq, ← hpre]
  exact getElem?_pre_flatMap_post_right (L := 10 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp)

private theorem wg2Tile_get_head {isL isLW isTMA : Bool} {N k j : Nat} (hj : j < 4 + if isL then 1 else 0) :
    (wg2Tile isL isLW isTMA N k)[j]? =
      ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
       , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
       , actContrib (oWg 2 (2 * (k * N))) 1 0 (R (k * N) + 535)
       , actWaitP (oWg 2 (2 * (k * N))) 0 (R (k * N) + 545) ]
       ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else [])[j]? := by
  rw [wg2Tile_eq]; exact getElem?_pre_flatMap_post_left (by cases isL <;> simp at hj ⊢ <;> omega)

private theorem wg2Tile_get_inner {isL isLW isTMA : Bool} {N k m j : Nat}
    (hm : m < N - 1) (hj : j < 8 + if isL then 1 else 0) :
    (wg2Tile isL isLW isTMA N k)[(4 + if isL then 1 else 0) + m * (8 + if isL then 1 else 0) + j]? =
      let b := k * N + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
      let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
      let rBar : ℤ := (k * (N - 1) + m : Nat)
      ([ (.contrib oBar10 1, rBar, R b + 725)
       , (.waitRound oBar10, rBar, R b + 735)
       , actContrib (oWg 2 (2 * b + 1)) 1 0 (R b + 745)
       , actContrib (oWg 2 (2 * b + 2)) 1 0 (R b + 780)
       , actContrib oBar9 1 (rBar + 1) (R b + 810)
       , actWaitP (oWg 2 (2 * b + 1)) 0 (R b + 820) ]
       ++ (if isL then [ actContrib (oKEmpty sn) 1 rn (R b + 830) ] else [])
       ++ [ actWaitP (oWg 2 (2 * b + 2)) 0 (R b + 840)
          , actContrib (oVtEmpty sb) 1 rb (R b + 850) ])[j]? := by
  have hpre : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
      , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
      , actContrib (oWg 2 (2 * (k * N))) 1 0 (R (k * N) + 535)
      , actWaitP (oWg 2 (2 * (k * N))) 0 (R (k * N) + 545) ]
      ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
      4 + if isL then 1 else 0 := by cases isL <;> simp
  rw [wg2Tile_eq, ← hpre]
  exact getElem?_pre_flatMap_post (L := 8 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp) hm hj

private theorem wg2Tile_get_tail {isL isLW isTMA : Bool} {N k j : Nat} :
    (wg2Tile isL isLW isTMA N k)[(4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + j]? =
      let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
      ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
       , actWaitP (oVtFull sL) rL (R bL + 620)
       , actContrib (oWg 2 (2 * bL + 1)) 1 0 (R bL + 650)
       , actWaitP (oWg 2 (2 * bL + 1)) 0 (R bL + 700)
       , actContrib (oVtEmpty sL) 1 rL (R bL + 720)
       , (.contrib oBar1 1, ((2 * k : Nat) : ℤ), R bL + 750)
       , (.waitRound oBar1, ((2 * k : Nat) : ℤ), R bL + 760)
       , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ]
       ++ (if isLW then [ (.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R bL + 790)
                        , (.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R bL + 810) ] else [])
       ++ (if isTMA then [ actContrib oBarO 1 (k : ℤ) (R bL + 830) ] else []))[j]? := by
  have hpre : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
      , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
      , actContrib (oWg 2 (2 * (k * N))) 1 0 (R (k * N) + 535)
      , actWaitP (oWg 2 (2 * (k * N))) 0 (R (k * N) + 545) ]
      ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
      4 + if isL then 1 else 0 := by cases isL <;> simp
  rw [wg2Tile_eq, ← hpre]
  exact getElem?_pre_flatMap_post_right (L := 8 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp)

-- Program-level tile accessors
private theorem prod0Prog_get_tile {T N k j : Nat} (hk : k < T) (hj : j < Lprod0 N) :
    (prod0Prog T N)[2 + k * Lprod0 N + j]? = (prod0Tile N k)[j]? := by
  unfold prod0Prog actBarSync
  exact getElem?_pre_flatMap_post (pre := [(.contrib oBar0 1, 0, 10), (.waitRound oBar0, 0, 20)])
    (fun k _ => len_prod0Tile N k) hk hj

private theorem prodW0Prog_get_tile {T N k j : Nat} (hk : k < T) (hj : j < LprodW0 N) :
    (prodW0Prog T N)[2 + k * LprodW0 N + j]? = (prodW0Tile N k)[j]? := by
  unfold prodW0Prog actBarSync
  exact getElem?_pre_flatMap_post (pre := [(.contrib oBar0 1, 0, 10), (.waitRound oBar0, 0, 20)])
    (fun k _ => len_prodW0Tile N k) hk hj

private theorem prodRestProg_get_tile {T N k j : Nat} (hk : k < T) (hj : j < LprodRest N) :
    (prodRestProg T N)[2 + k * LprodRest N + j]? = (prodRestTile N k)[j]? := by
  unfold prodRestProg actBarSync
  exact getElem?_pre_flatMap_post (pre := [(.contrib oBar0 1, 0, 10), (.waitRound oBar0, 0, 20)])
    (fun k _ => len_prodRestTile N k) hk hj

private theorem wg1Prog_get_tile {isL : Bool} {T N k j : Nat} (hk : k < T) (hj : j < Lwg1 isL N) :
    (wg1Prog isL T N)[4 + k * Lwg1 isL N + j]? = (wg1Tile isL N k)[j]? := by
  rw [wg1Prog_eq]
  have h := getElem?_pre_flatMap_post
    (pre := [(.contrib oBar0 1, 0, 10), (.waitRound oBar0, 0, 20), actContrib oBar8 1 0 30, actContrib oBar9 1 0 40])
    (post := []) (fun k _ => len_wg1Tile isL N k) hk hj
  simpa using h

private theorem wg2Prog_get_tile {isL isLW isTMA : Bool} {T N k j : Nat}
    (hk : k < T) (hj : j < Lwg2 isL isLW isTMA N) :
    (wg2Prog isL isLW isTMA T N)[3 + k * Lwg2 isL isLW isTMA N + j]? = (wg2Tile isL isLW isTMA N k)[j]? := by
  rw [wg2Prog_eq]
  have h := getElem?_pre_flatMap_post
    (pre := [(.contrib oBar0 1, 0, 10), (.waitRound oBar0, 0, 20), actContrib oBar8 1 0 30])
    (post := []) (fun k _ => len_wg2Tile isL isLW isTMA N k) hk hj
  simpa using h

-- Key cross-thread milestone helpers on `tWg1L`
private theorem wg1L_waitKFull {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i, i < ((fwd2DModel T N).prog (tWg1L T N)).length ∧
      (fwd2DModel T N).waitObj? (tWg1L T N, i) = some (oKFull (b % 2)) ∧
      (fwd2DPlan T N).num (tWg1L T N, i) = (b / 2 : Nat) ∧
      i < 4 + (b / N) * Lwg1 true N + (5 + (N - 1) * 11 + 5) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hm0 : b % N = 0
  · have hbe : (b / N) * N = b := by omega
    have hget : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + 1]? =
        some (actWaitP (oKFull (b % 2)) (b / 2 : Nat) (R b + 520)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk (by unfold Lwg1; omega), wg1Tile_get_head (by omega)]
      simp [hbe]
    have ⟨hw, hn, hlt⟩ := waitP_of_getElem? hget
    exact ⟨4 + (b / N) * Lwg1 true N + 1, hlt, hw, hn, by omega⟩
  · let m := b % N - 1
    have hm' : m < N - 1 := by omega
    have hbe : (b / N) * N + m + 1 = b := by omega
    have hjlt : 5 + m * 11 + 0 < Lwg1 true N := by
      unfold Lwg1; simp only [ite_true]
      have : (m + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm'
      rw [Nat.add_mul, one_mul] at this; omega
    have hget : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + m * 11 + 0)]? =
        some (actWaitP (oKFull (b % 2)) (b / 2 : Nat) (R ((b / N) * N + m) + 610)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk hjlt]
      have h := wg1Tile_get_inner (isL := true) (N := N) (k := b / N) (m := m) (j := 0) hm' (by omega)
      simp only [ite_true] at h
      rw [h]; simp [hbe]
    have ⟨hw, hn, hlt⟩ := waitP_of_getElem? hget
    have hlt2 : 5 + m * 11 + 0 < 5 + (N - 1) * 11 + 5 := by
      have : m * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 (by omega); omega
    exact ⟨4 + (b / N) * Lwg1 true N + (5 + m * 11 + 0), hlt, hw, hn, by omega⟩

private theorem wg1L_waitVtFull {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i, i < ((fwd2DModel T N).prog (tWg1L T N)).length ∧
      (fwd2DModel T N).waitObj? (tWg1L T N, i) = some (oVtFull (b % 2)) ∧
      (fwd2DPlan T N).num (tWg1L T N, i) = (b / 2 : Nat) ∧
      (b % N < N - 1 → i = 4 + (b / N) * Lwg1 true N + (5 + (b % N) * 11 + 4)) ∧
      i < 4 + (b / N) * Lwg1 true N + (5 + (N - 1) * 11 + 5) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hmlt : b % N < N - 1
  · have hjlt : 5 + (b % N) * 11 + 4 < Lwg1 true N := by
      unfold Lwg1; simp only [ite_true]
      have : (b % N + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hmlt
      rw [Nat.add_mul, one_mul] at this; omega
    have hget : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + (b % N) * 11 + 4)]? =
        some (actWaitP (oVtFull (b % 2)) (b / 2 : Nat) (R b + 670)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk hjlt]
      have h := wg1Tile_get_inner (isL := true) (N := N) (k := b / N) (m := b % N) (j := 4) hmlt (by omega)
      simp only [ite_true] at h
      rw [h]; simp [hbm]
    have ⟨hw, hn, hlt⟩ := waitP_of_getElem? hget
    have hlt2 : 5 + (b % N) * 11 + 4 < 5 + (N - 1) * 11 + 5 := by
      have : (b % N) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 (by omega); omega
    exact ⟨4 + (b / N) * Lwg1 true N + (5 + (b % N) * 11 + 4), hlt, hw, hn, fun _ => rfl, by omega⟩
  · have hbe : (b / N) * N + (N - 1) = b := by omega
    have hjlt : 5 + (N - 1) * 11 + 1 < Lwg1 true N := by unfold Lwg1; simp; omega
    have hget : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + (N - 1) * 11 + 1)]? =
        some (actWaitP (oVtFull (b % 2)) (b / 2 : Nat) (R b + 620)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk hjlt]
      have h := wg1Tile_get_tail (isL := true) (N := N) (k := b / N) (j := 1)
      simp only [ite_true] at h
      rw [h]; simp [hbe]
    have ⟨hw, hn, hlt⟩ := waitP_of_getElem? hget
    exact ⟨4 + (b / N) * Lwg1 true N + (5 + (N - 1) * 11 + 1), hlt, hw, hn, fun h => absurd h hmlt, by omega⟩

private theorem wg1L_contribBar1_even {T N k : Nat} (hk : k < T) :
    (fwd2DModel T N).contribObj? (tWg1L T N, 4 + k * Lwg1 true N + (5 + (N - 1) * 11 + 5)) = some oBar1 ∧
    (fwd2DPlan T N).num (tWg1L T N, 4 + k * Lwg1 true N + (5 + (N - 1) * 11 + 5)) = ((2 * k : Nat) : ℤ) ∧
    4 + k * Lwg1 true N + (5 + (N - 1) * 11 + 5) < ((fwd2DModel T N).prog (tWg1L T N)).length := by
  have hjlt : 5 + (N - 1) * 11 + 5 < Lwg1 true N := by unfold Lwg1; simp; omega
  have hget : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + k * Lwg1 true N + (5 + (N - 1) * 11 + 5)]? =
      some (.contrib oBar1 1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 750) := by
    rw [prog_tWg1L, wg1Prog_get_tile hk hjlt]
    have h := wg1Tile_get_tail (isL := true) (N := N) (k := k) (j := 5)
    simp only [ite_true] at h; rw [h]; rfl
  exact contrib_of_getElem? hget

private theorem wg1L_contribBar10 {T N k m : Nat} (hk : k < T) (hm : m < N - 1) :
    (fwd2DModel T N).contribObj? (tWg1L T N, 4 + k * Lwg1 true N + (5 + m * 11 + 6)) = some oBar10 ∧
    (fwd2DPlan T N).num (tWg1L T N, 4 + k * Lwg1 true N + (5 + m * 11 + 6)) = ((k * (N - 1) + m : Nat) : ℤ) ∧
    4 + k * Lwg1 true N + (5 + m * 11 + 6) < ((fwd2DModel T N).prog (tWg1L T N)).length := by
  have hjlt : 5 + m * 11 + 6 < Lwg1 true N := by
    unfold Lwg1; simp only [ite_true]
    have : (m + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm
    rw [Nat.add_mul, one_mul] at this; omega
  have hget : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + k * Lwg1 true N + (5 + m * 11 + 6)]? =
      some (.contrib oBar10 1, ((k * (N - 1) + m : Nat) : ℤ), R (k * N + m) + 720) := by
    rw [prog_tWg1L, wg1Prog_get_tile hk hjlt]
    have h := wg1Tile_get_inner (isL := true) (N := N) (k := k) (m := m) (j := 6) hm (by omega)
    simp only [ite_true] at h; rw [h]; rfl
  exact contrib_of_getElem? hget

/-! ### 9b. `WellNumberedHB` (round + parity) -/

private def BarSyncOk (l : List RAct) : Prop :=
  ∀ i o n rk, l[i]? = some (.waitRound o, n, rk) →
    ∃ a rk', 0 < i ∧ l[i - 1]? = some (.contrib o a, n, rk')

private theorem barSyncOk_nil : BarSyncOk [] := fun _ _ _ _ h => by simp at h

private theorem barSyncOk_append {l₁ l₂ : List RAct} (h₁ : BarSyncOk l₁) (h₂ : BarSyncOk l₂) :
    BarSyncOk (l₁ ++ l₂) := by
  intro i o n rk hi
  by_cases hlt : i < l₁.length
  · rw [getElem?_append_left hlt] at hi
    obtain ⟨a, rk', hpos, hprev⟩ := h₁ i o n rk hi
    exact ⟨a, rk', hpos, by rw [getElem?_append_left (by omega)]; exact hprev⟩
  · rw [getElem?_append_right (by omega)] at hi
    obtain ⟨a, rk', hpos, hprev⟩ := h₂ (i - l₁.length) o n rk hi
    refine ⟨a, rk', by omega, ?_⟩
    rw [getElem?_append_right (by omega), show i - 1 - l₁.length = i - l₁.length - 1 by omega]
    exact hprev

private theorem barSyncOk_flatMap {α : Type} {xs : List α} {f : α → List RAct}
    (hf : ∀ x ∈ xs, BarSyncOk (f x)) : BarSyncOk (xs.flatMap f) := by
  induction xs with
  | nil => exact barSyncOk_nil
  | cons a tl ih =>
    rw [List.flatMap_cons]
    exact barSyncOk_append (hf a (by simp)) (ih (fun x hx => hf x (by simp [hx])))

private theorem barSyncOk_actBarSync (o : Nat) (n : ℤ) (rkC rkW : Nat) :
    BarSyncOk (actBarSync o n rkC rkW) := by
  intro i o' n' rk hi
  unfold actBarSync at hi
  match i with
  | 0 => simp at hi
  | 1 => simp at hi; rcases hi with ⟨rfl, rfl, rfl⟩; exact ⟨1, rkC, by omega, rfl⟩
  | i + 2 => simp at hi

private theorem barSyncOk_noWaitRound {l : List RAct} (h : ∀ x ∈ l, ∀ o, x.1 ≠ .waitRound o) :
    BarSyncOk l := by
  intro i o n rk hi
  have hmem : (SyncAct.waitRound o, n, rk) ∈ l := List.mem_of_getElem? hi
  exact absurd rfl (h _ hmem o)

private theorem barSyncOk_ite {c : Bool} {l₁ l₂ : List RAct}
    (h₁ : BarSyncOk l₁) (h₂ : BarSyncOk l₂) : BarSyncOk (if c then l₁ else l₂) := by
  cases c <;> assumption

private theorem barSyncOk_allThreadsR (T N : Nat) (t : Fin (allThreadsR T N).size) :
    BarSyncOk ((allThreadsR T N)[t.1]'t.2) := by
  have hno1 : ∀ x : RAct, (∀ o, x.1 ≠ .waitRound o) → BarSyncOk [x] := fun x hx =>
    barSyncOk_noWaitRound (by intro y hy o; simp at hy; subst hy; exact hx o)
  have hW : ∀ o n rk, BarSyncOk [actWaitP o n rk] := fun o n rk => hno1 _ (fun _ => by simp [actWaitP])
  have hC : ∀ o a n rk, BarSyncOk [actContrib o a n rk] := fun o a n rk => hno1 _ (fun _ => by simp [actContrib])
  have hlist : ∀ l : List RAct, (∀ x ∈ l, ∀ o, x.1 ≠ .waitRound o) → BarSyncOk l := fun _ h => barSyncOk_noWaitRound h
  rcases classify_thread T N t with h | h | h | ⟨isL, h⟩ | ⟨isL, isLW, isTMA, h⟩ | ⟨k, _, h⟩
  · rw [h]; unfold prod0Prog prod0Tile
    refine barSyncOk_append (barSyncOk_append (barSyncOk_actBarSync _ _ _ _) (barSyncOk_flatMap fun _ _ => ?_))
      (hlist _ (by intro x hx o; simp [actWaitP] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
    refine barSyncOk_append (barSyncOk_append ?_ (barSyncOk_flatMap fun _ _ => ?_)) ?_
    · refine barSyncOk_append (barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _))
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl <;> simp))
    · refine barSyncOk_append (barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _)) (hC _ _ _ _)
    · refine barSyncOk_append (barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _)) (hC _ _ _ _)
  · rw [h]; unfold prodW0Prog prodW0Tile
    refine barSyncOk_append (barSyncOk_append (barSyncOk_actBarSync _ _ _ _) (barSyncOk_flatMap fun _ _ => ?_)) (hW _ _ _)
    refine barSyncOk_append (barSyncOk_append
      (barSyncOk_append (barSyncOk_actBarSync _ _ _ _) (hW _ _ _))
      (barSyncOk_flatMap fun _ _ => barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _)))
      (barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _))
  · rw [h]; unfold prodRestProg prodRestTile
    refine barSyncOk_append (barSyncOk_append (barSyncOk_actBarSync _ _ _ _) (barSyncOk_flatMap fun _ _ => ?_)) (hW _ _ _)
    refine barSyncOk_append (barSyncOk_append (hW _ _ _)
      (barSyncOk_flatMap fun _ _ => barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _)))
      (barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _))
  · rw [h]; unfold wg1Prog wg1Tile
    refine barSyncOk_append (barSyncOk_append (barSyncOk_actBarSync _ _ _ _)
      (hlist _ (by intro x hx o; simp [actContrib] at hx; rcases hx with rfl|rfl <;> simp)))
      (barSyncOk_flatMap fun _ _ => ?_)
    refine barSyncOk_append (barSyncOk_append ?_ (barSyncOk_flatMap fun _ _ => ?_)) ?_
    · refine barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl|rfl <;> simp))
        (barSyncOk_ite (hC _ _ _ _) barSyncOk_nil)
    · refine barSyncOk_append (barSyncOk_append (barSyncOk_append (barSyncOk_append (hW _ _ _) (barSyncOk_actBarSync _ _ _ _))
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp)))
        (barSyncOk_ite (hC _ _ _ _) barSyncOk_nil))
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl <;> simp))
    · refine barSyncOk_append (barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _)) (hC _ _ _ _)
  · rw [h]; unfold wg2Prog wg2Tile
    refine barSyncOk_append (barSyncOk_append (barSyncOk_actBarSync _ _ _ _) (hC _ _ _ _))
      (barSyncOk_flatMap fun _ _ => ?_)
    refine barSyncOk_append (barSyncOk_append ?_ (barSyncOk_flatMap fun _ _ => ?_)) ?_
    · refine barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl|rfl <;> simp))
        (barSyncOk_ite (hC _ _ _ _) barSyncOk_nil)
    · refine barSyncOk_append (barSyncOk_append (barSyncOk_append (barSyncOk_actBarSync _ _ _ _)
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl|rfl <;> simp)))
        (barSyncOk_ite (hC _ _ _ _) barSyncOk_nil))
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl <;> simp))
    · refine barSyncOk_append (barSyncOk_append (barSyncOk_append (barSyncOk_append
        (hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp))
        (barSyncOk_actBarSync _ _ _ _)) (hC _ _ _ _))
        (barSyncOk_ite (barSyncOk_actBarSync _ _ _ _) barSyncOk_nil))
        (barSyncOk_ite (hC _ _ _ _) barSyncOk_nil)
  · rcases h with h | h | h | ⟨m, _, h | h⟩ <;> rw [h] <;>
      exact hlist _ (by intro x hx o; simp [actWaitP, actContrib] at hx; rcases hx with rfl|rfl <;> simp)

private def ParityBitOk (l : List RAct) : Prop :=
  ∀ x ∈ l, ∀ o p, x.1 = .waitParity o p → (p : ℤ) = x.2.1 % 2

private theorem parityBitOk_append {l₁ l₂ : List RAct} (h₁ : ParityBitOk l₁) (h₂ : ParityBitOk l₂) :
    ParityBitOk (l₁ ++ l₂) := fun x hx => by
  rw [List.mem_append] at hx; rcases hx with h | h; exact h₁ x h; exact h₂ x h

private theorem parityBitOk_flatMap {α : Type} {xs : List α} {f : α → List RAct}
    (hf : ∀ x ∈ xs, ParityBitOk (f x)) : ParityBitOk (xs.flatMap f) := fun x hx => by
  rw [List.mem_flatMap] at hx; rcases hx with ⟨a, ha, hx⟩; exact hf a ha x hx

private theorem parityBitOk_actWaitP (o : Nat) (n : ℤ) (rk : Nat) : ParityBitOk [actWaitP o n rk] := by
  intro x hx o' p h; simp [actWaitP] at hx; subst hx; simp at h
  rcases h with ⟨rfl, rfl⟩; unfold parNat; exact Int.toNat_of_nonneg (Int.emod_nonneg n (by decide))

private theorem parityBitOk_actContrib (o a : Nat) (n : ℤ) (rk : Nat) : ParityBitOk [actContrib o a n rk] := by
  intro x hx o' p h; simp [actContrib] at hx; subst hx; simp at h

private theorem parityBitOk_actBarSync (o : Nat) (n : ℤ) (rkC rkW : Nat) : ParityBitOk (actBarSync o n rkC rkW) := by
  intro x hx o' p h; simp [actBarSync] at hx; rcases hx with rfl | rfl <;> simp at h

private theorem parityBitOk_allThreadsR (T N : Nat) (t : Fin (allThreadsR T N).size) :
    ParityBitOk ((allThreadsR T N)[t.1]'t.2) := by
  have hW : ∀ o n rk, ParityBitOk [actWaitP o n rk] := parityBitOk_actWaitP
  have hC : ∀ o a n rk, ParityBitOk [actContrib o a n rk] := parityBitOk_actContrib
  have hB : ∀ o n rkC rkW, ParityBitOk (actBarSync o n rkC rkW) := parityBitOk_actBarSync
  have hnil : ParityBitOk [] := fun _ hx => by simp at hx
  have hite : ∀ (c : Bool) l₁ l₂, ParityBitOk l₁ → ParityBitOk l₂ → ParityBitOk (if c then l₁ else l₂) :=
    fun c _ _ h₁ h₂ => by cases c <;> assumption
  have hlist : ∀ (l : List RAct), (∀ x ∈ l, ParityBitOk [x]) → ParityBitOk l :=
    fun l h x hx => h x hx x (by simp)
  rcases classify_thread T N t with h | h | h | ⟨isL, h⟩ | ⟨isL, isLW, isTMA, h⟩ | ⟨k, _, h⟩
  · rw [h]; unfold prod0Prog prod0Tile
    refine parityBitOk_append (parityBitOk_append (hB _ _ _ _) (parityBitOk_flatMap fun _ _ => ?_))
      (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply hW))
    refine parityBitOk_append (parityBitOk_append ?_ (parityBitOk_flatMap fun _ _ => ?_)) ?_
    · refine parityBitOk_append (parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> first | apply hW | apply hC))
        (hB _ _ _ _))
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> first | apply hW | apply hC))
    · refine parityBitOk_append (parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | apply hW | apply hC))
        (hB _ _ _ _)) (hC _ _ _ _)
    · refine parityBitOk_append (parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> first | apply hW | apply hC))
        (hB _ _ _ _)) (hC _ _ _ _)
  · rw [h]; unfold prodW0Prog prodW0Tile
    refine parityBitOk_append (parityBitOk_append (hB _ _ _ _) (parityBitOk_flatMap fun _ _ => ?_)) (hW _ _ _)
    refine parityBitOk_append (parityBitOk_append (parityBitOk_append (hB _ _ _ _) (hW _ _ _))
      (parityBitOk_flatMap fun _ _ => parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> first | apply hW | apply hC)) (hB _ _ _ _)))
      (parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> first | apply hW | apply hC)) (hB _ _ _ _))
  · rw [h]; unfold prodRestProg prodRestTile
    refine parityBitOk_append (parityBitOk_append (hB _ _ _ _) (parityBitOk_flatMap fun _ _ => ?_)) (hW _ _ _)
    refine parityBitOk_append (parityBitOk_append (hW _ _ _)
      (parityBitOk_flatMap fun _ _ => parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> first | apply hW | apply hC)) (hB _ _ _ _)))
      (parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> first | apply hW | apply hC)) (hB _ _ _ _))
  · rw [h]; unfold wg1Prog wg1Tile
    refine parityBitOk_append (parityBitOk_append (hB _ _ _ _)
      (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> apply hC)))
      (parityBitOk_flatMap fun _ _ => ?_)
    refine parityBitOk_append (parityBitOk_append ?_ (parityBitOk_flatMap fun _ _ => ?_)) ?_
    · refine parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> first | apply hW | apply hC))
        (hite _ _ _ (hC _ _ _ _) hnil)
    · refine parityBitOk_append (parityBitOk_append (parityBitOk_append (parityBitOk_append (hW _ _ _) (hB _ _ _ _))
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | apply hW | apply hC)))
        (hite _ _ _ (hC _ _ _ _) hnil))
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> first | apply hW | apply hC))
    · refine parityBitOk_append (parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | apply hW | apply hC))
        (hB _ _ _ _)) (hC _ _ _ _)
  · rw [h]; unfold wg2Prog wg2Tile
    refine parityBitOk_append (parityBitOk_append (hB _ _ _ _) (hC _ _ _ _))
      (parityBitOk_flatMap fun _ _ => ?_)
    refine parityBitOk_append (parityBitOk_append ?_ (parityBitOk_flatMap fun _ _ => ?_)) ?_
    · refine parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> first | apply hW | apply hC))
        (hite _ _ _ (hC _ _ _ _) hnil)
    · refine parityBitOk_append (parityBitOk_append (parityBitOk_append (hB _ _ _ _)
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> first | apply hW | apply hC)))
        (hite _ _ _ (hC _ _ _ _) hnil))
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> first | apply hW | apply hC))
    · refine parityBitOk_append (parityBitOk_append (parityBitOk_append (parityBitOk_append
        (hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | apply hW | apply hC))
        (hB _ _ _ _)) (hC _ _ _ _)) (hite _ _ _ (hB _ _ _ _) hnil)) (hite _ _ _ (hC _ _ _ _) hnil)
  · rcases h with h | h | h | ⟨m, _, h | h⟩ <;> rw [h] <;>
      exact hlist _ (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> first | apply hW | apply hC)

private theorem wn_same_thread {T N o : Nat} {t : Fin (allThreadsR T N).size} {i i' : Nat} {n n' : ℤ} {rk' : Nat}
    (hget' : ((allThreadsR T N)[t.1]'t.2)[i']? = some (actWaitP o n' rk'))
    (hi' : i' < i) (hle : n ≤ n' + 1) :
    ∃ i' < i, ∃ w', (fwd2DModel T N).waitObj? w' = some o ∧
      n ≤ (fwd2DPlan T N).num w' + 1 ∧
      Relation.ReflTransGen ((fwd2DModel T N).Edge (fwd2DPlan T N)) w' (t, i') := by
  have ⟨hw, hn, _⟩ := waitP_of_getElem? hget'
  exact ⟨i', hi', (t, i'), hw, by omega, .refl⟩

private theorem prod0_waitVEmpty_at {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i rk, (prod0Prog T N)[i]? = some (actWaitP (oVEmpty (b % 2)) ((b / 2 : Nat) - 1) rk) ∧
      i < 2 + T * Lprod0 N ∧
      (∀ k m, b < k * N + m + 1 → m < N - 1 → i < 2 + k * Lprod0 N + (11 + m * 12 + 0)) ∧
      (∀ k, b < k * N → i < 2 + k * Lprod0 N + 0) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hm0 : b % N = 0
  · have hbe : (b / N) * N = b := by omega
    refine ⟨2 + (b / N) * Lprod0 N + 0, R b + 10, ?_, ?_, ?_, ?_⟩
    · rw [prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]
      simp [hbe]
    · have : (b / N + 1) * Lprod0 N ≤ T * Lprod0 N := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at this ⊢; omega
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · omega
      · have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at this ⊢; omega
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at this ⊢; omega
  · let m0 := b % N - 1
    have hm0' : m0 < N - 1 := by omega
    have hbe : (b / N) * N + m0 + 1 = b := by omega
    have hjlt : 11 + m0 * 12 + 0 < Lprod0 N := by
      unfold Lprod0
      have : (m0 + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm0'
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨2 + (b / N) * Lprod0 N + (11 + m0 * 12 + 0), R ((b / N) * N + m0) + 150, ?_, ?_, ?_, ?_⟩
    · rw [prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm0' (by omega)]
      simp [hbe]
    · have : (b / N + 1) * Lprod0 N ≤ T * Lprod0 N := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : m0 < m := by omega
        omega
      · have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega

private theorem prod0_waitKEmpty_at {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i rk, (prod0Prog T N)[i]? = some (actWaitP (oKEmpty (b % 2)) ((b / 2 : Nat) - 1) rk) ∧
      i < 2 + T * Lprod0 N ∧
      (∀ k m, b < k * N + m + 1 → m < N - 1 → i < 2 + k * Lprod0 N + (11 + m * 12 + 3)) ∧
      (∀ k, b < k * N → i < 2 + k * Lprod0 N + 3) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hm0 : b % N = 0
  · have hbe : (b / N) * N = b := by omega
    refine ⟨2 + (b / N) * Lprod0 N + 3, R b + 40, ?_, ?_, ?_, ?_⟩
    · rw [prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]
      simp [hbe]
    · have : (b / N + 1) * Lprod0 N ≤ T * Lprod0 N := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at this ⊢; omega
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · omega
      · have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at this ⊢; omega
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at this ⊢; omega
  · let m0 := b % N - 1
    have hm0' : m0 < N - 1 := by omega
    have hbe : (b / N) * N + m0 + 1 = b := by omega
    have hjlt : 11 + m0 * 12 + 3 < Lprod0 N := by
      unfold Lprod0
      have : (m0 + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm0'
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨2 + (b / N) * Lprod0 N + (11 + m0 * 12 + 3), R ((b / N) * N + m0) + 180, ?_, ?_, ?_, ?_⟩
    · rw [prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm0' (by omega)]
      simp [hbe]
    · have : (b / N + 1) * Lprod0 N ≤ T * Lprod0 N := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : m0 < m := by omega
        omega
      · have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega

private theorem prod0_waitV_at {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i, (prod0Prog T N)[i]? = some (actWaitP (oVFull (b % 2)) (b / 2 : Nat) (R b + 300)) ∧
      (prod0Prog T N)[i + 1]? = some (actWaitP (oVtEmpty (b % 2)) ((b / 2 : Nat) - 1) (R b + 320)) ∧
      i + 1 < 2 + T * Lprod0 N ∧
      (∀ k m, b < k * N + m → m < N - 1 → i + 1 < 2 + k * Lprod0 N + (11 + m * 12 + 6)) ∧
      (∀ k, b < k * N + (N - 1) → i + 1 < 2 + k * Lprod0 N + (11 + (N - 1) * 12 + 0)) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hmlt : b % N < N - 1
  · have hjlt : 11 + (b % N) * 12 + 7 < Lprod0 N := by
      unfold Lprod0
      have : (b % N + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hmlt
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6), ?_, ?_, ?_, ?_, ?_⟩
    · rw [prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hmlt (by omega)]; simp [hbm]
    · rw [show 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 1 = 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 7) by omega,
          prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hmlt (by omega)]; simp [hbm]
    · have : (b / N + 1) * Lprod0 N ≤ T * Lprod0 N := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : b % N < m := by omega
        omega
      · have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : (b % N + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hmlt
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
  · have hbe : (b / N) * N + (N - 1) = b := by omega
    have hjlt : 11 + (N - 1) * 12 + 1 < Lprod0 N := by unfold Lprod0; omega
    refine ⟨2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12 + 0), ?_, ?_, ?_, ?_, ?_⟩
    · rw [prod0Prog_get_tile hk (by omega), prod0Tile_get_tail]; simp [hbe]
    · rw [show 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12 + 0) + 1 = 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12 + 1) by omega,
          prod0Prog_get_tile hk hjlt, prod0Tile_get_tail]; simp [hbe]
    · have : (b / N + 1) * Lprod0 N ≤ T * Lprod0 N := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k m hlt hm'
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega

private theorem prodW0_waitV_at {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i, (prodW0Prog T N)[i]? = some (actWaitP (oVFull (b % 2)) (b / 2 : Nat) (R b + 300)) ∧
      (prodW0Prog T N)[i + 1]? = some (actWaitP (oVtEmpty (b % 2)) ((b / 2 : Nat) - 1) (R b + 320)) ∧
      (∀ k m, b < k * N + m → m < N - 1 → i + 1 < 2 + k * LprodW0 N + (3 + m * 5 + 0)) ∧
      (∀ k, b < k * N + (N - 1) → i + 1 < 2 + k * LprodW0 N + (3 + (N - 1) * 5 + 0)) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hmlt : b % N < N - 1
  · have hjlt : 3 + (b % N) * 5 + 1 < LprodW0 N := by
      unfold LprodW0
      have : (b % N + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hmlt
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨2 + (b / N) * LprodW0 N + (3 + (b % N) * 5 + 0), ?_, ?_, ?_, ?_⟩
    · rw [prodW0Prog_get_tile hk (by omega), prodW0Tile_get_inner hmlt (by omega)]; simp [hbm]
    · rw [show 2 + (b / N) * LprodW0 N + (3 + (b % N) * 5 + 0) + 1 = 2 + (b / N) * LprodW0 N + (3 + (b % N) * 5 + 1) by omega,
          prodW0Prog_get_tile hk hjlt, prodW0Tile_get_inner hmlt (by omega)]; simp [hbm]
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : b % N < m := by omega
        omega
      · have : (b / N + 1) * LprodW0 N ≤ k * LprodW0 N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : (b % N + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hmlt
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (b / N + 1) * LprodW0 N ≤ k * LprodW0 N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
  · have hbe : (b / N) * N + (N - 1) = b := by omega
    have hjlt : 3 + (N - 1) * 5 + 1 < LprodW0 N := by unfold LprodW0; omega
    refine ⟨2 + (b / N) * LprodW0 N + (3 + (N - 1) * 5 + 0), ?_, ?_, ?_, ?_⟩
    · rw [prodW0Prog_get_tile hk (by omega), prodW0Tile_get_tail]; simp [hbe]
    · rw [show 2 + (b / N) * LprodW0 N + (3 + (N - 1) * 5 + 0) + 1 = 2 + (b / N) * LprodW0 N + (3 + (N - 1) * 5 + 1) by omega,
          prodW0Prog_get_tile hk hjlt, prodW0Tile_get_tail]; simp [hbe]
    · intro k m hlt hm'
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * LprodW0 N ≤ k * LprodW0 N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * LprodW0 N ≤ k * LprodW0 N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega

private theorem prodRest_waitV_at {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i, (prodRestProg T N)[i]? = some (actWaitP (oVFull (b % 2)) (b / 2 : Nat) (R b + 300)) ∧
      (prodRestProg T N)[i + 1]? = some (actWaitP (oVtEmpty (b % 2)) ((b / 2 : Nat) - 1) (R b + 320)) ∧
      (∀ k m, b < k * N + m → m < N - 1 → i + 1 < 2 + k * LprodRest N + (1 + m * 5 + 0)) ∧
      (∀ k, b < k * N + (N - 1) → i + 1 < 2 + k * LprodRest N + (1 + (N - 1) * 5 + 0)) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hmlt : b % N < N - 1
  · have hjlt : 1 + (b % N) * 5 + 1 < LprodRest N := by
      unfold LprodRest
      have : (b % N + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hmlt
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨2 + (b / N) * LprodRest N + (1 + (b % N) * 5 + 0), ?_, ?_, ?_, ?_⟩
    · rw [prodRestProg_get_tile hk (by omega), prodRestTile_get_inner hmlt (by omega)]; simp [hbm]
    · rw [show 2 + (b / N) * LprodRest N + (1 + (b % N) * 5 + 0) + 1 = 2 + (b / N) * LprodRest N + (1 + (b % N) * 5 + 1) by omega,
          prodRestProg_get_tile hk hjlt, prodRestTile_get_inner hmlt (by omega)]; simp [hbm]
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : b % N < m := by omega
        omega
      · have : (b / N + 1) * LprodRest N ≤ k * LprodRest N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : (b % N + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hmlt
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (b / N + 1) * LprodRest N ≤ k * LprodRest N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
  · have hbe : (b / N) * N + (N - 1) = b := by omega
    have hjlt : 1 + (N - 1) * 5 + 1 < LprodRest N := by unfold LprodRest; omega
    refine ⟨2 + (b / N) * LprodRest N + (1 + (N - 1) * 5 + 0), ?_, ?_, ?_, ?_⟩
    · rw [prodRestProg_get_tile hk (by omega), prodRestTile_get_tail]; simp [hbe]
    · rw [show 2 + (b / N) * LprodRest N + (1 + (N - 1) * 5 + 0) + 1 = 2 + (b / N) * LprodRest N + (1 + (N - 1) * 5 + 1) by omega,
          prodRestProg_get_tile hk hjlt, prodRestTile_get_tail]; simp [hbe]
    · intro k m hlt hm'
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * LprodRest N ≤ k * LprodRest N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * LprodRest N ≤ k * LprodRest N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega

private theorem wg1_waitKFull_at {isL : Bool} {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i rk, (wg1Prog isL T N)[i]? = some (actWaitP (oKFull (b % 2)) (b / 2 : Nat) rk) ∧
      (∀ k, b < k * N → i < 4 + k * Lwg1 isL N + 1) ∧
      (∀ k m, b < k * N + m + 1 → m < N - 1 → i < 4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + 0)) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hm0 : b % N = 0
  · have hbe : (b / N) * N = b := by omega
    refine ⟨4 + (b / N) * Lwg1 isL N + 1, R b + 520, ?_, ?_, ?_⟩
    · rw [wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega),
          wg1Tile_get_head (by cases isL <;> simp)]
      cases isL <;> simp [hbe]
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; unfold Lwg1 at this ⊢; cases isL <;> simp at this ⊢ <;> omega
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · cases isL <;> simp <;> omega
      · have : (b / N + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; unfold Lwg1 at this ⊢; cases isL <;> simp at this ⊢ <;> omega
  · let m0 := b % N - 1
    have hm0' : m0 < N - 1 := by omega
    have hbe : (b / N) * N + m0 + 1 = b := by omega
    have hjlt : (4 + if isL then 1 else 0) + m0 * (10 + if isL then 1 else 0) + 0 < Lwg1 isL N := by
      unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · have : (m0 + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hm0'
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (m0 + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm0'
        rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨4 + (b / N) * Lwg1 isL N + ((4 + if isL then 1 else 0) + m0 * (10 + if isL then 1 else 0) + 0),
        R ((b / N) * N + m0) + 610, ?_, ?_, ?_⟩
    · rw [wg1Prog_get_tile hk hjlt, wg1Tile_get_inner hm0' (by cases isL <;> simp)]
      cases isL <;> simp [hbe]
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : m0 < m := by omega
        cases isL <;> simp <;> omega
      · have : (b / N + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega

private theorem wg1_waitVtFull_at {isL : Bool} {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ i rk, (wg1Prog isL T N)[i]? = some (actWaitP (oVtFull (b % 2)) (b / 2 : Nat) rk) ∧
      (∀ k m, b < k * N + m → m < N - 1 → i < 4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + 4)) ∧
      (∀ k, b < k * N + (N - 1) → i < 4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 1)) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hmlt : b % N < N - 1
  · have hjlt : (4 + if isL then 1 else 0) + (b % N) * (10 + if isL then 1 else 0) + 4 < Lwg1 isL N := by
      unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · have : (b % N + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hmlt
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (b % N + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hmlt
        rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨4 + (b / N) * Lwg1 isL N + ((4 + if isL then 1 else 0) + (b % N) * (10 + if isL then 1 else 0) + 4),
        R b + 670, ?_, ?_, ?_⟩
    · rw [wg1Prog_get_tile hk hjlt, wg1Tile_get_inner hmlt (by cases isL <;> simp)]
      cases isL <;> simp [hbm]
    · intro k m hlt hm'
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · have : b % N < m := by omega
        cases isL <;> simp <;> omega
      · have : (b / N + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hkle : b / N ≤ k := by
        by_contra hc; have hgt : k < b / N := by omega
        have : (k + 1) * N ≤ (b / N) * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at this; omega
      rcases Nat.eq_or_lt_of_le hkle with rfl | hklt
      · cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · have : (b % N + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hmlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (b % N + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hmlt
          rw [Nat.add_mul, one_mul] at this; omega
      · have : (b / N + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ hklt
        rw [Nat.add_mul, one_mul] at this; omega
  · have hbe : (b / N) * N + (N - 1) = b := by omega
    have hjlt : (4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 1 < Lwg1 isL N := by
      unfold Lwg1; cases isL <;> simp <;> omega
    refine ⟨4 + (b / N) * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 1),
        R b + 620, ?_, ?_, ?_⟩
    · rw [wg1Prog_get_tile hk hjlt, wg1Tile_get_tail]; simp [hbe]
    · intro k m hlt hm'
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega
    · intro k hlt
      have hklt : b / N < k := by
        by_contra hc; have hle : k ≤ b / N := by omega
        have : k * N ≤ (b / N) * N := Nat.mul_le_mul_right N hle; omega
      have : (b / N + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ hklt
      rw [Nat.add_mul, one_mul] at this; omega

private theorem wg2Tile_tail_waitP_gt0 {isLW isTMA : Bool} {N k j2 o p : Nat} {n : ℤ} {rk : Nat}
    (hn : ¬ n ≤ 0)
    (h : (let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
      ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
       , actWaitP (oVtFull sL) rL (R bL + 620)
       , actContrib (oWg 2 (2 * bL + 1)) 1 0 (R bL + 650)
       , actWaitP (oWg 2 (2 * bL + 1)) 0 (R bL + 700)
       , actContrib (oVtEmpty sL) 1 rL (R bL + 720)
       , (.contrib oBar1 1, ((2 * k : Nat) : ℤ), R bL + 750)
       , (.waitRound oBar1, ((2 * k : Nat) : ℤ), R bL + 760)
       , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ]
       ++ (if isLW then [ (.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R bL + 790)
                        , (.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R bL + 810) ] else [])
       ++ (if isTMA then [ actContrib oBarO 1 (k : ℤ) (R bL + 830) ] else [])))[j2]? =
      some (.waitParity o p, n, rk)) :
    j2 = 1 ∧ o = oVtFull ((k * N + (N - 1)) % 2) ∧ n = ((k * N + (N - 1)) / 2 : Nat) := by
  dsimp only at h
  have hlt : j2 < 11 := by
    by_contra hc
    have hlen : ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R (k * N + (N - 1)) + 600)
       , actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)
       , actContrib (oWg 2 (2 * (k * N + (N - 1)) + 1)) 1 0 (R (k * N + (N - 1)) + 650)
       , actWaitP (oWg 2 (2 * (k * N + (N - 1)) + 1)) 0 (R (k * N + (N - 1)) + 700)
       , actContrib (oVtEmpty ((k * N + (N - 1)) % 2)) 1 ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 720)
       , (.contrib oBar1 1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 750)
       , (.waitRound oBar1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 760)
       , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R (k * N + (N - 1)) + 780) ]
       ++ (if isLW then [ (SyncAct.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 790)
                        , (SyncAct.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 810) ] else [])
       ++ (if isTMA then [ actContrib oBarO 1 (k : ℤ) (R (k * N + (N - 1)) + 830) ] else [])).length ≤ 11 := by
      cases isLW <;> cases isTMA <;> simp
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at h <;> (
    have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [actWaitP, actContrib] at h <;> first | omega | exact ⟨rfl, h.1.1.symm, h.2.1.symm⟩)

set_option maxHeartbeats 400000 in
theorem fwd2D_wellNumberedHB {T N : Nat} (hN : 1 ≤ N) :
    (fwd2DModel T N).WellNumberedHB (fwd2DPlan T N) where
  round := by
    intro t i o hact
    have hget : ∃ n rk, ((allThreadsR T N)[t.1]'t.2)[i]? = some (.waitRound o, n, rk) := by
      simp only [SyncModel.act, fwd2DModel, List.getElem?_map] at hact
      cases h : ((allThreadsR T N)[t.1]'t.2)[i]? with
      | none => rw [h] at hact; simp at hact
      | some x =>
        rw [h] at hact; simp at hact
        rcases x with ⟨a, n, rk⟩; simp at hact; subst hact; exact ⟨n, rk, rfl⟩
    obtain ⟨n, rk, hi⟩ := hget
    obtain ⟨a, rk', hpos, hprev⟩ := barSyncOk_allThreadsR T N t i o n rk hi
    refine ⟨a, hpos, ?_, ?_⟩
    · simp [SyncModel.act, fwd2DModel, hprev]
    · simp [fwd2DPlan, hprev, hi]
  parity := by
    intro t i o p hact
    have hget : ∃ n rk, ((allThreadsR T N)[t.1]'t.2)[i]? = some (.waitParity o p, n, rk) := by
      simp only [SyncModel.act, fwd2DModel, List.getElem?_map] at hact
      cases h : ((allThreadsR T N)[t.1]'t.2)[i]? with
      | none => rw [h] at hact; simp at hact
      | some x =>
        rw [h] at hact; simp at hact
        rcases x with ⟨a, n, rk⟩; simp at hact; subst hact; exact ⟨n, rk, rfl⟩
    obtain ⟨n, rk, hi⟩ := hget
    have hnum : (fwd2DPlan T N).num (t, i) = n := by simp [fwd2DPlan, hi]
    refine ⟨?_, ?_⟩
    · rw [hnum]; exact parityBitOk_allThreadsR T N t _ (List.mem_of_getElem? hi) o p rfl
    · rw [hnum]
      by_cases hle0 : n ≤ 0
      · exact Or.inl hle0
      right
      rcases classify_thread T N t with ht | ht | ht | ⟨isL, ht⟩ | ⟨isL, isLW, isTMA, ht⟩ | ⟨k, _, ht⟩
      · -- Case 1: `prod0Prog`
        rw [ht] at hi
        unfold prod0Prog actBarSync at hi
        rcases inv_pre_flatMap_post (fun k _ => len_prod0Tile N k) hi with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
        · simp only [List.length_cons, List.length_nil] at hj2
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> simp at hpre
        · simp only [List.length_cons, List.length_nil] at hidx
          rw [prod0Tile_eq] at htile
          rcases inv_pre_flatMap_post (L := 12) (fun _ _ => rfl) htile with ⟨hj11, hhead⟩ | ⟨m, hm, j2, hj12, hidx2, hinner⟩ | ⟨hge2, htail⟩
          · simp only [List.length_cons, List.length_nil] at hj11
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              simp [actWaitP, actContrib] at hhead
            · rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N - 2 < T * N := by have := b_lt_TN (N := N) hk (show 0 < N by omega); omega
              obtain ⟨i', rk', hi', _, _, hlt⟩ := prod0_waitVEmpty_at (T := T) (N := N) (b := k * N - 2) hN hb'
              have hmod : (k * N - 2) % 2 = k * N % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
            · rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N - 2 < T * N := by have := b_lt_TN (N := N) hk (show 0 < N by omega); omega
              obtain ⟨i', rk', hi', _, _, hlt⟩ := prod0_waitKEmpty_at (T := T) (N := N) (b := k * N - 2) hN hb'
              have hmod : (k * N - 2) % 2 = k * N % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
            · rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hk' : k - 1 < T := by omega
              have hi' : ((allThreadsR T N)[t.1]'t.2)[2 + (k - 1) * Lprod0 N + 10]? =
                  some (actWaitP oBarO (((k - 1 : Nat) : ℤ) - 1) (R ((k - 1) * N) + 120)) := by
                rw [ht, prod0Prog_get_tile hk' (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
              have hlt : 2 + (k - 1) * Lprod0 N + 10 < i := by
                have : (k - 1 + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at hidx this ⊢; omega
              exact wn_same_thread hi' hlt (by omega)
          · simp only [List.length_cons, List.length_nil] at hidx2
            have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 ∨ j2 = 11 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              simp [actWaitP, actContrib] at hinner
            · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + m + 1 - 2 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); omega
              obtain ⟨i', rk', hi', _, hlt, _⟩ := prod0_waitVEmpty_at (T := T) (N := N) (b := k * N + m + 1 - 2) hN hb'
              have hmod : (k * N + m + 1 - 2) % 2 = (k * N + m + 1) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; omega) (by omega)
            · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + m + 1 - 2 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); omega
              obtain ⟨i', rk', hi', _, hlt, _⟩ := prod0_waitKEmpty_at (T := T) (N := N) (b := k * N + m + 1 - 2) hN hb'
              have hmod : (k * N + m + 1 - 2) % 2 = (k * N + m + 1) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; omega) (by omega)
            · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + m - 2 < T * N := by have := b_lt_TN (N := N) hk (show m < N by omega); omega
              obtain ⟨i', hi', _, _, hlt, _⟩ := prod0_waitV_at (T := T) (N := N) (b := k * N + m - 2) hN hb'
              have hmod : (k * N + m - 2) % 2 = (k * N + m) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; omega) (by omega)
            · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + m - 2 < T * N := by have := b_lt_TN (N := N) hk (show m < N by omega); omega
              obtain ⟨i', _, hi', _, hlt, _⟩ := prod0_waitV_at (T := T) (N := N) (b := k * N + m - 2) hN hb'
              have hmod : (k * N + m - 2) % 2 = (k * N + m) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; omega) (by omega)
          · simp only [List.length_cons, List.length_nil] at hge2 htail
            let j2 := j - (11 + (N - 1) * 12)
            have hj2 : j2 < 6 := by unfold Lprod0 at hj; omega
            have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 := by omega
            rcases this with h0|h0|h0|h0|h0|h0 <;> rw [show j - (11 + (N - 1) * 12) = j2 from rfl, h0] at htail <;>
              simp [actWaitP, actContrib] at htail
            · rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + (N - 1) - 2 < T * N := by have := b_lt_TN (N := N) hk (show N - 1 < N by omega); omega
              obtain ⟨i', hi', _, _, _, hlt⟩ := prod0_waitV_at (T := T) (N := N) (b := k * N + (N - 1) - 2) hN hb'
              have hmod : (k * N + (N - 1) - 2) % 2 = (k * N + (N - 1)) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
            · rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + (N - 1) - 2 < T * N := by have := b_lt_TN (N := N) hk (show N - 1 < N by omega); omega
              obtain ⟨i', _, hi', _, _, hlt⟩ := prod0_waitV_at (T := T) (N := N) (b := k * N + (N - 1) - 2) hN hb'
              have hmod : (k * N + (N - 1) - 2) % 2 = (k * N + (N - 1)) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
        · simp only [List.length_cons, List.length_nil] at hge hpost
          let d := i - (2 + T * Lprod0 N)
          have hd : d < 7 := by
            by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
          have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
          rcases this with h0|h0|h0|h0|h0|h0|h0 <;> rw [show i - (2 + T * Lprod0 N) = d from rfl, h0] at hpost <;>
            simp [actWaitP] at hpost <;> rcases hpost with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · have hk' : T - 1 < T := by omega
            have hi' : ((allThreadsR T N)[t.1]'t.2)[2 + (T - 1) * Lprod0 N + 10]? =
                some (actWaitP oBarO (((T - 1 : Nat) : ℤ) - 1) (R ((T - 1) * N) + 120)) := by
              rw [ht, prod0Prog_get_tile hk' (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
            have hlt : 2 + (T - 1) * Lprod0 N + 10 < i := by
              have : (T - 1 + 1) * Lprod0 N ≤ T * Lprod0 N := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at hge this ⊢; omega
            exact wn_same_thread hi' hlt (by omega)
          · obtain ⟨i', rk', hi', hlt, _, _⟩ := prod0_waitKEmpty_at (T := T) (N := N) (b := T * N - 2) hN (by omega)
            have hmod : (T * N - 2) % 2 = T * N % 2 := by omega
            rw [hmod] at hi'
            exact wn_same_thread (by rw [ht]; exact hi') (by omega) (by omega)
          · obtain ⟨i', rk', hi', hlt, _, _⟩ := prod0_waitKEmpty_at (T := T) (N := N) (b := T * N - 1) hN (by omega)
            have hmod : (T * N - 1) % 2 = 1 - T * N % 2 := by omega
            rw [hmod] at hi'
            exact wn_same_thread (by rw [ht]; exact hi') (by omega) (by omega)
          · obtain ⟨i', _, hi', hlt, _, _⟩ := prod0_waitV_at (T := T) (N := N) (b := T * N - 2) hN (by omega)
            have hmod : (T * N - 2) % 2 = T * N % 2 := by omega
            rw [hmod] at hi'
            exact wn_same_thread (by rw [ht]; exact hi') (by omega) (by omega)
          · obtain ⟨i', _, hi', hlt, _, _⟩ := prod0_waitV_at (T := T) (N := N) (b := T * N - 1) hN (by omega)
            have hmod : (T * N - 1) % 2 = 1 - T * N % 2 := by omega
            rw [hmod] at hi'
            exact wn_same_thread (by rw [ht]; exact hi') (by omega) (by omega)
          · obtain ⟨i', rk', hi', hlt, _, _⟩ := prod0_waitVEmpty_at (T := T) (N := N) (b := T * N - 2) hN (by omega)
            have hmod : (T * N - 2) % 2 = T * N % 2 := by omega
            rw [hmod] at hi'
            exact wn_same_thread (by rw [ht]; exact hi') (by omega) (by omega)
          · obtain ⟨i', rk', hi', hlt, _, _⟩ := prod0_waitVEmpty_at (T := T) (N := N) (b := T * N - 1) hN (by omega)
            have hmod : (T * N - 1) % 2 = 1 - T * N % 2 := by omega
            rw [hmod] at hi'
            exact wn_same_thread (by rw [ht]; exact hi') (by omega) (by omega)
      · -- Case 2: `prodW0Prog`
        rw [ht] at hi; unfold prodW0Prog actBarSync at hi
        rcases inv_pre_flatMap_post (fun k _ => len_prodW0Tile N k) hi with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
        · simp only [List.length_cons, List.length_nil] at hj2
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> simp at hpre
        · simp only [List.length_cons, List.length_nil] at hidx
          rw [prodW0Tile_eq] at htile
          rcases inv_pre_flatMap_post (L := 5) (fun _ _ => rfl) htile with ⟨hj3, hhead⟩ | ⟨m, hm, j2, hj5, hidx2, hinner⟩ | ⟨hge2, htail⟩
          · simp only [List.length_cons, List.length_nil] at hj3
            have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp [actWaitP] at hhead
            rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            have hk' : k - 1 < T := by omega
            have hi' : ((allThreadsR T N)[t.1]'t.2)[2 + (k - 1) * LprodW0 N + 2]? =
                some (actWaitP oBarO (((k - 1 : Nat) : ℤ) - 1) (R ((k - 1) * N) + 120)) := by
              rw [ht, prodW0Prog_get_tile hk' (by unfold LprodW0; omega), prodW0Tile_get_head (by omega)]; rfl
            have hlt : 2 + (k - 1) * LprodW0 N + 2 < i := by
              have : (k - 1 + 1) * LprodW0 N ≤ k * LprodW0 N := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at this; unfold LprodW0 at hidx this ⊢; omega
            exact wn_same_thread hi' hlt (by omega)
          · simp only [List.length_cons, List.length_nil] at hidx2
            have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner
            · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + m - 2 < T * N := by have := b_lt_TN (N := N) hk (show m < N by omega); omega
              obtain ⟨i', hi', _, hlt, _⟩ := prodW0_waitV_at (T := T) (N := N) (b := k * N + m - 2) hN hb'
              have hmod : (k * N + m - 2) % 2 = (k * N + m) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; omega) (by omega)
            · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + m - 2 < T * N := by have := b_lt_TN (N := N) hk (show m < N by omega); omega
              obtain ⟨i', _, hi', hlt, _⟩ := prodW0_waitV_at (T := T) (N := N) (b := k * N + m - 2) hN hb'
              have hmod : (k * N + m - 2) % 2 = (k * N + m) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; omega) (by omega)
          · simp only [List.length_cons, List.length_nil] at hge2 htail
            let j2 := j - (3 + (N - 1) * 5)
            have hj2 : j2 < 5 := by unfold LprodW0 at hj; omega
            have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
            rcases this with h0|h0|h0|h0|h0 <;> rw [show j - (3 + (N - 1) * 5) = j2 from rfl, h0] at htail <;>
              simp [actWaitP, actContrib] at htail
            · rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + (N - 1) - 2 < T * N := by have := b_lt_TN (N := N) hk (show N - 1 < N by omega); omega
              obtain ⟨i', hi', _, _, hlt⟩ := prodW0_waitV_at (T := T) (N := N) (b := k * N + (N - 1) - 2) hN hb'
              have hmod : (k * N + (N - 1) - 2) % 2 = (k * N + (N - 1)) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
            · rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + (N - 1) - 2 < T * N := by have := b_lt_TN (N := N) hk (show N - 1 < N by omega); omega
              obtain ⟨i', _, hi', _, hlt⟩ := prodW0_waitV_at (T := T) (N := N) (b := k * N + (N - 1) - 2) hN hb'
              have hmod : (k * N + (N - 1) - 2) % 2 = (k * N + (N - 1)) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
        · simp only [List.length_cons, List.length_nil] at hge hpost
          have hd0 : i - (2 + T * LprodW0 N) = 0 := by
            by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
          rw [hd0] at hpost; simp [actWaitP] at hpost; rcases hpost with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          have hk' : T - 1 < T := by omega
          have hi' : ((allThreadsR T N)[t.1]'t.2)[2 + (T - 1) * LprodW0 N + 2]? =
              some (actWaitP oBarO (((T - 1 : Nat) : ℤ) - 1) (R ((T - 1) * N) + 120)) := by
            rw [ht, prodW0Prog_get_tile hk' (by unfold LprodW0; omega), prodW0Tile_get_head (by omega)]; rfl
          have hlt : 2 + (T - 1) * LprodW0 N + 2 < i := by
            have : (T - 1 + 1) * LprodW0 N ≤ T * LprodW0 N := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; unfold LprodW0 at hge this ⊢; omega
          exact wn_same_thread hi' hlt (by omega)
      · -- Case 3: `prodRestProg`
        rw [ht] at hi; unfold prodRestProg actBarSync at hi
        rcases inv_pre_flatMap_post (fun k _ => len_prodRestTile N k) hi with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
        · simp only [List.length_cons, List.length_nil] at hj2
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> simp at hpre
        · simp only [List.length_cons, List.length_nil] at hidx
          rw [prodRestTile_eq] at htile
          rcases inv_pre_flatMap_post (L := 5) (fun _ _ => rfl) htile with ⟨hj1, hhead⟩ | ⟨m, hm, j2, hj5, hidx2, hinner⟩ | ⟨hge2, htail⟩
          · simp only [List.length_cons, List.length_nil] at hj1
            have : j = 0 := by omega
            subst this; simp [actWaitP] at hhead; rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            have hk' : k - 1 < T := by omega
            have hi' : ((allThreadsR T N)[t.1]'t.2)[2 + (k - 1) * LprodRest N + 0]? =
                some (actWaitP oBarO (((k - 1 : Nat) : ℤ) - 1) (R ((k - 1) * N) + 120)) := by
              rw [ht, prodRestProg_get_tile hk' (by unfold LprodRest; omega), prodRestTile_get_head (by omega)]; rfl
            have hlt : 2 + (k - 1) * LprodRest N + 0 < i := by
              have : (k - 1 + 1) * LprodRest N ≤ k * LprodRest N := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at this; unfold LprodRest at hidx this ⊢; omega
            exact wn_same_thread hi' hlt (by omega)
          · simp only [List.length_cons, List.length_nil] at hidx2
            have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner
            · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + m - 2 < T * N := by have := b_lt_TN (N := N) hk (show m < N by omega); omega
              obtain ⟨i', hi', _, hlt, _⟩ := prodRest_waitV_at (T := T) (N := N) (b := k * N + m - 2) hN hb'
              have hmod : (k * N + m - 2) % 2 = (k * N + m) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; omega) (by omega)
            · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + m - 2 < T * N := by have := b_lt_TN (N := N) hk (show m < N by omega); omega
              obtain ⟨i', _, hi', hlt, _⟩ := prodRest_waitV_at (T := T) (N := N) (b := k * N + m - 2) hN hb'
              have hmod : (k * N + m - 2) % 2 = (k * N + m) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; omega) (by omega)
          · simp only [List.length_cons, List.length_nil] at hge2 htail
            let j2 := j - (1 + (N - 1) * 5)
            have hj2 : j2 < 5 := by unfold LprodRest at hj; omega
            have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
            rcases this with h0|h0|h0|h0|h0 <;> rw [show j - (1 + (N - 1) * 5) = j2 from rfl, h0] at htail <;>
              simp [actWaitP, actContrib] at htail
            · rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + (N - 1) - 2 < T * N := by have := b_lt_TN (N := N) hk (show N - 1 < N by omega); omega
              obtain ⟨i', hi', _, _, hlt⟩ := prodRest_waitV_at (T := T) (N := N) (b := k * N + (N - 1) - 2) hN hb'
              have hmod : (k * N + (N - 1) - 2) % 2 = (k * N + (N - 1)) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
            · rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + (N - 1) - 2 < T * N := by have := b_lt_TN (N := N) hk (show N - 1 < N by omega); omega
              obtain ⟨i', _, hi', _, hlt⟩ := prodRest_waitV_at (T := T) (N := N) (b := k * N + (N - 1) - 2) hN hb'
              have hmod : (k * N + (N - 1) - 2) % 2 = (k * N + (N - 1)) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
        · simp only [List.length_cons, List.length_nil] at hge hpost
          have hd0 : i - (2 + T * LprodRest N) = 0 := by
            by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
          rw [hd0] at hpost; simp [actWaitP] at hpost; rcases hpost with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          have hk' : T - 1 < T := by omega
          have hi' : ((allThreadsR T N)[t.1]'t.2)[2 + (T - 1) * LprodRest N + 0]? =
              some (actWaitP oBarO (((T - 1 : Nat) : ℤ) - 1) (R ((T - 1) * N) + 120)) := by
            rw [ht, prodRestProg_get_tile hk' (by unfold LprodRest; omega), prodRestTile_get_head (by omega)]; rfl
          have hlt : 2 + (T - 1) * LprodRest N + 0 < i := by
            have : (T - 1 + 1) * LprodRest N ≤ T * LprodRest N := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; unfold LprodRest at hge this ⊢; omega
          exact wn_same_thread hi' hlt (by omega)
      · -- Case 4: `wg1Prog isL`
        rw [ht, wg1Prog_eq] at hi
        rcases inv_pre_flatMap (fun k _ => len_wg1Tile isL N k) hi with ⟨hj4, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩
        · simp only [List.length_cons, List.length_nil] at hj4
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl|rfl|rfl|rfl <;> simp [actContrib] at hpre
        · simp only [List.length_cons, List.length_nil] at hidx
          rw [wg1Tile_eq] at htile
          have hheadLen : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
              , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
              , actContrib (oWg 1 (2 * (k * N))) 1 0 (R (k * N) + 535)
              , actWaitP (oWg 1 (2 * (k * N))) 0 (R (k * N) + 545) ]
              ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
              4 + if isL then 1 else 0 := by cases isL <;> simp
          rcases inv_pre_flatMap_post (L := 10 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp) htile with
            ⟨hjH, hhead⟩ | ⟨m, hm, j2, hjI, hidx2, hinner⟩ | ⟨hge2, htail⟩
          · rw [hheadLen] at hjH
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ (isL = true ∧ j = 4) := by cases isL <;> simp at hjH ⊢ <;> omega
            rcases this with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
            · have hhead' : o = oQFull ∧ n = (k : ℤ) := by
                cases isL <;> simp [actWaitP] at hhead <;> exact ⟨hhead.1.1.symm, hhead.2.1.symm⟩
              rcases hhead' with ⟨rfl, rfl⟩
              have hk' : k - 1 < T := by omega
              have hi' : ((allThreadsR T N)[t.1]'t.2)[4 + (k - 1) * Lwg1 isL N + 0]? =
                  some (actWaitP oQFull ((k - 1 : Nat) : ℤ) (R ((k - 1) * N) + 510)) := by
                rw [ht, wg1Prog_get_tile hk' (by unfold Lwg1; cases isL <;> simp <;> omega),
                    wg1Tile_get_head (by cases isL <;> simp)]; rfl
              have hlt : 4 + (k - 1) * Lwg1 isL N + 0 < i := by
                have : (k - 1 + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; unfold Lwg1 at hidx this ⊢; cases isL <;> simp at hidx this ⊢ <;> omega
              exact wn_same_thread hi' hlt (by omega)
            · have hhead' : o = oKFull (k * N % 2) ∧ n = (k * N / 2 : Nat) := by
                cases isL <;> simp [actWaitP] at hhead <;> exact ⟨hhead.1.1.symm, hhead.2.1.symm⟩
              rcases hhead' with ⟨rfl, rfl⟩
              have hb' : k * N - 2 < T * N := by have := b_lt_TN (N := N) hk (show 0 < N by omega); omega
              obtain ⟨i', rk', hi', hlt, _⟩ := wg1_waitKFull_at (isL := isL) (T := T) (N := N) (b := k * N - 2) hN hb'
              have hmod : (k * N - 2) % 2 = k * N % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
            · cases isL <;> simp [actContrib] at hhead
            · cases isL <;> simp [actWaitP] at hhead <;> omega
            · simp [actContrib] at hhead
          · rw [hheadLen] at hidx2
            cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at hjI hidx2 hinner
            · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner
              · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                have hb' : k * N + m + 1 - 2 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); omega
                obtain ⟨i', rk', hi', _, hlt⟩ := wg1_waitKFull_at (isL := false) (T := T) (N := N) (b := k * N + m + 1 - 2) hN hb'
                have hmod : (k * N + m + 1 - 2) % 2 = (k * N + m + 1) % 2 := by omega
                rw [hmod] at hi'
                exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; simp at this; omega) (by omega)
              · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                have hb' : k * N + m - 2 < T * N := by have := b_lt_TN (N := N) hk (show m < N by omega); omega
                obtain ⟨i', rk', hi', hlt, _⟩ := wg1_waitVtFull_at (isL := false) (T := T) (N := N) (b := k * N + m - 2) hN hb'
                have hmod : (k * N + m - 2) % 2 = (k * N + m) % 2 := by omega
                rw [hmod] at hi'
                exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; simp at this; omega) (by omega)
              · omega
              · omega
            · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner
              · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                have hb' : k * N + m + 1 - 2 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); omega
                obtain ⟨i', rk', hi', _, hlt⟩ := wg1_waitKFull_at (isL := true) (T := T) (N := N) (b := k * N + m + 1 - 2) hN hb'
                have hmod : (k * N + m + 1 - 2) % 2 = (k * N + m + 1) % 2 := by omega
                rw [hmod] at hi'
                exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; simp at this; omega) (by omega)
              · rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                have hb' : k * N + m - 2 < T * N := by have := b_lt_TN (N := N) hk (show m < N by omega); omega
                obtain ⟨i', rk', hi', hlt, _⟩ := wg1_waitVtFull_at (isL := true) (T := T) (N := N) (b := k * N + m - 2) hN hb'
                have hmod : (k * N + m - 2) % 2 = (k * N + m) % 2 := by omega
                rw [hmod] at hi'
                exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k m (by omega) hm; simp at this; omega) (by omega)
              · omega
              · omega
          · rw [hheadLen] at hge2 htail
            let j2 := j - ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0))
            have hj2 : j2 < 8 := by dsimp only [j2]; unfold Lwg1 at hj; cases isL <;> simp at hj ⊢ <;> omega
            have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 := by omega
            rcases this with h0|h0|h0|h0|h0|h0|h0|h0 <;>
              rw [show j - ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0)) = j2 from rfl, h0] at htail <;>
              simp [actWaitP, actContrib] at htail
            · rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hb' : k * N + (N - 1) - 2 < T * N := by have := b_lt_TN (N := N) hk (show N - 1 < N by omega); omega
              obtain ⟨i', rk', hi', _, hlt⟩ := wg1_waitVtFull_at (isL := isL) (T := T) (N := N) (b := k * N + (N - 1) - 2) hN hb'
              have hmod : (k * N + (N - 1) - 2) % 2 = (k * N + (N - 1)) % 2 := by omega
              rw [hmod] at hi'
              exact wn_same_thread (by rw [ht]; exact hi') (by have := hlt k (by omega); omega) (by omega)
            · omega
      · -- Case 5: `wg2Prog isL isLW isTMA` (cross-thread HB via `tWg1L` for `oKFull` & `oVtFull`)
        rw [ht, wg2Prog_eq] at hi
        rcases inv_pre_flatMap (fun k _ => len_wg2Tile isL isLW isTMA N k) hi with ⟨hj3, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩
        · simp only [List.length_cons, List.length_nil] at hj3
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl|rfl|rfl <;> simp [actContrib] at hpre
        · simp only [List.length_cons, List.length_nil] at hidx
          rw [wg2Tile_eq] at htile
          have hheadLen : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
              , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
              , actContrib (oWg 2 (2 * (k * N))) 1 0 (R (k * N) + 535)
              , actWaitP (oWg 2 (2 * (k * N))) 0 (R (k * N) + 545) ]
              ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
              4 + if isL then 1 else 0 := by cases isL <;> simp
          rcases inv_pre_flatMap_post (L := 8 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp) htile with
            ⟨hjH, hhead⟩ | ⟨m, hm, j2, hjI, hidx2, hinner⟩ | ⟨hge2, htail⟩
          · rw [hheadLen] at hjH
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ (isL = true ∧ j = 4) := by cases isL <;> simp at hjH ⊢ <;> omega
            rcases this with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
            · have hhead' : o = oQFull ∧ n = (k : ℤ) := by
                cases isL <;> simp [actWaitP] at hhead <;> exact ⟨hhead.1.1.symm, hhead.2.1.symm⟩
              rcases hhead' with ⟨rfl, rfl⟩
              have hk' : k - 1 < T := by omega
              have hi' : ((allThreadsR T N)[t.1]'t.2)[3 + (k - 1) * Lwg2 isL isLW isTMA N + 0]? =
                  some (actWaitP oQFull ((k - 1 : Nat) : ℤ) (R ((k - 1) * N) + 510)) := by
                rw [ht, wg2Prog_get_tile hk' (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega),
                    wg2Tile_get_head (by cases isL <;> simp)]; rfl
              have hlt : 3 + (k - 1) * Lwg2 isL isLW isTMA N + 0 < i := by
                have : (k - 1 + 1) * Lwg2 isL isLW isTMA N ≤ k * Lwg2 isL isLW isTMA N := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; unfold Lwg2 at hidx this ⊢; cases isL <;> cases isLW <;> cases isTMA <;> simp at hidx this ⊢ <;> omega
              exact wn_same_thread hi' hlt (by omega)
            · have hhead' : o = oKFull (k * N % 2) ∧ n = (k * N / 2 : Nat) := by
                cases isL <;> simp [actWaitP] at hhead <;> exact ⟨hhead.1.1.symm, hhead.2.1.symm⟩
              rcases hhead' with ⟨rfl, rfl⟩
              have hk1 : 1 ≤ k := by
                by_contra hc
                have hk0 : k = 0 := by omega
                rw [hk0] at hle0; exact hle0 (by simp)
              have hb' : k * N - 2 < T * N := by have := b_lt_TN (N := N) hk (show 0 < N by omega); omega
              obtain ⟨iw, hiwlt, hww, hnw, hiwbd⟩ := wg1L_waitKFull (T := T) (N := N) (b := k * N - 2) hN hb'
              have hdivk : (k * N - 2) / N ≤ k - 1 := by
                have hlt1 : k * N - 2 < k * N := by
                  have : 1 * 1 ≤ k * N := Nat.mul_le_mul hk1 hN; omega
                have hq := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).2 hlt1
                omega
              have ⟨hc1, hnc1, hltc1⟩ := wg1L_contribBar1_even (T := T) (N := N) (k := k - 1) (by omega)
              have hiwle : iw ≤ 4 + (k - 1) * Lwg1 true N + (5 + (N - 1) * 11 + 5) := by
                rcases Nat.eq_or_lt_of_le hdivk with heq | hltq
                · rw [heq] at hiwbd; omega
                · have : ((k * N - 2) / N + 1) * Lwg1 true N ≤ (k - 1) * Lwg1 true N := Nat.mul_le_mul_right _ hltq
                  rw [Nat.add_mul, one_mul] at this; unfold Lwg1 at hiwbd this ⊢; simp at hiwbd this ⊢; omega
              let iBar := 3 + (k - 1) * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 6)
              have hjBar : (4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 6 < Lwg2 isL isLW isTMA N := by
                unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega
              have hgetBar : ((allThreadsR T N)[t.1]'t.2)[iBar]? =
                  some (.waitRound oBar1, ((2 * (k - 1) : Nat) : ℤ), R ((k - 1) * N + (N - 1)) + 760) := by
                rw [ht, wg2Prog_get_tile (by omega) hjBar, wg2Tile_get_tail]; rfl
              have ⟨hwBar, hnBar, _⟩ := waitR_of_getElem? hgetBar
              have hiBarLt : iBar < i := by
                have : (k - 1 + 1) * Lwg2 isL isLW isTMA N ≤ k * Lwg2 isL isLW isTMA N := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega
              have hrt1 : Relation.ReflTransGen ((fwd2DModel T N).Edge (fwd2DPlan T N))
                  (tWg1L T N, iw) (tWg1L T N, 4 + (k - 1) * Lwg1 true N + (5 + (N - 1) * 11 + 5)) :=
                rt_prog hiwle hltc1
              have hedge : (fwd2DModel T N).Edge (fwd2DPlan T N)
                  (tWg1L T N, 4 + (k - 1) * Lwg1 true N + (5 + (N - 1) * 11 + 5)) (t, iBar) :=
                .phase hc1 hwBar (by rw [hnc1, hnBar])
              have hmod : (k * N - 2) % 2 = k * N % 2 := by omega
              refine ⟨iBar, hiBarLt, (tWg1L T N, iw), by rw [hww, hmod], by rw [hnw]; omega, hrt1.tail hedge⟩
            · cases isL <;> simp [actContrib] at hhead
            · cases isL <;> simp [actWaitP] at hhead <;> omega
            · simp [actContrib] at hhead
          · clear htile hi; rw [hheadLen] at hidx2
            cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at hjI hinner
            · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;> omega
            · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;> omega
          · rw [hheadLen] at hge2 htail
            let j2 := j - ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0))
            have hvt := wg2Tile_tail_waitP_gt0 (isLW := isLW) (isTMA := isTMA) (N := N) (k := k) (j2 := j2) hle0 htail
            rcases hvt with ⟨hj2eq, rfl, rfl⟩
            have hbL : k * N + (N - 1) ≥ 2 := by omega
            have hb' : k * N + (N - 1) - 2 < T * N := by have := b_lt_TN (N := N) hk (show N - 1 < N by omega); omega
            obtain ⟨iw, hiwlt, hww, hnw, hiwInner, hiwbd⟩ := wg1L_waitVtFull (T := T) (N := N) (b := k * N + (N - 1) - 2) hN hb'
            have hmod : (k * N + (N - 1) - 2) % 2 = (k * N + (N - 1)) % 2 := by omega
            by_cases hN3 : 3 ≤ N
            · let m' := N - 3
              have hm' : m' < N - 1 := by omega
              have hdiv : (k * N + (N - 1) - 2) / N = k := by
                have h1 : k * N + (N - 1) - 2 = N * k + m' := by rw [Nat.mul_comm]; omega
                rw [h1, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega)]; omega
              have hrem : (k * N + (N - 1) - 2) % N = m' := by
                have h1 : k * N + (N - 1) - 2 = N * k + m' := by rw [Nat.mul_comm]; omega
                rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have hiwEq : iw = 4 + k * Lwg1 true N + (5 + m' * 11 + 4) := by
                have h := hiwInner (by rw [hrem]; omega)
                rw [hdiv, hrem] at h; exact h
              have ⟨hc10, hnc10, hltc10⟩ := wg1L_contribBar10 (T := T) (N := N) hk hm'
              let iBar10 := 3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + m' * (8 + if isL then 1 else 0) + 1)
              have hjBar10 : (4 + if isL then 1 else 0) + m' * (8 + if isL then 1 else 0) + 1 < Lwg2 isL isLW isTMA N := by
                unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> (
                  first
                  | (have : (m' + 1) * 8 ≤ (N - 1) * 8 := Nat.mul_le_mul_right 8 hm'; rw [Nat.add_mul, one_mul] at this; omega)
                  | (have : (m' + 1) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hm'; rw [Nat.add_mul, one_mul] at this; omega))
              have hgetBar10 : ((allThreadsR T N)[t.1]'t.2)[iBar10]? =
                  some (.waitRound oBar10, ((k * (N - 1) + m' : Nat) : ℤ), R (k * N + m') + 735) := by
                rw [ht, wg2Prog_get_tile hk hjBar10, wg2Tile_get_inner hm' (by cases isL <;> simp)]
                cases isL <;> rfl
              have ⟨hwBar10, hnBar10, _⟩ := waitR_of_getElem? hgetBar10
              have hiBar10Lt : iBar10 < i := by
                dsimp only [iBar10, j2] at hj2eq ⊢
                cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hj2eq hge2 hidx ⊢
                · have : (m' + 1) * 8 ≤ (N - 1) * 8 := Nat.mul_le_mul_right 8 hm'; rw [Nat.add_mul, one_mul] at this; omega
                · have : (m' + 1) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hm'; rw [Nat.add_mul, one_mul] at this; omega
              have hrt1 : Relation.ReflTransGen ((fwd2DModel T N).Edge (fwd2DPlan T N))
                  (tWg1L T N, iw) (tWg1L T N, 4 + k * Lwg1 true N + (5 + m' * 11 + 6)) :=
                rt_prog (by rw [hiwEq]; omega) hltc10
              have hedge : (fwd2DModel T N).Edge (fwd2DPlan T N)
                  (tWg1L T N, 4 + k * Lwg1 true N + (5 + m' * 11 + 6)) (t, iBar10) :=
                .phase hc10 hwBar10 (by rw [hnc10, hnBar10])
              refine ⟨iBar10, hiBar10Lt, (tWg1L T N, iw), by rw [hww, hmod], by rw [hnw]; omega, hrt1.tail hedge⟩
            · have hk1 : 1 ≤ k := by
                by_contra hc
                have hk0 : k = 0 := by omega
                rw [hk0] at hbL; omega
              have hdivk : (k * N + (N - 1) - 2) / N ≤ k - 1 := by
                have hlt1 : k * N + (N - 1) - 2 < k * N := by omega
                have hq := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).2 hlt1
                omega
              have ⟨hc1, hnc1, hltc1⟩ := wg1L_contribBar1_even (T := T) (N := N) (k := k - 1) (by omega)
              have hiwle : iw ≤ 4 + (k - 1) * Lwg1 true N + (5 + (N - 1) * 11 + 5) := by
                rcases Nat.eq_or_lt_of_le hdivk with heq | hltq
                · rw [heq] at hiwbd; omega
                · have : ((k * N + (N - 1) - 2) / N + 1) * Lwg1 true N ≤ (k - 1) * Lwg1 true N := Nat.mul_le_mul_right _ hltq
                  rw [Nat.add_mul, one_mul] at this; unfold Lwg1 at hiwbd this ⊢; simp at hiwbd this ⊢; omega
              let iBar := 3 + (k - 1) * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 6)
              have hjBar : (4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 6 < Lwg2 isL isLW isTMA N := by
                unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega
              have hgetBar : ((allThreadsR T N)[t.1]'t.2)[iBar]? =
                  some (.waitRound oBar1, ((2 * (k - 1) : Nat) : ℤ), R ((k - 1) * N + (N - 1)) + 760) := by
                rw [ht, wg2Prog_get_tile (by omega) hjBar, wg2Tile_get_tail]; rfl
              have ⟨hwBar, hnBar, _⟩ := waitR_of_getElem? hgetBar
              have hiBarLt : iBar < i := by
                have : (k - 1 + 1) * Lwg2 isL isLW isTMA N ≤ k * Lwg2 isL isLW isTMA N := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega
              have hrt1 : Relation.ReflTransGen ((fwd2DModel T N).Edge (fwd2DPlan T N))
                  (tWg1L T N, iw) (tWg1L T N, 4 + (k - 1) * Lwg1 true N + (5 + (N - 1) * 11 + 5)) :=
                rt_prog hiwle hltc1
              have hedge : (fwd2DModel T N).Edge (fwd2DPlan T N)
                  (tWg1L T N, 4 + (k - 1) * Lwg1 true N + (5 + (N - 1) * 11 + 5)) (t, iBar) :=
                .phase hc1 hwBar (by rw [hnc1, hnBar])
              refine ⟨iBar, hiBarLt, (tWg1L T N, iw), by rw [hww, hmod], by rw [hnw]; omega, hrt1.tail hedge⟩
      · -- Case 6: copy threads
        rcases ht with h | h | h | ⟨m, _, h | h⟩ <;> rw [h] at hi <;> (
          have : i = 0 ∨ i = 1 := by
            by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
          rcases this with rfl | rfl <;> simp [actWaitP, actContrib] at hi <;> omega)

end Milestones
/-! ## 10. Canonical Thread Milestones & `NoLapping` -/

section NoLappingSec

-- Canonical thread uniqueness lemmas (for `NoEarlyArrival` and `NoLapping`)
private theorem allThreadsR_cta_fin {T N : Nat} (t : Fin (allThreadsR T N).size) (h : t.1 < 384) :
    (allThreadsR T N)[t.1]'t.2 = ctaThreadProg T N t.1 :=
  allThreadsR_cta h

private theorem prod0_step_idx_lt_next2 {N b : Nat} (hN : 1 ≤ N) :
    let k1 := b / N; let m1 := b % N
    let b2 := b + 2; let k2 := b2 / N; let m2 := b2 % N
    (if m1 < N - 1 then 2 + k1 * Lprod0 N + (11 + m1 * 12 + 11)
     else 2 + k1 * Lprod0 N + (11 + (N - 1) * 12 + 5)) <
    (if m2 = 0 then 2 + k2 * Lprod0 N + 0
     else 2 + k2 * Lprod0 N + (11 + (m2 - 1) * 12 + 0)) := by
  dsimp only
  have hbm1 : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  have hbm2 : ((b + 2) / N) * N + (b + 2) % N = b + 2 := by rw [Nat.mul_comm]; exact Nat.div_add_mod (b + 2) N
  have hm1lt : b % N < N := Nat.mod_lt b (by omega)
  have hm2lt : (b + 2) % N < N := Nat.mod_lt (b + 2) (by omega)
  have hkle : b / N ≤ (b + 2) / N := Nat.div_le_div_right (by omega)
  rcases Nat.eq_or_lt_of_le hkle with heq | hklt
  · rw [heq] at hbm1
    have hm2gt : (b + 2) % N = b % N + 2 := by omega
    have hm1 : b % N < N - 1 := by omega
    have hm2ne : (b + 2) % N ≠ 0 := by omega
    simp only [hm1, hm2ne, ↓reduceIte, heq]; omega
  · have hmul : (b / N + 1) * Lprod0 N ≤ (b + 2) / N * Lprod0 N := Nat.mul_le_mul_right _ hklt
    rw [Nat.add_mul, one_mul] at hmul
    unfold Lprod0 at hmul ⊢
    split_ifs <;> first
    | omega
    | (have : (b % N + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 (by omega)
       rw [Nat.add_mul, one_mul] at this; omega)

-- Canonical `tProd0` milestones for outer tile `k < T`
private theorem tProd0_bar8_to_QFull {T N k : Nat} (hk : k < T) :
    let iW := 2 + k * Lprod0 N + 7
    let iC := 2 + k * Lprod0 N + 8
    (fwd2DModel T N).waitObj? (tProd0 T N, iW) = some oBar8 ∧
    (fwd2DPlan T N).num (tProd0 T N, iW) = (k : ℤ) ∧
    (fwd2DModel T N).contribObj? (tProd0 T N, iC) = some oQFull ∧
    (fwd2DPlan T N).num (tProd0 T N, iC) = (k : ℤ) ∧
    (fwd2DModel T N).Before (fwd2DPlan T N) (tProd0 T N, iW) (tProd0 T N, iC) := by
  have hW : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 7]? =
      some (.waitRound oBar8, (k : ℤ), R (k * N) + 80) := by
    rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
  have hC : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 8]? =
      some (SyncAct.contrib oQFull 1, (k : ℤ), R (k * N) + 90) := by
    rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
  have ⟨hw, hnw, _⟩ := waitR_of_getElem? hW
  have ⟨hc, hnc, hlt⟩ := contrib_of_getElem? hC
  exact ⟨hw, hnw, hc, hnc, before_of_prog_lt (by omega) hlt⟩

-- Canonical `tProd0` issue-side milestones for step `b < T * N`:
-- `oVEmpty` (off 0) -> `oVFull` (off 1) -> `oCopy V` (off 2) -> `oKEmpty` (off 3) -> `oKFull` (off 4) -> `oCopy K` (off 5)
def prod0IssueBase (N b : Nat) : Nat :=
  if b % N = 0 then 2 + (b / N) * Lprod0 N
  else 2 + (b / N) * Lprod0 N + (11 + (b % N - 1) * 12)

def prod0ProcBase (N b : Nat) : Nat :=
  if b % N < N - 1 then 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6)
  else 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12)

theorem prod0IssueBase_lt_procBase {N b : Nat} (hN : 1 ≤ N) :
    prod0IssueBase N b + 5 < prod0ProcBase N b := by
  unfold prod0IssueBase prod0ProcBase
  have hm : b % N < N := Nat.mod_lt b (by omega)
  split_ifs with h1 h2 h2
  · omega
  · omega
  · omega
  · have : (b % N - 1 + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 (by omega)
    rw [Nat.add_mul, one_mul] at this; omega

theorem prod0ProcBase_lt_issueBase2 {N b : Nat} (hN : 1 ≤ N) :
    prod0ProcBase N b + 5 < prod0IssueBase N (b + 2) := by
  have h := prod0_step_idx_lt_next2 (N := N) (b := b) hN
  dsimp only at h
  unfold prod0ProcBase prod0IssueBase
  by_cases h1 : b % N < N - 1 <;> by_cases h2 : (b + 2) % N = 0 <;> simp only [h1, h2, ↓reduceIte] at h ⊢ <;> omega

theorem tProd0_issue_at {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    let base := prod0IssueBase N b
    (fwd2DModel T N).contribObj? (tProd0 T N, base + 1) = some (oVFull (b % 2)) ∧
    (fwd2DPlan T N).num (tProd0 T N, base + 1) = (b / 2 : Nat) ∧
    (fwd2DModel T N).waitObj? (tProd0 T N, base + 3) = some (oKEmpty (b % 2)) ∧
    (fwd2DPlan T N).num (tProd0 T N, base + 3) = (b / 2 : Nat) - 1 ∧
    (fwd2DModel T N).contribObj? (tProd0 T N, base + 4) = some (oKFull (b % 2)) ∧
    (fwd2DPlan T N).num (tProd0 T N, base + 4) = (b / 2 : Nat) ∧
    base + 4 < ((fwd2DModel T N).prog (tProd0 T N)).length := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  unfold prod0IssueBase
  by_cases hm0 : b % N = 0
  · simp only [hm0, ↓reduceIte]
    have hbe : (b / N) * N = b := by omega
    have h1 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + 1]? =
        some (SyncAct.contrib (oVFull (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 20) := by
      rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]
      simp [actContrib, hbe]
    have h3 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + 3]? =
        some (actWaitP (oKEmpty (b % 2)) ((b / 2 : Nat) - 1) (R b + 40)) := by
      rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]
      simp [hbe]
    have h4 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + 4]? =
        some (SyncAct.contrib (oKFull (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 50) := by
      rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]
      simp [actContrib, hbe]
    have ⟨c1, n1, _⟩ := contrib_of_getElem? h1
    have ⟨w3, n3, _⟩ := waitP_of_getElem? h3
    have ⟨c4, n4, l4⟩ := contrib_of_getElem? h4
    exact ⟨c1, n1, w3, n3, c4, n4, l4⟩
  · simp only [hm0, ↓reduceIte]
    let m0 := b % N - 1
    have hm0' : m0 < N - 1 := by omega
    have hbe : (b / N) * N + m0 + 1 = b := by omega
    have hjlt : 11 + m0 * 12 + 4 < Lprod0 N := by
      unfold Lprod0
      have : (m0 + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm0'
      rw [Nat.add_mul, one_mul] at this; omega
    have h1 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + m0 * 12) + 1]? =
        some (SyncAct.contrib (oVFull (b % 2)) 1, ((b / 2 : Nat) : ℤ), R ((b / N) * N + m0) + 160) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + m0 * 12) + 1 = 2 + (b / N) * Lprod0 N + (11 + m0 * 12 + 1) by omega,
          prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hm0' (by omega)]
      simp [actContrib, hbe]
    have h3 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + m0 * 12) + 3]? =
        some (actWaitP (oKEmpty (b % 2)) ((b / 2 : Nat) - 1) (R ((b / N) * N + m0) + 180)) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + m0 * 12) + 3 = 2 + (b / N) * Lprod0 N + (11 + m0 * 12 + 3) by omega,
          prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hm0' (by omega)]
      simp [hbe]
    have h4 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + m0 * 12) + 4]? =
        some (SyncAct.contrib (oKFull (b % 2)) 1, ((b / 2 : Nat) : ℤ), R ((b / N) * N + m0) + 190) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + m0 * 12) + 4 = 2 + (b / N) * Lprod0 N + (11 + m0 * 12 + 4) by omega,
          prog_tProd0, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm0' (by omega)]
      simp [actContrib, hbe]
    have ⟨c1, n1, _⟩ := contrib_of_getElem? h1
    have ⟨w3, n3, _⟩ := waitP_of_getElem? h3
    have ⟨c4, n4, l4⟩ := contrib_of_getElem? h4
    exact ⟨c1, n1, w3, n3, c4, n4, l4⟩

theorem tProd0_proc_at {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    let base := prod0ProcBase N b
    (fwd2DModel T N).waitObj? (tProd0 T N, base) = some (oVFull (b % 2)) ∧
    (fwd2DPlan T N).num (tProd0 T N, base) = (b / 2 : Nat) ∧
    (fwd2DModel T N).waitObj? (tProd0 T N, base + 1) = some (oVtEmpty (b % 2)) ∧
    (fwd2DPlan T N).num (tProd0 T N, base + 1) = (b / 2 : Nat) - 1 ∧
    (fwd2DModel T N).contribObj? (tProd0 T N, base + 2) = some (oVtFull (b % 2)) ∧
    (fwd2DPlan T N).num (tProd0 T N, base + 2) = (b / 2 : Nat) ∧
    (fwd2DModel T N).waitObj? (tProd0 T N, base + 4) = some oBar2 ∧
    (fwd2DPlan T N).num (tProd0 T N, base + 4) = (b : ℤ) ∧
    (fwd2DModel T N).contribObj? (tProd0 T N, base + 5) = some (oVEmpty (b % 2)) ∧
    (fwd2DPlan T N).num (tProd0 T N, base + 5) = (b / 2 : Nat) ∧
    base + 5 < ((fwd2DModel T N).prog (tProd0 T N)).length := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  unfold prod0ProcBase
  by_cases hmlt : b % N < N - 1
  · simp only [hmlt, ↓reduceIte]
    have hjlt : 11 + (b % N) * 12 + 11 < Lprod0 N := by
      unfold Lprod0
      have : (b % N + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hmlt
      rw [Nat.add_mul] at this; omega
    have h0 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6)]? =
        some (actWaitP (oVFull (b % 2)) (b / 2 : Nat) (R b + 300)) := by
      rw [prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hmlt (by omega)]; simp [hbm]
    have h1 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 1]? =
        some (actWaitP (oVtEmpty (b % 2)) ((b / 2 : Nat) - 1) (R b + 320)) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 1 = 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 7) by omega,
          prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hmlt (by omega)]; simp [hbm]
    have h2 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 2]? =
        some (SyncAct.contrib (oVtFull (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 450) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 2 = 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 8) by omega,
          prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hmlt (by omega)]; simp [actContrib, hbm]
    have h4 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 4]? =
        some (.waitRound oBar2, (b : ℤ), R b + 470) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 4 = 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 10) by omega,
          prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hmlt (by omega)]; simp [hbm]
    have h5 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 5]? =
        some (SyncAct.contrib (oVEmpty (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 490) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 6) + 5 = 2 + (b / N) * Lprod0 N + (11 + (b % N) * 12 + 11) by omega,
          prog_tProd0, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hmlt (by omega)]; simp [actContrib, hbm]
    have ⟨w0, n0, _⟩ := waitP_of_getElem? h0
    have ⟨w1, n1, _⟩ := waitP_of_getElem? h1
    have ⟨c2, n2, _⟩ := contrib_of_getElem? h2
    have ⟨w4, n4, _⟩ := waitR_of_getElem? h4
    have ⟨c5, n5, l5⟩ := contrib_of_getElem? h5
    exact ⟨w0, n0, w1, n1, c2, n2, w4, n4, c5, n5, l5⟩
  · simp only [hmlt, ↓reduceIte]
    have hbe : (b / N) * N + (N - 1) = b := by omega
    have hjlt : 11 + (N - 1) * 12 + 5 < Lprod0 N := by unfold Lprod0; omega
    have h0 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12)]? =
        some (actWaitP (oVFull (b % 2)) (b / 2 : Nat) (R b + 300)) := by
      rw [prog_tProd0, prod0Prog_get_tile hk (by omega), show 11 + (N - 1) * 12 = 11 + (N - 1) * 12 + 0 by omega,
          prod0Tile_get_tail]; simp [hbe]
    have h1 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) + 1]? =
        some (actWaitP (oVtEmpty (b % 2)) ((b / 2 : Nat) - 1) (R b + 320)) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) + 1 = 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12 + 1) by omega,
          prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_tail]; simp [hbe]
    have h2 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) + 2]? =
        some (SyncAct.contrib (oVtFull (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 450) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) + 2 = 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12 + 2) by omega,
          prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_tail]; simp [actContrib, hbe]
    have h4 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) + 4]? =
        some (.waitRound oBar2, (b : ℤ), R b + 470) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) + 4 = 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12 + 4) by omega,
          prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_tail]; simp [hbe]
    have h5 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) + 5]? =
        some (SyncAct.contrib (oVEmpty (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 490) := by
      rw [show 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) + 5 = 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12 + 5) by omega,
          prog_tProd0, prod0Prog_get_tile hk hjlt, prod0Tile_get_tail]; simp [actContrib, hbe]
    have ⟨w0, n0, _⟩ := waitP_of_getElem? h0
    have ⟨w1, n1, _⟩ := waitP_of_getElem? h1
    have ⟨c2, n2, _⟩ := contrib_of_getElem? h2
    have ⟨w4, n4, _⟩ := waitR_of_getElem? h4
    have ⟨c5, n5, l5⟩ := contrib_of_getElem? h5
    exact ⟨w0, n0, w1, n1, c2, n2, w4, n4, c5, n5, l5⟩

-- Canonical `tWg1L` milestones for step `b < T * N`
theorem tWg1L_K_step {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ iK iWg iKE, iK < iWg ∧ iWg < iKE ∧ iKE < ((fwd2DModel T N).prog (tWg1L T N)).length ∧
      (fwd2DModel T N).waitObj? (tWg1L T N, iK) = some (oKFull (b % 2)) ∧
      (fwd2DPlan T N).num (tWg1L T N, iK) = (b / 2 : Nat) ∧
      (fwd2DModel T N).waitObj? (tWg1L T N, iWg) = some (oWg 1 (if b % N = 0 then 2 * b else 2 * (b - 1) + 1)) ∧
      (fwd2DPlan T N).num (tWg1L T N, iWg) = 0 ∧
      (fwd2DModel T N).contribObj? (tWg1L T N, iKE) = some (oKEmpty (b % 2)) ∧
      (fwd2DPlan T N).num (tWg1L T N, iKE) = (b / 2 : Nat) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hm0 : b % N = 0
  · have hbe : (b / N) * N = b := by omega
    have hK : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + 1]? =
        some (actWaitP (oKFull (b % 2)) (b / 2 : Nat) (R b + 520)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk (by unfold Lwg1; simp; omega), wg1Tile_get_head (by simp)]; simp [hbe]
    have hWg : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + 3]? =
        some (actWaitP (oWg 1 (2 * b)) 0 (R b + 545)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk (by unfold Lwg1; simp; omega), wg1Tile_get_head (by simp)]; simp [hbe]
    have hKE : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + 4]? =
        some (SyncAct.contrib (oKEmpty (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 570) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk (by unfold Lwg1; simp; omega), wg1Tile_get_head (by simp)]; simp [actContrib, hbe]
    have ⟨wK, nK, _⟩ := waitP_of_getElem? hK
    have ⟨wWg, nWg, _⟩ := waitP_of_getElem? hWg
    have ⟨cKE, nKE, lKE⟩ := contrib_of_getElem? hKE
    exact ⟨_, _, _, by omega, by omega, lKE, wK, nK, by simp [hm0, wWg], nWg, cKE, nKE⟩
  · let m0 := b % N - 1
    have hm0' : m0 < N - 1 := by omega
    have hbe : (b / N) * N + m0 + 1 = b := by omega
    have hbm1 : (b / N) * N + m0 = b - 1 := by omega
    have hjlt : 5 + m0 * 11 + 8 < Lwg1 true N := by
      unfold Lwg1; simp only [ite_true]
      have : (m0 + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm0'
      rw [Nat.add_mul, one_mul] at this; omega
    have hK : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + m0 * 11 + 0)]? =
        some (actWaitP (oKFull (b % 2)) (b / 2 : Nat) (R (b - 1) + 610)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk (by omega)]
      have h := wg1Tile_get_inner (isL := true) (N := N) (k := b / N) (m := m0) (j := 0) hm0' (by omega)
      simp only [ite_true] at h; rw [h]; simp [hbe, hbm1, show b - 1 + 1 = b by omega]
    have hWg : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + m0 * 11 + 7)]? =
        some (actWaitP (oWg 1 (2 * (b - 1) + 1)) 0 (R (b - 1) + 730)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk (by omega)]
      have h := wg1Tile_get_inner (isL := true) (N := N) (k := b / N) (m := m0) (j := 7) hm0' (by omega)
      simp only [ite_true] at h; rw [h]; simp [hbm1]
    have hKE : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + m0 * 11 + 8)]? =
        some (SyncAct.contrib (oKEmpty (b % 2)) 1, ((b / 2 : Nat) : ℤ), R (b - 1) + 740) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk hjlt]
      have h := wg1Tile_get_inner (isL := true) (N := N) (k := b / N) (m := m0) (j := 8) hm0' (by omega)
      simp only [ite_true] at h; rw [h]; simp [actContrib, hbe, hbm1, show b - 1 + 1 = b by omega]
    have ⟨wK, nK, _⟩ := waitP_of_getElem? hK
    have ⟨wWg, nWg, _⟩ := waitP_of_getElem? hWg
    have ⟨cKE, nKE, lKE⟩ := contrib_of_getElem? hKE
    exact ⟨_, _, _, by omega, by omega, lKE, wK, nK, by simp [hm0, wWg], nWg, cKE, nKE⟩

theorem tWg1L_Vt_step {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ iVt iVtE, iVt < iVtE ∧ iVtE < ((fwd2DModel T N).prog (tWg1L T N)).length ∧
      (fwd2DModel T N).waitObj? (tWg1L T N, iVt) = some (oVtFull (b % 2)) ∧
      (fwd2DPlan T N).num (tWg1L T N, iVt) = (b / 2 : Nat) ∧
      (fwd2DModel T N).contribObj? (tWg1L T N, iVtE) = some (oVtEmpty (b % 2)) ∧
      (fwd2DPlan T N).num (tWg1L T N, iVtE) = (b / 2 : Nat) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  by_cases hmlt : b % N < N - 1
  · have hjlt : 5 + (b % N) * 11 + 10 < Lwg1 true N := by
      unfold Lwg1; simp only [ite_true]
      have : (b % N + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hmlt
      rw [Nat.add_mul, one_mul] at this; omega
    have hV : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + (b % N) * 11 + 4)]? =
        some (actWaitP (oVtFull (b % 2)) (b / 2 : Nat) (R b + 670)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk (by omega)]
      have h := wg1Tile_get_inner (isL := true) (N := N) (k := b / N) (m := b % N) (j := 4) hmlt (by omega)
      simp only [ite_true] at h; rw [h]; simp [hbm]
    have hVE : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + (b % N) * 11 + 10)]? =
        some (SyncAct.contrib (oVtEmpty (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 760) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk hjlt]
      have h := wg1Tile_get_inner (isL := true) (N := N) (k := b / N) (m := b % N) (j := 10) hmlt (by simp)
      simp only [ite_true] at h; rw [h]; simp [actContrib, hbm]
    have ⟨wV, nV, _⟩ := waitP_of_getElem? hV
    have ⟨cVE, nVE, lVE⟩ := contrib_of_getElem? hVE
    exact ⟨_, _, by omega, lVE, wV, nV, cVE, nVE⟩
  · have hbe : (b / N) * N + (N - 1) = b := by omega
    have hjlt : 5 + (N - 1) * 11 + 4 < Lwg1 true N := by unfold Lwg1; simp; omega
    have hV : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + (N - 1) * 11 + 1)]? =
        some (actWaitP (oVtFull (b % 2)) (b / 2 : Nat) (R b + 620)) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk (by omega)]
      have h := wg1Tile_get_tail (isL := true) (N := N) (k := b / N) (j := 1)
      simp only [ite_true] at h; rw [h]; simp [hbe]
    have hVE : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + (b / N) * Lwg1 true N + (5 + (N - 1) * 11 + 4)]? =
        some (SyncAct.contrib (oVtEmpty (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 720) := by
      rw [prog_tWg1L, wg1Prog_get_tile hk hjlt]
      have h := wg1Tile_get_tail (isL := true) (N := N) (k := b / N) (j := 4)
      simp only [ite_true] at h; rw [h]; simp [actContrib, hbe]
    have ⟨wV, nV, _⟩ := waitP_of_getElem? hV
    have ⟨cVE, nVE, lVE⟩ := contrib_of_getElem? hVE
    exact ⟨_, _, by omega, lVE, wV, nV, cVE, nVE⟩

theorem tWg2L_head_K {T N k : Nat} (hk : k < T) :
    let iK := 3 + k * Lwg2 true false false N + 1
    let iWg := 3 + k * Lwg2 true false false N + 3
    let iKE := 3 + k * Lwg2 true false false N + 4
    iK < iWg ∧ iWg < iKE ∧ iKE < ((fwd2DModel T N).prog (tWg2L T N)).length ∧
    (fwd2DModel T N).waitObj? (tWg2L T N, iK) = some (oKFull (k * N % 2)) ∧
    (fwd2DPlan T N).num (tWg2L T N, iK) = (k * N / 2 : Nat) ∧
    (fwd2DModel T N).waitObj? (tWg2L T N, iWg) = some (oWg 2 (2 * (k * N))) ∧
    (fwd2DPlan T N).num (tWg2L T N, iWg) = 0 ∧
    (fwd2DModel T N).contribObj? (tWg2L T N, iKE) = some (oKEmpty (k * N % 2)) ∧
    (fwd2DPlan T N).num (tWg2L T N, iKE) = (k * N / 2 : Nat) := by
  have hjlt : 4 < Lwg2 true false false N := by unfold Lwg2; simp; omega
  have hK : ((allThreadsR T N)[(tWg2L T N).1]'(tWg2L T N).2)[3 + k * Lwg2 true false false N + 1]? =
      some (actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)) := by
    rw [prog_tWg2L, wg2Prog_get_tile hk (by omega), wg2Tile_get_head (by simp)]; rfl
  have hWg : ((allThreadsR T N)[(tWg2L T N).1]'(tWg2L T N).2)[3 + k * Lwg2 true false false N + 3]? =
      some (actWaitP (oWg 2 (2 * (k * N))) 0 (R (k * N) + 545)) := by
    rw [prog_tWg2L, wg2Prog_get_tile hk (by omega), wg2Tile_get_head (by simp)]; rfl
  have hKE : ((allThreadsR T N)[(tWg2L T N).1]'(tWg2L T N).2)[3 + k * Lwg2 true false false N + 4]? =
      some (SyncAct.contrib (oKEmpty (k * N % 2)) 1, ((k * N / 2 : Nat) : ℤ), R (k * N) + 570) := by
    rw [prog_tWg2L, wg2Prog_get_tile hk hjlt, wg2Tile_get_head (by simp)]; rfl
  have ⟨wK, nK, _⟩ := waitP_of_getElem? hK
  have ⟨wWg, nWg, _⟩ := waitP_of_getElem? hWg
  have ⟨cKE, nKE, lKE⟩ := contrib_of_getElem? hKE
  exact ⟨by omega, by omega, lKE, wK, nK, wWg, nWg, cKE, nKE⟩

theorem tWg2S_tail_barO {T N k : Nat} (hk : k < T) :
    let base := 3 + k * Lwg2 false true true N + (4 + (N - 1) * 8)
    let bL := k * N + (N - 1)
    (fwd2DModel T N).waitObj? (tWg2S T N, base + 1) = some (oVtFull (bL % 2)) ∧
    (fwd2DPlan T N).num (tWg2S T N, base + 1) = (bL / 2 : Nat) ∧
    (fwd2DModel T N).waitObj? (tWg2S T N, base + 9) = some oBar1 ∧
    (fwd2DPlan T N).num (tWg2S T N, base + 9) = ((2 * k + 1 : Nat) : ℤ) ∧
    (fwd2DModel T N).contribObj? (tWg2S T N, base + 10) = some oBarO ∧
    (fwd2DPlan T N).num (tWg2S T N, base + 10) = (k : ℤ) ∧
    base + 10 < ((fwd2DModel T N).prog (tWg2S T N)).length := by
  have hjlt : 4 + (N - 1) * 8 + 10 < Lwg2 false true true N := by unfold Lwg2; simp; omega
  have hVt : ((allThreadsR T N)[(tWg2S T N).1]'(tWg2S T N).2)[3 + k * Lwg2 false true true N + (4 + (N - 1) * 8) + 1]? =
      some (actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)) := by
    rw [show 3 + k * Lwg2 false true true N + (4 + (N - 1) * 8) + 1 = 3 + k * Lwg2 false true true N + (4 + (N - 1) * 8 + 1) by omega,
        prog_tWg2S, wg2Prog_get_tile hk (by omega)]
    have h := wg2Tile_get_tail (isL := false) (isLW := true) (isTMA := true) (N := N) (k := k) (j := 1)
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at h; rw [h]; rfl
  have hB1 : ((allThreadsR T N)[(tWg2S T N).1]'(tWg2S T N).2)[3 + k * Lwg2 false true true N + (4 + (N - 1) * 8) + 9]? =
      some (.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 810) := by
    rw [show 3 + k * Lwg2 false true true N + (4 + (N - 1) * 8) + 9 = 3 + k * Lwg2 false true true N + (4 + (N - 1) * 8 + 9) by omega,
        prog_tWg2S, wg2Prog_get_tile hk (by omega)]
    have h := wg2Tile_get_tail (isL := false) (isLW := true) (isTMA := true) (N := N) (k := k) (j := 9)
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at h; rw [h]; rfl
  have hBO : ((allThreadsR T N)[(tWg2S T N).1]'(tWg2S T N).2)[3 + k * Lwg2 false true true N + (4 + (N - 1) * 8) + 10]? =
      some (SyncAct.contrib oBarO 1, (k : ℤ), R (k * N + (N - 1)) + 830) := by
    rw [show 3 + k * Lwg2 false true true N + (4 + (N - 1) * 8) + 10 = 3 + k * Lwg2 false true true N + (4 + (N - 1) * 8 + 10) by omega,
        prog_tWg2S, wg2Prog_get_tile hk hjlt]
    have h := wg2Tile_get_tail (isL := false) (isLW := true) (isTMA := true) (N := N) (k := k) (j := 10)
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at h; rw [h]; rfl
  have ⟨wVt, nVt, _⟩ := waitP_of_getElem? hVt
  have ⟨wB1, nB1, _⟩ := waitR_of_getElem? hB1
  have ⟨cBO, nBO, lBO⟩ := contrib_of_getElem? hBO
  exact ⟨wVt, nVt, wB1, nB1, cBO, nBO, lBO⟩

-- Helper: `fwd2DPhases` exact values for static & stage objects (for `NoLapping` bounds)
private theorem phases_oBar0 (T N : Nat) : (fwd2DPlan T N).phases oBar0 = 1 := by
  simp [fwd2DPlan, fwd2DPhases, oBar0]
private theorem phases_oBar1 (T N : Nat) : (fwd2DPlan T N).phases oBar1 = 2 * T := by
  simp [fwd2DPlan, fwd2DPhases, oBar1, oBar0]
private theorem phases_oBar2 (T N : Nat) : (fwd2DPlan T N).phases oBar2 = T * N := by
  simp [fwd2DPlan, fwd2DPhases, oBar2, oBar1, oBar0]
private theorem phases_oBar8 (T N : Nat) : (fwd2DPlan T N).phases oBar8 = T := by
  simp [fwd2DPlan, fwd2DPhases, oBar8, oBar2, oBar1, oBar0]
private theorem phases_oBar9 (T N : Nat) : (fwd2DPlan T N).phases oBar9 = T * (N - 1) := by
  simp [fwd2DPlan, fwd2DPhases, oBar9, oBar8, oBar2, oBar1, oBar0]
private theorem phases_oBar10 (T N : Nat) : (fwd2DPlan T N).phases oBar10 = T * (N - 1) := by
  simp [fwd2DPlan, fwd2DPhases, oBar10, oBar9, oBar8, oBar2, oBar1, oBar0]
private theorem phases_oQFull (T N : Nat) : (fwd2DPlan T N).phases oQFull = T := by
  simp [fwd2DPlan, fwd2DPhases, oQFull, oBar10, oBar9, oBar8, oBar2, oBar1, oBar0]
private theorem phases_oBarO (T N : Nat) : (fwd2DPlan T N).phases oBarO = T := by
  simp [fwd2DPlan, fwd2DPhases, oBarO, oQFull, oBar10, oBar9, oBar8, oBar2, oBar1, oBar0]
private theorem phases_oStage {T N s : Nat} (hs : s < 2) :
    (fwd2DPlan T N).phases (oVFull s) = stagePhases (T * N) s ∧
    (fwd2DPlan T N).phases (oVEmpty s) = stagePhases (T * N) s ∧
    (fwd2DPlan T N).phases (oKFull s) = stagePhases (T * N) s ∧
    (fwd2DPlan T N).phases (oKEmpty s) = stagePhases (T * N) s ∧
    (fwd2DPlan T N).phases (oVtFull s) = stagePhases (T * N) s ∧
    (fwd2DPlan T N).phases (oVtEmpty s) = stagePhases (T * N) s := by
  have : s = 0 ∨ s = 1 := by omega
  rcases this with rfl | rfl <;>
    simp [fwd2DPlan, fwd2DPhases, oVFull, oVEmpty, oKFull, oKEmpty, oVtFull, oVtEmpty,
      oBarO, oQFull, oBar10, oBar9, oBar8, oBar2, oBar1, oBar0]
private theorem phases_oCopy_le1 (T N slot : Nat) : (fwd2DPlan T N).phases (oCopy slot) ≤ 1 := by
  simp only [fwd2DPlan, fwd2DPhases]
  have hne : ∀ a, a % 5 ≠ 2 → (oCopy slot == a) = false := fun a ha => by
    rw [beq_eq_false_iff_ne]; intro h; unfold oCopy at h; omega
  simp only [hne oBar0 (by decide), hne oBar1 (by decide), hne oBar2 (by decide), hne oBar8 (by decide),
    hne oBar9 (by decide), hne oBar10 (by decide), hne oQFull (by decide), hne oBarO (by decide),
    hne (oKFull 0) (by decide), hne (oKFull 1) (by decide), hne (oKEmpty 0) (by decide), hne (oKEmpty 1) (by decide),
    hne (oVtFull 0) (by decide), hne (oVtFull 1) (by decide), hne (oVtEmpty 0) (by decide), hne (oVtEmpty 1) (by decide),
    hne (oVFull 0) (by decide), hne (oVFull 1) (by decide), hne (oVEmpty 0) (by decide), hne (oVEmpty 1) (by decide),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show oCopy slot % 5 = 2 by unfold oCopy; omega, beq_self_eq_true, ↓reduceIte]
  split_ifs <;> omega
private theorem phases_oWg_le1 (T N w idx : Nat) : (fwd2DPlan T N).phases (oWg w idx) ≤ 1 := by
  simp only [fwd2DPlan, fwd2DPhases]
  have hne : ∀ a, a % 5 ≠ 3 → (oWg w idx == a) = false := fun a ha => by
    rw [beq_eq_false_iff_ne]; intro h; unfold oWg at h; omega
  simp only [hne oBar0 (by decide), hne oBar1 (by decide), hne oBar2 (by decide), hne oBar8 (by decide),
    hne oBar9 (by decide), hne oBar10 (by decide), hne oQFull (by decide), hne oBarO (by decide),
    hne (oKFull 0) (by decide), hne (oKFull 1) (by decide), hne (oKEmpty 0) (by decide), hne (oKEmpty 1) (by decide),
    hne (oVtFull 0) (by decide), hne (oVtFull 1) (by decide), hne (oVtEmpty 0) (by decide), hne (oVtEmpty 1) (by decide),
    hne (oVFull 0) (by decide), hne (oVFull 1) (by decide), hne (oVEmpty 0) (by decide), hne (oVEmpty 1) (by decide),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show oWg w idx % 5 = 3 by unfold oWg; omega, show (3 == 2) = false by decide, beq_self_eq_true, ↓reduceIte]
  split_ifs <;> omega

private theorem b_add_2_lt_of_stage {B b : Nat}
    (h : ((b / 2 : Nat) : ℤ) + 1 < (stagePhases B (b % 2) : ℤ)) : b + 2 < B := by
  unfold stagePhases at h; omega

-- Shared 1-hop / 2-hop NoLapping building blocks
private theorem nl_via_bar2_to_VFull {T N b : Nat} {t : Fin (allThreadsR T N).size} {iW iB2 : Nat}
    (hN : 1 ≤ N) (hb2 : b + 2 < T * N) (hlt : iW < iB2)
    (hB2 : ((allThreadsR T N)[t.1]'t.2)[iB2]? = some (SyncAct.contrib oBar2 1, (b : ℤ), R b + 460)) :
    ∃ y, (fwd2DModel T N).contribObj? y = some (oVFull (b % 2)) ∧
      (fwd2DPlan T N).num y = ((b / 2 : Nat) : ℤ) + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, iW) y := by
  have ⟨cB2, nB2, lB2⟩ := contrib_of_getElem? hB2
  have ⟨_, _, _, _, _, _, wB2, nWB2, _, _, _⟩ := tProd0_proc_at (T := T) (N := N) hN (by omega : b < T * N)
  have ⟨cVF, nVF, _, _, _, _, lIss⟩ := tProd0_issue_at (T := T) (N := N) hN hb2
  have hltP : prod0ProcBase N b + 4 < prod0IssueBase N (b + 2) + 1 := by
    have := prod0ProcBase_lt_issueBase2 (N := N) (b := b) hN; omega
  have hmod : (b + 2) % 2 = b % 2 := by omega
  have hdiv : (((b + 2) / 2 : Nat) : ℤ) = (b / 2 : Nat) + 1 := by omega
  refine ⟨(tProd0 T N, prod0IssueBase N (b + 2) + 1), by rw [cVF, hmod], by rw [nVF, hdiv],
    before_trans (before_of_prog_lt hlt lB2)
      (before_trans (before_of_phase cB2 wB2 (by rw [nB2, nWB2]))
        (before_of_prog_lt hltP (by omega)))⟩

private theorem nl_via_VtFull_to_VtEmpty {T N b : Nat} {t : Fin (allThreadsR T N).size} {iW iVtF : Nat}
    (hN : 1 ≤ N) (hb : b < T * N) (hlt : iW < iVtF)
    (hVtF : ((allThreadsR T N)[t.1]'t.2)[iVtF]? = some (SyncAct.contrib (oVtFull (b % 2)) 1, ((b / 2 : Nat) : ℤ), R b + 450)) :
    ∃ y, (fwd2DModel T N).contribObj? y = some (oVtEmpty (b % 2)) ∧
      (fwd2DPlan T N).num y = ((b / 2 : Nat) : ℤ) ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, iW) y := by
  have ⟨cVF, nVF, lVF⟩ := contrib_of_getElem? hVtF
  obtain ⟨iV, iVE, hVlt, lVE, wV, nV, cVE, nVE⟩ := tWg1L_Vt_step (T := T) (N := N) hN hb
  exact ⟨(tWg1L T N, iVE), cVE, nVE,
    before_trans (before_of_prog_lt hlt lVF)
      (before_trans (before_of_phase cVF wV (by rw [nVF, nV]))
        (before_of_prog_lt hVlt lVE))⟩

private theorem nl_via_VtEmpty_to_VtFull {T N b : Nat} {t : Fin (allThreadsR T N).size} {iW iVtE rk : Nat}
    (hN : 1 ≤ N) (hb2 : b + 2 < T * N) (hlt : iW < iVtE)
    (hVtE : ((allThreadsR T N)[t.1]'t.2)[iVtE]? = some (SyncAct.contrib (oVtEmpty (b % 2)) 1, ((b / 2 : Nat) : ℤ), rk)) :
    ∃ y, (fwd2DModel T N).contribObj? y = some (oVtFull (b % 2)) ∧
      (fwd2DPlan T N).num y = ((b / 2 : Nat) : ℤ) + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, iW) y := by
  have ⟨cVE, nVE, lVE⟩ := contrib_of_getElem? hVtE
  have ⟨_, _, wVE, nWVE, cVF, nVF, _, _, _, _, lP⟩ := tProd0_proc_at (T := T) (N := N) hN hb2
  have hmod : (b + 2) % 2 = b % 2 := by omega
  have hdiv1 : (((b + 2) / 2 : Nat) : ℤ) - 1 = (b / 2 : Nat) := by omega
  have hdiv2 : (((b + 2) / 2 : Nat) : ℤ) = (b / 2 : Nat) + 1 := by omega
  refine ⟨(tProd0 T N, prod0ProcBase N (b + 2) + 2), by rw [cVF, hmod], by rw [nVF, hdiv2],
    before_trans (before_of_prog_lt hlt lVE)
      (before_trans (before_of_phase cVE (by rw [wVE, hmod]) (by rw [nVE, nWVE, hdiv1]))
        (before_of_prog_lt (by omega) (by omega)))⟩

private theorem nl_via_barO {T N k : Nat} {t : Fin (allThreadsR T N).size} {iW iVtF : Nat}
    (hk : k < T) (hlt : iW < iVtF)
    (hVtF : ((allThreadsR T N)[t.1]'t.2)[iVtF]? =
      some (SyncAct.contrib (oVtFull ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 450)) :
    ∃ y, (fwd2DModel T N).contribObj? y = some oBarO ∧
      (fwd2DPlan T N).num y = (k : ℤ) ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, iW) y := by
  have ⟨cVF, nVF, lVF⟩ := contrib_of_getElem? hVtF
  have ⟨wVt, nVt, _, _, cBO, nBO, lBO⟩ := tWg2S_tail_barO (T := T) (N := N) hk
  exact ⟨_, cBO, nBO,
    before_trans (before_of_prog_lt hlt lVF)
      (before_trans (before_of_phase cVF wVt (by rw [nVF, nVt]))
        (before_of_prog_lt (by omega) lBO))⟩

private theorem nl_via_QFull {T N k : Nat} {t : Fin (allThreadsR T N).size} {iW iB8 : Nat}
    (hk1 : k + 1 < T) (hlt : iW < iB8)
    (hB8 : ((allThreadsR T N)[t.1]'t.2)[iB8]? = some (SyncAct.contrib oBar8 1, ((k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 600)) :
    ∃ y, (fwd2DModel T N).contribObj? y = some oQFull ∧
      (fwd2DPlan T N).num y = (k : ℤ) + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, iW) y := by
  have ⟨cB8, nB8, lB8⟩ := contrib_of_getElem? hB8
  have ⟨wB8, nWB8, cQ, nQ, hBef⟩ := tProd0_bar8_to_QFull (T := T) (N := N) hk1
  exact ⟨_, cQ, by rw [nQ]; omega,
    before_trans (before_of_prog_lt hlt lB8)
      (before_trans (before_of_phase cB8 wB8 (by rw [nB8, nWB8])) hBef)⟩

private theorem nl_via_KFull_wg1 {T N b : Nat} {t : Fin (allThreadsR T N).size} {iW iWg rk : Nat}
    (hN : 1 ≤ N) (hb2 : b + 2 < T * N) (hlt : iW < iWg)
    (hWg : ((allThreadsR T N)[t.1]'t.2)[iWg]? =
      some (SyncAct.contrib (oWg 1 (if b % N = 0 then 2 * b else 2 * (b - 1) + 1)) 1, 0, rk)) :
    ∃ y, (fwd2DModel T N).contribObj? y = some (oKFull (b % 2)) ∧
      (fwd2DPlan T N).num y = ((b / 2 : Nat) : ℤ) + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, iW) y := by
  have ⟨cWg, nWg, lWg⟩ := contrib_of_getElem? hWg
  obtain ⟨_, iWg1, iKE1, _, hWg1lt, lKE1, _, _, wWg1, nWWg1, cKE1, nKE1⟩ :=
    tWg1L_K_step (T := T) (N := N) hN (by omega : b < T * N)
  have ⟨_, _, wKE2, nWKE2, cKF2, nKF2, lIss2⟩ := tProd0_issue_at (T := T) (N := N) hN hb2
  have hmod : (b + 2) % 2 = b % 2 := by omega
  have hdiv1 : (((b + 2) / 2 : Nat) : ℤ) - 1 = (b / 2 : Nat) := by omega
  have hdiv2 : (((b + 2) / 2 : Nat) : ℤ) = (b / 2 : Nat) + 1 := by omega
  refine ⟨(tProd0 T N, prod0IssueBase N (b + 2) + 4), by rw [cKF2, hmod], by rw [nKF2, hdiv2],
    before_trans (before_of_prog_lt hlt lWg)
      (before_trans (before_of_phase cWg wWg1 (by rw [nWg, nWWg1]))
        (before_trans (before_of_prog_lt hWg1lt lKE1)
          (before_trans (before_of_phase cKE1 (by rw [wKE2, hmod]) (by rw [nKE1, nWKE2, hdiv1]))
            (before_of_prog_lt (by omega) lIss2))))⟩

private theorem nl_via_KFull_wg2 {T N k : Nat} {t : Fin (allThreadsR T N).size} {iW iWg : Nat}
    (hN : 1 ≤ N) (hb2 : k * N + 2 < T * N) (hk : k < T) (hlt : iW < iWg)
    (hWg : ((allThreadsR T N)[t.1]'t.2)[iWg]? = some (SyncAct.contrib (oWg 2 (2 * (k * N))) 1, 0, R (k * N) + 535)) :
    ∃ y, (fwd2DModel T N).contribObj? y = some (oKFull (k * N % 2)) ∧
      (fwd2DPlan T N).num y = ((k * N / 2 : Nat) : ℤ) + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, iW) y := by
  have ⟨cWg, nWg, lWg⟩ := contrib_of_getElem? hWg
  have ⟨_, hWg2lt, lKE2, _, _, wWg2, nWWg2, cKE2, nKE2⟩ := tWg2L_head_K (T := T) (N := N) hk
  have ⟨_, _, wKE2, nWKE2, cKF2, nKF2, lIss2⟩ := tProd0_issue_at (T := T) (N := N) hN hb2
  have hmod : (k * N + 2) % 2 = k * N % 2 := by omega
  have hdiv1 : (((k * N + 2) / 2 : Nat) : ℤ) - 1 = (k * N / 2 : Nat) := by omega
  have hdiv2 : (((k * N + 2) / 2 : Nat) : ℤ) = (k * N / 2 : Nat) + 1 := by omega
  refine ⟨(tProd0 T N, prod0IssueBase N (k * N + 2) + 4), by rw [cKF2, hmod], by rw [nKF2, hdiv2],
    before_trans (before_of_prog_lt hlt lWg)
      (before_trans (before_of_phase cWg wWg2 (by rw [nWg, nWWg2]))
        (before_trans (before_of_prog_lt hWg2lt lKE2)
          (before_trans (before_of_phase cKE2 (by rw [wKE2, hmod]) (by rw [nKE2, nWKE2, hdiv1]))
            (before_of_prog_lt (by omega) lIss2))))⟩

-- Helper: same-thread next contrib for NoLapping (all bar.sync + oVEmpty)
private theorem nl_same_thread {T N o a : Nat} {t : Fin (allThreadsR T N).size} {i i' : Nat} {n n' : ℤ} {rk' : Nat}
    (hget' : ((allThreadsR T N)[t.1]'t.2)[i']? = some (SyncAct.contrib o a, n', rk'))
    (hlt : i < i') (heq : n' = n + 1) :
    ∃ y, (fwd2DModel T N).contribObj? y = some o ∧
      (fwd2DPlan T N).num y = n + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, i) y := by
  have ⟨hc, hn, hl⟩ := contrib_of_getElem? hget'
  exact ⟨(t, i'), hc, by rw [hn, heq], before_of_prog_lt hlt hl⟩

-- Helper: next `oBar2` contrib at step `b + 1` in `prod0`, `prodW0`, `prodRest`
private theorem prod0_contribBar2_succ {T N k m : Nat} (hN : 1 ≤ N) (hk : k < T) (hm : m < N)
    (hnext : k * N + m + 1 < T * N) :
    ∃ i', (prod0Prog T N)[i']? = some (SyncAct.contrib oBar2 1, ((k * N + m : Nat) : ℤ) + 1, R (k * N + m + 1) + 460) ∧
      (m < N - 1 → 2 + k * Lprod0 N + (11 + m * 12 + 10) < i') ∧
      (m = N - 1 → 2 + k * Lprod0 N + (11 + (N - 1) * 12 + 4) < i') := by
  by_cases hmlt : m + 1 < N - 1
  · refine ⟨2 + k * Lprod0 N + (11 + (m + 1) * 12 + 9), ?_, by omega, by omega⟩
    have hjlt : 11 + (m + 1) * 12 + 9 < Lprod0 N := by
      unfold Lprod0; have : (m + 2) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hmlt
      rw [Nat.add_mul] at this; omega
    rw [prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hmlt (by omega)]
    simp [Nat.cast_add, Nat.add_assoc, add_assoc]
  · by_cases hm1 : m + 1 = N - 1
    · refine ⟨2 + k * Lprod0 N + (11 + (N - 1) * 12 + 3), ?_, fun _ => by omega, by omega⟩
      rw [prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]
      have : k * N + (N - 1) = k * N + m + 1 := by omega
      simp [this]
    · have hmEq : m = N - 1 := by omega
      have hk1 : k + 1 < T := by
        by_contra hc; have : T ≤ k + 1 := by omega
        have : T * N ≤ (k + 1) * N := Nat.mul_le_mul_right N this
        rw [Nat.add_mul, one_mul] at this; omega
      have hbe : (k + 1) * N = k * N + m + 1 := by rw [Nat.add_mul, one_mul]; omega
      by_cases hN2 : 2 ≤ N
      · refine ⟨2 + (k + 1) * Lprod0 N + (11 + 0 * 12 + 9), ?_, by omega, fun _ => ?_⟩
        · rw [prod0Prog_get_tile hk1 (by unfold Lprod0; omega), prod0Tile_get_inner (by omega) (by omega)]
          simp [hbe]
        · rw [Nat.add_mul, one_mul]; unfold Lprod0; omega
      · refine ⟨2 + (k + 1) * Lprod0 N + (11 + (N - 1) * 12 + 3), ?_, by omega, fun _ => ?_⟩
        · rw [prod0Prog_get_tile hk1 (by unfold Lprod0; omega), prod0Tile_get_tail]
          have : (k + 1) * N + (N - 1) = k * N + m + 1 := by omega
          simp [this]
        · rw [Nat.add_mul, one_mul]; unfold Lprod0; omega

private theorem prodW0_contribBar2_succ {T N k m : Nat} (hN : 1 ≤ N) (hk : k < T) (hm : m < N)
    (hnext : k * N + m + 1 < T * N) :
    ∃ i', (prodW0Prog T N)[i']? = some (SyncAct.contrib oBar2 1, ((k * N + m : Nat) : ℤ) + 1, R (k * N + m + 1) + 460) ∧
      (m < N - 1 → 2 + k * LprodW0 N + (3 + m * 5 + 4) < i') ∧
      (m = N - 1 → 2 + k * LprodW0 N + (3 + (N - 1) * 5 + 4) < i') := by
  by_cases hmlt : m + 1 < N - 1
  · refine ⟨2 + k * LprodW0 N + (3 + (m + 1) * 5 + 3), ?_, by omega, by omega⟩
    have hjlt : 3 + (m + 1) * 5 + 3 < LprodW0 N := by
      unfold LprodW0; have : (m + 2) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hmlt
      rw [Nat.add_mul] at this; omega
    rw [prodW0Prog_get_tile hk hjlt, prodW0Tile_get_inner hmlt (by omega)]
    simp [Nat.cast_add, Nat.add_assoc, add_assoc]
  · by_cases hm1 : m + 1 = N - 1
    · refine ⟨2 + k * LprodW0 N + (3 + (N - 1) * 5 + 3), ?_, fun _ => by omega, by omega⟩
      rw [prodW0Prog_get_tile hk (by unfold LprodW0; omega), prodW0Tile_get_tail]
      have : k * N + (N - 1) = k * N + m + 1 := by omega
      simp [this]
    · have hmEq : m = N - 1 := by omega
      have hk1 : k + 1 < T := by
        by_contra hc; have : T ≤ k + 1 := by omega
        have : T * N ≤ (k + 1) * N := Nat.mul_le_mul_right N this
        rw [Nat.add_mul, one_mul] at this; omega
      have hbe : (k + 1) * N = k * N + m + 1 := by rw [Nat.add_mul, one_mul]; omega
      by_cases hN2 : 2 ≤ N
      · refine ⟨2 + (k + 1) * LprodW0 N + (3 + 0 * 5 + 3), ?_, by omega, fun _ => ?_⟩
        · rw [prodW0Prog_get_tile hk1 (by unfold LprodW0; omega), prodW0Tile_get_inner (by omega) (by omega)]
          simp [hbe]
        · rw [Nat.add_mul, one_mul]; unfold LprodW0; omega
      · refine ⟨2 + (k + 1) * LprodW0 N + (3 + (N - 1) * 5 + 3), ?_, by omega, fun _ => ?_⟩
        · rw [prodW0Prog_get_tile hk1 (by unfold LprodW0; omega), prodW0Tile_get_tail]
          have : (k + 1) * N + (N - 1) = k * N + m + 1 := by omega
          simp [this]
        · rw [Nat.add_mul, one_mul]; unfold LprodW0; omega

private theorem prodRest_contribBar2_succ {T N k m : Nat} (hN : 1 ≤ N) (hk : k < T) (hm : m < N)
    (hnext : k * N + m + 1 < T * N) :
    ∃ i', (prodRestProg T N)[i']? = some (SyncAct.contrib oBar2 1, ((k * N + m : Nat) : ℤ) + 1, R (k * N + m + 1) + 460) ∧
      (m < N - 1 → 2 + k * LprodRest N + (1 + m * 5 + 4) < i') ∧
      (m = N - 1 → 2 + k * LprodRest N + (1 + (N - 1) * 5 + 4) < i') := by
  by_cases hmlt : m + 1 < N - 1
  · refine ⟨2 + k * LprodRest N + (1 + (m + 1) * 5 + 3), ?_, by omega, by omega⟩
    have hjlt : 1 + (m + 1) * 5 + 3 < LprodRest N := by
      unfold LprodRest; have : (m + 2) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hmlt
      rw [Nat.add_mul] at this; omega
    rw [prodRestProg_get_tile hk hjlt, prodRestTile_get_inner hmlt (by omega)]
    simp [Nat.cast_add, Nat.add_assoc, add_assoc]
  · by_cases hm1 : m + 1 = N - 1
    · refine ⟨2 + k * LprodRest N + (1 + (N - 1) * 5 + 3), ?_, fun _ => by omega, by omega⟩
      rw [prodRestProg_get_tile hk (by unfold LprodRest; omega), prodRestTile_get_tail]
      have : k * N + (N - 1) = k * N + m + 1 := by omega
      simp [this]
    · have hmEq : m = N - 1 := by omega
      have hk1 : k + 1 < T := by
        by_contra hc; have : T ≤ k + 1 := by omega
        have : T * N ≤ (k + 1) * N := Nat.mul_le_mul_right N this
        rw [Nat.add_mul, one_mul] at this; omega
      have hbe : (k + 1) * N = k * N + m + 1 := by rw [Nat.add_mul, one_mul]; omega
      by_cases hN2 : 2 ≤ N
      · refine ⟨2 + (k + 1) * LprodRest N + (1 + 0 * 5 + 3), ?_, by omega, fun _ => ?_⟩
        · rw [prodRestProg_get_tile hk1 (by unfold LprodRest; omega), prodRestTile_get_inner (by omega) (by omega)]
          simp [hbe]
        · rw [Nat.add_mul, one_mul]; unfold LprodRest; omega
      · refine ⟨2 + (k + 1) * LprodRest N + (1 + (N - 1) * 5 + 3), ?_, by omega, fun _ => ?_⟩
        · rw [prodRestProg_get_tile hk1 (by unfold LprodRest; omega), prodRestTile_get_tail]
          have : (k + 1) * N + (N - 1) = k * N + m + 1 := by omega
          simp [this]
        · rw [Nat.add_mul, one_mul]; unfold LprodRest; omega

-- Per-role NoLapping lemmas (modular -> zero heartbeat risk!)
private theorem nl_prod0 {T N o i : Nat} {t : Fin (allThreadsR T N).size} {a : SyncAct} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (ht : (allThreadsR T N)[t.1]'t.2 = prod0Prog T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (a, n, rk))
    (hwa : a = .waitParity o (parNat n) ∨ a = .waitRound o)
    (hph : n + 1 < (fwd2DPlan T N).phases o) :
    ∃ y, (fwd2DModel T N).contribObj? y = some o ∧
      (fwd2DPlan T N).num y = n + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, i) y := by
  have hget : (prod0Prog T N)[i]? = some (a, n, rk) := by rw [← ht]; exact hi
  unfold prod0Prog actBarSync at hget
  rcases inv_pre_flatMap_post (fun k _ => len_prod0Tile N k) hget with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
  · simp only [List.length_cons, List.length_nil] at hj2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp at hpre
    · rcases hpre with ⟨rfl, _, _⟩; rcases hwa with h | h <;> cases h
    · rcases hpre with ⟨rfl, rfl, _⟩; rcases hwa with h | h <;> cases h
      rw [phases_oBar0] at hph; omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [prod0Tile_eq] at htile
    rcases inv_pre_flatMap_post (L := 12) (fun _ _ => rfl) htile with ⟨hj11, hhead⟩ | ⟨m, hm, j2, hj12, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · simp only [List.length_cons, List.length_nil] at hj11
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hhead <;>
        rcases hhead with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · -- j=0: oVEmpty (k*N%2), same thread contrib oVEmpty at step k*N
        have hgetC : ((allThreadsR T N)[t.1]'t.2)[prod0ProcBase N (k * N) + 5]? =
            some (SyncAct.contrib (oVEmpty (k * N % 2)) 1, ((k * N / 2 : Nat) : ℤ), R (k * N) + 490) := by
          unfold prod0ProcBase; rw [ht]
          by_cases hN2 : 2 ≤ N
          · have h0 : k * N % N = 0 := Nat.mul_mod_left k N
            have hdiv : k * N / N = k := Nat.mul_div_cancel k (by omega)
            rw [h0, hdiv]; simp only [show 0 < N - 1 by omega, ↓reduceIte]
            rw [show 2 + k * Lprod0 N + (11 + 0 * 12 + 6) + 5 = 2 + k * Lprod0 N + (11 + 0 * 12 + 11) by omega,
                prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_inner (by omega) (by omega)]
            simp [actContrib]
          · have hN1 : N = 1 := by omega
            subst hN1
            simp only [Nat.mod_one, Nat.sub_self, lt_self_iff_false, ↓reduceIte, Nat.div_one, Nat.mul_one]
            rw [show 2 + k * Lprod0 1 + (11 + 0 * 12) + 5 = 2 + k * Lprod0 1 + (11 + 0 * 12 + 5) by omega,
                prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]
            simp [actContrib]
        have hltC : i < prod0ProcBase N (k * N) + 5 := by
          have h1 := prod0IssueBase_lt_procBase (N := N) (b := k * N) hN
          unfold prod0IssueBase at h1
          rw [Nat.mul_mod_left, Nat.mul_div_cancel k (by omega)] at h1
          simp only [↓reduceIte] at h1; omega
        exact nl_same_thread hgetC hltC (by omega)
      · -- j=3: oKEmpty (k*N%2), 1 hop via oKFull -> tWg1L -> oKEmpty
        have hb : k * N < T * N := by simpa using b_lt_TN (N := N) hk (show 0 < N by omega)
        have hKF : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + 4]? =
            some (SyncAct.contrib (oKFull (k * N % 2)) 1, ((k * N / 2 : Nat) : ℤ), R (k * N) + 50) := by
          rw [ht, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
        have ⟨cKF, nKF, lKF⟩ := contrib_of_getElem? hKF
        obtain ⟨iK1, iWg1, iKE1, h1, h2, lKE1, wK1, nK1, _, _, cKE1, nKE1⟩ := tWg1L_K_step (T := T) (N := N) hN hb
        exact ⟨(tWg1L T N, iKE1), cKE1, by rw [nKE1]; omega,
          before_trans (before_of_prog_lt (by omega) lKF)
            (before_trans (before_of_phase cKF wK1 (by rw [nKF, nK1]))
              (before_of_prog_lt (by omega) lKE1))⟩
      · -- j=7: oBar8 k, k + 1 < T => same thread tile k + 1 head[6]
        rw [phases_oBar8] at hph
        have hk1 : k + 1 < T := by omega
        have hgetC : ((allThreadsR T N)[t.1]'t.2)[2 + (k + 1) * Lprod0 N + 6]? =
            some (SyncAct.contrib oBar8 1, ((k + 1 : Nat) : ℤ), R ((k + 1) * N) + 70) := by
          rw [ht, prod0Prog_get_tile hk1 (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
        exact nl_same_thread hgetC (by rw [Nat.add_mul, one_mul]; unfold Lprod0 at hidx ⊢; omega) (by omega)
      · -- j=10: oBarO (k - 1), 1 hop via tail oVtFull -> tWg2S
        have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + (N - 1) * 12 + 2)]? =
            some (SyncAct.contrib (oVtFull ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 450) := by
          rw [ht, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]; rfl
        have ⟨y, cy, ny, by_⟩ := nl_via_barO (iW := i) hk (by omega) hVtF
        exact ⟨y, cy, by rw [ny]; omega, by_⟩
    · simp only [List.length_cons, List.length_nil] at hidx2
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 ∨ j2 = 11 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
        rcases hinner with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · -- j2=0: oVEmpty ((k*N+m+1)%2), same thread contrib at step k*N+m+1
        let bn := k * N + m + 1
        have hbn : bn < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); dsimp only [bn]; omega
        have hdiv : bn / N = k := by
          have : bn = N * k + (m + 1) := by rw [Nat.mul_comm]; omega
          rw [this, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega)]; omega
        have hrem : bn % N = m + 1 := by
          have : bn = N * k + (m + 1) := by rw [Nat.mul_comm]; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have ⟨_, _, _, _, _, _, _, _, cVE, nVE, lP⟩ := tProd0_proc_at (T := T) (N := N) hN hbn
        have hltC : i < prod0ProcBase N bn + 5 := by
          have h1 := prod0IssueBase_lt_procBase (N := N) (b := bn) hN
          unfold prod0IssueBase at h1
          rw [hdiv, hrem] at h1; simp only [show m + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel] at h1
          omega
        have hgetC : ((allThreadsR T N)[t.1]'t.2)[prod0ProcBase N bn + 5]? =
            some (SyncAct.contrib (oVEmpty (bn % 2)) 1, ((bn / 2 : Nat) : ℤ), R bn + 490) := by
          rw [ht]; unfold prod0ProcBase; rw [hdiv, hrem]
          by_cases hml : m + 1 < N - 1
          · simp only [hml, ↓reduceIte]
            have hjlt : 11 + (m + 1) * 12 + 11 < Lprod0 N := by
              unfold Lprod0; have : (m + 2) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hml
              rw [Nat.add_mul] at this; omega
            rw [show 2 + k * Lprod0 N + (11 + (m + 1) * 12 + 6) + 5 = 2 + k * Lprod0 N + (11 + (m + 1) * 12 + 11) by omega,
                prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hml (by omega)]
            simp [actContrib, bn, Nat.add_assoc]
          · simp only [hml, ↓reduceIte]
            have heq : k * N + (N - 1) = bn := by omega
            rw [show 2 + k * Lprod0 N + (11 + (N - 1) * 12) + 5 = 2 + k * Lprod0 N + (11 + (N - 1) * 12 + 5) by omega,
                prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]
            simp [actContrib, heq]
        exact nl_same_thread hgetC hltC (by omega)
      · -- j2=3: oKEmpty ((k*N+m+1)%2), 1 hop via oKFull -> tWg1L -> oKEmpty
        have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); omega
        have hjlt : 11 + m * 12 + 4 < Lprod0 N := by
          unfold Lprod0; have : (m + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hKF : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + m * 12 + 4)]? =
            some (SyncAct.contrib (oKFull ((k * N + m + 1) % 2)) 1, (((k * N + m + 1) / 2 : Nat) : ℤ), R (k * N + m) + 190) := by
          rw [ht, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm (by omega)]; rfl
        have ⟨cKF, nKF, lKF⟩ := contrib_of_getElem? hKF
        obtain ⟨iK1, iWg1, iKE1, h1, h2, lKE1, wK1, nK1, _, _, cKE1, nKE1⟩ := tWg1L_K_step (T := T) (N := N) hN hbn
        exact ⟨(tWg1L T N, iKE1), cKE1, by rw [nKE1]; omega,
          before_trans (before_of_prog_lt (by omega) lKF)
            (before_trans (before_of_phase cKF wK1 (by rw [nKF, nK1]))
              (before_of_prog_lt (by omega) lKE1))⟩
      · -- j2=6: oVFull ((k*N+m)%2), 1 hop via oBar2 -> tProd0
        rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + m) % 2 < 2)).1] at hph
        have hb2 : k * N + m + 2 < T * N := b_add_2_lt_of_stage hph
        have hjlt : 11 + m * 12 + 9 < Lprod0 N := by
          unfold Lprod0; have : (m + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hB2 : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + m * 12 + 9)]? =
            some (SyncAct.contrib oBar2 1, ((k * N + m : Nat) : ℤ), R (k * N + m) + 460) := by
          rw [ht, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm (by omega)]; rfl
        exact nl_via_bar2_to_VFull hN hb2 (by omega) hB2
      · -- j2=7: oVtEmpty ((k*N+m)%2), 1 hop via oVtFull -> tWg1L
        have hb : k * N + m < T * N := b_lt_TN (N := N) hk (by omega)
        have hjlt : 11 + m * 12 + 8 < Lprod0 N := by
          unfold Lprod0; have : (m + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + m * 12 + 8)]? =
            some (SyncAct.contrib (oVtFull ((k * N + m) % 2)) 1, (((k * N + m) / 2 : Nat) : ℤ), R (k * N + m) + 450) := by
          rw [ht, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm (by omega)]; rfl
        obtain ⟨y, cy, ny, by_⟩ := nl_via_VtFull_to_VtEmpty (iW := i) hN hb (by omega) hVtF
        exact ⟨y, cy, by rw [ny]; omega, by_⟩
      · -- j2=10: oBar2 (k*N+m), same thread step + 1
        rw [phases_oBar2] at hph
        obtain ⟨i', hi', hlt1, _⟩ := prod0_contribBar2_succ hN hk (by omega : m < N) (by omega)
        exact nl_same_thread (by rw [ht]; exact hi') (by have := hlt1 hm; omega) rfl
    · simp only [List.length_cons, List.length_nil] at hge2 htail
      let j2 := j - (11 + (N - 1) * 12)
      have hj2 : j2 < 6 := by dsimp only [j2]; unfold Lprod0 at hj; omega
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 := by omega
      rcases this with h0|h0|h0|h0|h0|h0 <;> rw [show j - (11 + (N - 1) * 12) = j2 from rfl, h0] at htail <;>
        simp [actWaitP, actContrib] at htail <;> rcases htail with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · -- tail 0: oVFull bL
        rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + (N - 1)) % 2 < 2)).1] at hph
        have hb2 : k * N + (N - 1) + 2 < T * N := b_add_2_lt_of_stage hph
        have hB2 : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + (N - 1) * 12 + 3)]? =
            some (SyncAct.contrib oBar2 1, ((k * N + (N - 1) : Nat) : ℤ), R (k * N + (N - 1)) + 460) := by
          rw [ht, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]; rfl
        exact nl_via_bar2_to_VFull hN hb2 (by dsimp only [j2] at h0; omega) hB2
      · -- tail 1: oVtEmpty bL
        have hb : k * N + (N - 1) < T * N := b_lt_TN (N := N) hk (by omega)
        have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + (N - 1) * 12 + 2)]? =
            some (SyncAct.contrib (oVtFull ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 450) := by
          rw [ht, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]; rfl
        obtain ⟨y, cy, ny, by_⟩ := nl_via_VtFull_to_VtEmpty (iW := i) hN hb (by dsimp only [j2] at h0; omega) hVtF
        exact ⟨y, cy, by rw [ny]; omega, by_⟩
      · -- tail 4: oBar2 bL
        rw [phases_oBar2] at hph
        obtain ⟨i', hi', _, hlt2⟩ := prod0_contribBar2_succ hN hk (by omega : N - 1 < N) (by omega)
        exact nl_same_thread (by rw [ht]; exact hi') (by have := hlt2 rfl; dsimp only [j2] at h0; omega) rfl
  · -- post: all 7 drain waits have `n + 1 = phases o`, contradicting `hph`!
    simp only [List.length_cons, List.length_nil] at hge hpost
    let d := i - (2 + T * Lprod0 N)
    have hd : d < 7 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases this with h0|h0|h0|h0|h0|h0|h0 <;> rw [show i - (2 + T * Lprod0 N) = d from rfl, h0] at hpost <;>
      simp [actWaitP] at hpost <;> rcases hpost with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h | h <;> cases h)
    · rw [phases_oBarO] at hph; omega
    · rw [(phases_oStage (T := T) (N := N) (by omega : T * N % 2 < 2)).2.2.2.1] at hph; unfold stagePhases at hph; omega
    · rw [(phases_oStage (T := T) (N := N) (by omega : 1 - T * N % 2 < 2)).2.2.2.1] at hph; unfold stagePhases at hph; omega
    · rw [(phases_oStage (T := T) (N := N) (by omega : T * N % 2 < 2)).2.2.2.2.2] at hph; unfold stagePhases at hph; omega
    · rw [(phases_oStage (T := T) (N := N) (by omega : 1 - T * N % 2 < 2)).2.2.2.2.2] at hph; unfold stagePhases at hph; omega
    · rw [(phases_oStage (T := T) (N := N) (by omega : T * N % 2 < 2)).2.1] at hph; unfold stagePhases at hph; omega
    · rw [(phases_oStage (T := T) (N := N) (by omega : 1 - T * N % 2 < 2)).2.1] at hph; unfold stagePhases at hph; omega

private theorem nl_prodW0 {T N o i : Nat} {t : Fin (allThreadsR T N).size} {a : SyncAct} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (ht : (allThreadsR T N)[t.1]'t.2 = prodW0Prog T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (a, n, rk))
    (hwa : a = .waitParity o (parNat n) ∨ a = .waitRound o)
    (hph : n + 1 < (fwd2DPlan T N).phases o) :
    ∃ y, (fwd2DModel T N).contribObj? y = some o ∧
      (fwd2DPlan T N).num y = n + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, i) y := by
  have hget : (prodW0Prog T N)[i]? = some (a, n, rk) := by rw [← ht]; exact hi
  unfold prodW0Prog actBarSync at hget
  rcases inv_pre_flatMap_post (fun k _ => len_prodW0Tile N k) hget with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
  · simp only [List.length_cons, List.length_nil] at hj2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp at hpre
    · rcases hpre with ⟨rfl, _, _⟩; rcases hwa with h | h <;> cases h
    · rcases hpre with ⟨rfl, rfl, _⟩; rcases hwa with h | h <;> cases h; rw [phases_oBar0] at hph; omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [prodW0Tile_eq] at htile
    rcases inv_pre_flatMap_post (L := 5) (fun _ _ => rfl) htile with ⟨hj3, hhead⟩ | ⟨m, hm, j2, hj5, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · simp only [List.length_cons, List.length_nil] at hj3
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl|rfl|rfl <;> simp [actWaitP] at hhead <;> rcases hhead with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · rw [phases_oBar8] at hph
        have hk1 : k + 1 < T := by omega
        have hgetC : ((allThreadsR T N)[t.1]'t.2)[2 + (k + 1) * LprodW0 N + 0]? =
            some (SyncAct.contrib oBar8 1, ((k + 1 : Nat) : ℤ), R ((k + 1) * N) + 70) := by
          rw [ht, prodW0Prog_get_tile hk1 (by unfold LprodW0; omega), prodW0Tile_get_head (by omega)]; rfl
        exact nl_same_thread hgetC (by rw [Nat.add_mul, one_mul]; unfold LprodW0 at hidx ⊢; omega) (by omega)
      · have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodW0 N + (3 + (N - 1) * 5 + 2)]? =
            some (SyncAct.contrib (oVtFull ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 450) := by
          rw [ht, prodW0Prog_get_tile hk (by unfold LprodW0; omega), prodW0Tile_get_tail]; rfl
        have ⟨y, cy, ny, by_⟩ := nl_via_barO (iW := i) hk (by omega) hVtF
        exact ⟨y, cy, by rw [ny]; omega, by_⟩
    · simp only [List.length_cons, List.length_nil] at hidx2
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
        rcases hinner with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + m) % 2 < 2)).1] at hph
        have hb2 : k * N + m + 2 < T * N := b_add_2_lt_of_stage hph
        have hjlt : 3 + m * 5 + 3 < LprodW0 N := by
          unfold LprodW0; have : (m + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hB2 : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodW0 N + (3 + m * 5 + 3)]? =
            some (SyncAct.contrib oBar2 1, ((k * N + m : Nat) : ℤ), R (k * N + m) + 460) := by
          rw [ht, prodW0Prog_get_tile hk hjlt, prodW0Tile_get_inner hm (by omega)]; rfl
        exact nl_via_bar2_to_VFull hN hb2 (by omega) hB2
      · have hb : k * N + m < T * N := b_lt_TN (N := N) hk (by omega)
        have hjlt : 3 + m * 5 + 2 < LprodW0 N := by
          unfold LprodW0; have : (m + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodW0 N + (3 + m * 5 + 2)]? =
            some (SyncAct.contrib (oVtFull ((k * N + m) % 2)) 1, (((k * N + m) / 2 : Nat) : ℤ), R (k * N + m) + 450) := by
          rw [ht, prodW0Prog_get_tile hk hjlt, prodW0Tile_get_inner hm (by omega)]; rfl
        obtain ⟨y, cy, ny, by_⟩ := nl_via_VtFull_to_VtEmpty (iW := i) hN hb (by omega) hVtF
        exact ⟨y, cy, by rw [ny]; omega, by_⟩
      · rw [phases_oBar2] at hph
        obtain ⟨i', hi', hlt1, _⟩ := prodW0_contribBar2_succ hN hk (by omega : m < N) (by omega)
        exact nl_same_thread (by rw [ht]; exact hi') (by have := hlt1 hm; omega) rfl
    · simp only [List.length_cons, List.length_nil] at hge2 htail
      let j2 := j - (3 + (N - 1) * 5)
      have hj2 : j2 < 5 := by dsimp only [j2]; unfold LprodW0 at hj; omega
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases this with h0|h0|h0|h0|h0 <;> rw [show j - (3 + (N - 1) * 5) = j2 from rfl, h0] at htail <;>
        simp [actWaitP, actContrib] at htail <;> rcases htail with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + (N - 1)) % 2 < 2)).1] at hph
        have hb2 : k * N + (N - 1) + 2 < T * N := b_add_2_lt_of_stage hph
        have hB2 : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodW0 N + (3 + (N - 1) * 5 + 3)]? =
            some (SyncAct.contrib oBar2 1, ((k * N + (N - 1) : Nat) : ℤ), R (k * N + (N - 1)) + 460) := by
          rw [ht, prodW0Prog_get_tile hk (by unfold LprodW0; omega), prodW0Tile_get_tail]; rfl
        exact nl_via_bar2_to_VFull hN hb2 (by dsimp only [j2] at h0; omega) hB2
      · have hb : k * N + (N - 1) < T * N := b_lt_TN (N := N) hk (by omega)
        have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodW0 N + (3 + (N - 1) * 5 + 2)]? =
            some (SyncAct.contrib (oVtFull ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 450) := by
          rw [ht, prodW0Prog_get_tile hk (by unfold LprodW0; omega), prodW0Tile_get_tail]; rfl
        obtain ⟨y, cy, ny, by_⟩ := nl_via_VtFull_to_VtEmpty (iW := i) hN hb (by dsimp only [j2] at h0; omega) hVtF
        exact ⟨y, cy, by rw [ny]; omega, by_⟩
      · rw [phases_oBar2] at hph
        obtain ⟨i', hi', _, hlt2⟩ := prodW0_contribBar2_succ hN hk (by omega : N - 1 < N) (by omega)
        exact nl_same_thread (by rw [ht]; exact hi') (by have := hlt2 rfl; dsimp only [j2] at h0; omega) rfl
  · simp only [List.length_cons, List.length_nil] at hge hpost
    have hd0 : i - (2 + T * LprodW0 N) = 0 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
    rw [hd0] at hpost; simp [actWaitP] at hpost; rcases hpost with ⟨rfl, rfl, rfl⟩
    rcases hwa with h | h <;> cases h; rw [phases_oBarO] at hph; omega

private theorem nl_prodRest {T N o i : Nat} {t : Fin (allThreadsR T N).size} {a : SyncAct} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (ht : (allThreadsR T N)[t.1]'t.2 = prodRestProg T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (a, n, rk))
    (hwa : a = .waitParity o (parNat n) ∨ a = .waitRound o)
    (hph : n + 1 < (fwd2DPlan T N).phases o) :
    ∃ y, (fwd2DModel T N).contribObj? y = some o ∧
      (fwd2DPlan T N).num y = n + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, i) y := by
  have hget : (prodRestProg T N)[i]? = some (a, n, rk) := by rw [← ht]; exact hi
  unfold prodRestProg actBarSync at hget
  rcases inv_pre_flatMap_post (fun k _ => len_prodRestTile N k) hget with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
  · simp only [List.length_cons, List.length_nil] at hj2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp at hpre
    · rcases hpre with ⟨rfl, _, _⟩; rcases hwa with h | h <;> cases h
    · rcases hpre with ⟨rfl, rfl, _⟩; rcases hwa with h | h <;> cases h; rw [phases_oBar0] at hph; omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [prodRestTile_eq] at htile
    rcases inv_pre_flatMap_post (L := 5) (fun _ _ => rfl) htile with ⟨hj1, hhead⟩ | ⟨m, hm, j2, hj5, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · simp only [List.length_cons, List.length_nil] at hj1
      have hj0 : j = 0 := by omega
      subst hj0
      simp [actWaitP] at hhead; rcases hhead with ⟨rfl, rfl, rfl⟩
      rcases hwa with h | h <;> cases h
      have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodRest N + (1 + (N - 1) * 5 + 2)]? =
          some (SyncAct.contrib (oVtFull ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 450) := by
        rw [ht, prodRestProg_get_tile hk (by unfold LprodRest; omega), prodRestTile_get_tail]; rfl
      have ⟨y, cy, ny, by_⟩ := nl_via_barO (iW := i) hk (by omega) hVtF
      exact ⟨y, cy, by rw [ny]; omega, by_⟩
    · simp only [List.length_cons, List.length_nil] at hidx2
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
        rcases hinner with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + m) % 2 < 2)).1] at hph
        have hb2 : k * N + m + 2 < T * N := b_add_2_lt_of_stage hph
        have hjlt : 1 + m * 5 + 3 < LprodRest N := by
          unfold LprodRest; have : (m + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hB2 : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodRest N + (1 + m * 5 + 3)]? =
            some (SyncAct.contrib oBar2 1, ((k * N + m : Nat) : ℤ), R (k * N + m) + 460) := by
          rw [ht, prodRestProg_get_tile hk hjlt, prodRestTile_get_inner hm (by omega)]; rfl
        exact nl_via_bar2_to_VFull hN hb2 (by omega) hB2
      · have hb : k * N + m < T * N := b_lt_TN (N := N) hk (by omega)
        have hjlt : 1 + m * 5 + 2 < LprodRest N := by
          unfold LprodRest; have : (m + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodRest N + (1 + m * 5 + 2)]? =
            some (SyncAct.contrib (oVtFull ((k * N + m) % 2)) 1, (((k * N + m) / 2 : Nat) : ℤ), R (k * N + m) + 450) := by
          rw [ht, prodRestProg_get_tile hk hjlt, prodRestTile_get_inner hm (by omega)]; rfl
        obtain ⟨y, cy, ny, by_⟩ := nl_via_VtFull_to_VtEmpty (iW := i) hN hb (by omega) hVtF
        exact ⟨y, cy, by rw [ny]; omega, by_⟩
      · rw [phases_oBar2] at hph
        obtain ⟨i', hi', hlt1, _⟩ := prodRest_contribBar2_succ hN hk (by omega : m < N) (by omega)
        exact nl_same_thread (by rw [ht]; exact hi') (by have := hlt1 hm; omega) rfl
    · simp only [List.length_cons, List.length_nil] at hge2 htail
      let j2 := j - (1 + (N - 1) * 5)
      have hj2 : j2 < 5 := by dsimp only [j2]; unfold LprodRest at hj; omega
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases this with h0|h0|h0|h0|h0 <;> rw [show j - (1 + (N - 1) * 5) = j2 from rfl, h0] at htail <;>
        simp [actWaitP, actContrib] at htail <;> rcases htail with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + (N - 1)) % 2 < 2)).1] at hph
        have hb2 : k * N + (N - 1) + 2 < T * N := b_add_2_lt_of_stage hph
        have hB2 : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodRest N + (1 + (N - 1) * 5 + 3)]? =
            some (SyncAct.contrib oBar2 1, ((k * N + (N - 1) : Nat) : ℤ), R (k * N + (N - 1)) + 460) := by
          rw [ht, prodRestProg_get_tile hk (by unfold LprodRest; omega), prodRestTile_get_tail]; rfl
        exact nl_via_bar2_to_VFull hN hb2 (by dsimp only [j2] at h0; omega) hB2
      · have hb : k * N + (N - 1) < T * N := b_lt_TN (N := N) hk (by omega)
        have hVtF : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodRest N + (1 + (N - 1) * 5 + 2)]? =
            some (SyncAct.contrib (oVtFull ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 450) := by
          rw [ht, prodRestProg_get_tile hk (by unfold LprodRest; omega), prodRestTile_get_tail]; rfl
        obtain ⟨y, cy, ny, by_⟩ := nl_via_VtFull_to_VtEmpty (iW := i) hN hb (by dsimp only [j2] at h0; omega) hVtF
        exact ⟨y, cy, by rw [ny]; omega, by_⟩
      · rw [phases_oBar2] at hph
        obtain ⟨i', hi', _, hlt2⟩ := prodRest_contribBar2_succ hN hk (by omega : N - 1 < N) (by omega)
        exact nl_same_thread (by rw [ht]; exact hi') (by have := hlt2 rfl; dsimp only [j2] at h0; omega) rfl
  · simp only [List.length_cons, List.length_nil] at hge hpost
    have hd0 : i - (2 + T * LprodRest N) = 0 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
    rw [hd0] at hpost; simp [actWaitP] at hpost; rcases hpost with ⟨rfl, rfl, rfl⟩
    rcases hwa with h | h <;> cases h; rw [phases_oBarO] at hph; omega

private theorem nl_wg1 {isL : Bool} {T N o i : Nat} {t : Fin (allThreadsR T N).size} {a : SyncAct} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (ht : (allThreadsR T N)[t.1]'t.2 = wg1Prog isL T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (a, n, rk))
    (hwa : a = .waitParity o (parNat n) ∨ a = .waitRound o)
    (hph : n + 1 < (fwd2DPlan T N).phases o) :
    ∃ y, (fwd2DModel T N).contribObj? y = some o ∧
      (fwd2DPlan T N).num y = n + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, i) y := by
  have hget : (wg1Prog isL T N)[i]? = some (a, n, rk) := by rw [← ht]; exact hi
  rw [wg1Prog_eq] at hget
  rcases inv_pre_flatMap (fun k _ => len_wg1Tile isL N k) hget with ⟨hj4, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩
  · simp only [List.length_cons, List.length_nil] at hj4
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp [actContrib] at hpre <;>
      rcases hpre with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h | h <;> cases h)
    rw [phases_oBar0] at hph; omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [wg1Tile_eq] at htile
    have hheadLen : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
        , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
        , actContrib (oWg 1 (2 * (k * N))) 1 0 (R (k * N) + 535)
        , actWaitP (oWg 1 (2 * (k * N))) 0 (R (k * N) + 545) ]
        ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
        4 + if isL then 1 else 0 := by cases isL <;> simp
    rcases inv_pre_flatMap_post (L := 10 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp) htile with
      ⟨hjH, hhead⟩ | ⟨m, hm, j2, hjI, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · rw [hheadLen] at hjH
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ (isL = true ∧ j = 4) := by cases isL <;> simp at hjH ⊢ <;> omega
      rcases this with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
      · -- j=0: oQFull k
        have hq : o = oQFull ∧ n = (k : ℤ) := by
          cases isL <;> simp [actWaitP] at hhead <;> rcases hhead with ⟨rfl, rfl, rfl⟩ <;>
            (rcases hwa with h | h <;> cases h; exact ⟨rfl, rfl⟩)
        rcases hq with ⟨rfl, rfl⟩
        rw [phases_oQFull] at hph
        have hB8 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 0)]? =
            some (SyncAct.contrib oBar8 1, ((k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 600) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega), wg1Tile_get_tail]; rfl
        exact nl_via_QFull (by omega) (by cases isL <;> simp <;> omega) hB8
      · -- j=1: oKFull (k*N%2), 2-hop via oWg 1 (2*(k*N)) -> tWg1L -> oKEmpty -> tProd0
        have hk' : o = oKFull (k * N % 2) ∧ n = (k * N / 2 : Nat) := by
          cases isL <;> simp [actWaitP] at hhead <;> rcases hhead with ⟨rfl, rfl, rfl⟩ <;>
            (rcases hwa with h | h <;> cases h; exact ⟨rfl, rfl⟩)
        rcases hk' with ⟨rfl, rfl⟩
        rw [(phases_oStage (T := T) (N := N) (by omega : k * N % 2 < 2)).2.2.1] at hph
        have hb2 : k * N + 2 < T * N := b_add_2_lt_of_stage hph
        have hWg : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + 2]? =
            some (SyncAct.contrib (oWg 1 (if k * N % N = 0 then 2 * (k * N) else 2 * (k * N - 1) + 1)) 1, 0, R (k * N) + 535) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega),
              wg1Tile_get_head (by cases isL <;> simp)]
          simp only [Nat.mul_mod_left, ↓reduceIte]; cases isL <;> rfl
        exact nl_via_KFull_wg1 hN hb2 (by omega) hWg
      · cases isL <;> simp [actContrib] at hhead <;> rcases hhead with ⟨rfl, _, _⟩ <;> (rcases hwa with h | h <;> cases h)
      · have hw : o = oWg 1 (2 * (k * N)) ∧ n = 0 := by
          cases isL <;> simp [actWaitP] at hhead <;> rcases hhead with ⟨rfl, rfl, rfl⟩ <;>
            (rcases hwa with h | h <;> cases h; exact ⟨rfl, rfl⟩)
        rcases hw with ⟨rfl, rfl⟩
        have := phases_oWg_le1 T N 1 (2 * (k * N)); omega
      · simp [actContrib] at hhead; rcases hhead with ⟨rfl, _, _⟩; rcases hwa with h | h <;> cases h
    · clear htile hget; rw [hheadLen] at hidx2
      -- Extract the 5 wait positions in wg1 inner: j2=0 (oKFull), j2=2 (oBar9), j2=4 (oVtFull), j2=7 (oWg), j2=8/9 (oWg)
      have hcase :
          (j2 = 0 ∧ o = oKFull ((k * N + m + 1) % 2) ∧ n = ((k * N + m + 1) / 2 : Nat)) ∨
          (j2 = 2 ∧ o = oBar9 ∧ n = (k * (N - 1) + m : Nat)) ∨
          (j2 = 4 ∧ o = oVtFull ((k * N + m) % 2) ∧ n = ((k * N + m) / 2 : Nat)) ∨
          (∃ idx, o = oWg 1 idx ∧ n = 0) := by
        cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at hjI hinner
        · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
            rcases hinner with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h | h <;> cases h)
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))
        · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
            rcases hinner with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h | h <;> cases h)
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨idx, rfl, rfl⟩
      · -- j2=0: oKFull ((k*N+m+1)%2), 2-hop via j2=3 oWg 1 (2*(k*N+m)+1)
        let bn := k * N + m + 1
        rw [(phases_oStage (T := T) (N := N) (by omega : bn % 2 < 2)).2.2.1] at hph
        have hb2 : bn + 2 < T * N := b_add_2_lt_of_stage hph
        have hrem : bn % N = m + 1 := by
          have : bn = N * k + (m + 1) := by rw [Nat.mul_comm]; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hjlt : (4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + 3 < Lwg1 isL N := by
          unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
          · have : (m + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hm; rw [Nat.add_mul, one_mul] at this; omega
          · have : (m + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm; rw [Nat.add_mul, one_mul] at this; omega
        have hWg : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + 3)]? =
            some (SyncAct.contrib (oWg 1 (if bn % N = 0 then 2 * bn else 2 * (bn - 1) + 1)) 1, 0, R (k * N + m) + 645) := by
          rw [ht, wg1Prog_get_tile hk hjlt, wg1Tile_get_inner hm (by cases isL <;> simp)]
          simp only [hrem, show m + 1 ≠ 0 by omega, ↓reduceIte, show bn - 1 = k * N + m by omega]
          cases isL <;> rfl
        exact nl_via_KFull_wg1 hN hb2 (by omega) hWg
      · -- j2=2: oBar9 (k*(N-1)+m), same thread next inner (m+1 or tile k+1 inner 0)
        rw [phases_oBar9] at hph
        by_cases hm1 : m + 1 < N - 1
        · have hjlt : (4 + if isL then 1 else 0) + (m + 1) * (10 + if isL then 1 else 0) + 1 < Lwg1 isL N := by
            unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
            · have : (m + 2) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hm1; rw [Nat.add_mul] at this; omega
            · have : (m + 2) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm1; rw [Nat.add_mul] at this; omega
          have hgetC : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (m + 1) * (10 + if isL then 1 else 0) + 1)]? =
              some (SyncAct.contrib oBar9 1, ((k * (N - 1) + (m + 1) : Nat) : ℤ), R (k * N + (m + 1)) + 620) := by
            rw [ht, wg1Prog_get_tile hk hjlt, wg1Tile_get_inner hm1 (by cases isL <;> simp)]; cases isL <;> rfl
          exact nl_same_thread hgetC (by cases isL <;> simp at hidx hidx2 ⊢ <;> omega) (by omega)
        · have hmEq : m + 1 = N - 1 := by omega
          have hk1 : k + 1 < T := by
            by_contra hc; have : T ≤ k + 1 := by omega
            have : T * (N - 1) ≤ (k + 1) * (N - 1) := Nat.mul_le_mul_right _ this
            rw [Nat.add_mul, one_mul] at this; omega
          have hgetC : ((allThreadsR T N)[t.1]'t.2)[4 + (k + 1) * Lwg1 isL N + ((4 + if isL then 1 else 0) + 0 * (10 + if isL then 1 else 0) + 1)]? =
              some (SyncAct.contrib oBar9 1, (((k + 1) * (N - 1) + 0 : Nat) : ℤ), R ((k + 1) * N + 0) + 620) := by
            rw [ht, wg1Prog_get_tile hk1 (by unfold Lwg1; cases isL <;> simp <;> omega),
                wg1Tile_get_inner (by omega) (by cases isL <;> simp)]; cases isL <;> rfl
          have hltC : i < 4 + (k + 1) * Lwg1 isL N + ((4 + if isL then 1 else 0) + 0 * (10 + if isL then 1 else 0) + 1) := by
            rw [Nat.add_mul, one_mul]; omega
          have heqN : (((k + 1) * (N - 1) + 0 : Nat) : ℤ) = ((k * (N - 1) + m : Nat) : ℤ) + 1 := by
            rw [Nat.add_mul, one_mul]; omega
          exact nl_same_thread hgetC hltC heqN
      · -- j2=4: oVtFull ((k*N+m)%2), 1 hop via inner last (contrib oVtEmpty) -> tProd0
        rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + m) % 2 < 2)).2.2.2.2.1] at hph
        have hb2 : k * N + m + 2 < T * N := b_add_2_lt_of_stage hph
        let posVE := 9 + if isL then 1 else 0
        have hjlt : (4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + posVE < Lwg1 isL N := by
          dsimp only [posVE]; unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
          · have : (m + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hm; rw [Nat.add_mul, one_mul] at this; omega
          · have : (m + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm; rw [Nat.add_mul, one_mul] at this; omega
        have hVtE : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + posVE)]? =
            some (SyncAct.contrib (oVtEmpty ((k * N + m) % 2)) 1, (((k * N + m) / 2 : Nat) : ℤ), R (k * N + m) + 760) := by
          rw [ht, wg1Prog_get_tile hk hjlt, wg1Tile_get_inner hm (by dsimp only [posVE]; cases isL <;> simp)]
          dsimp only [posVE]; cases isL <;> rfl
        exact nl_via_VtEmpty_to_VtFull (iW := i) hN hb2 (by dsimp only [posVE]; cases isL <;> simp at hidx hidx2 ⊢ <;> omega) hVtE
      · have := phases_oWg_le1 T N 1 idx; omega
    · clear htile hget; rw [hheadLen] at hge2 htail
      let j2 := j - ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0))
      have hj2 : j2 < 8 := by dsimp only [j2]; unfold Lwg1 at hj; cases isL <;> simp at hj ⊢ <;> omega
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 := by omega
      rcases this with h0|h0|h0|h0|h0|h0|h0|h0 <;>
        rw [show j - ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0)) = j2 from rfl, h0] at htail <;>
        simp [actWaitP, actContrib] at htail <;> rcases htail with ⟨rfl, rfl, rfl⟩ <;> (try (rcases hwa with h | h <;> cases h))
      · -- tail 1: oVtFull bL, 1 hop via tail 4 (contrib oVtEmpty)
        rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + (N - 1)) % 2 < 2)).2.2.2.2.1] at hph
        have hb2 : k * N + (N - 1) + 2 < T * N := b_add_2_lt_of_stage hph
        have hVtE : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 4)]? =
            some (SyncAct.contrib (oVtEmpty ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 720) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega), wg1Tile_get_tail]; rfl
        exact nl_via_VtEmpty_to_VtFull hN hb2 (by dsimp only [j2] at h0; omega) hVtE
      · have := phases_oWg_le1 T N 1 (2 * (k * N + (N - 1)) + 1); omega
      · -- tail 6: oBar1 (2*k), same thread tail 7 contrib oBar1 (2*k+1)
        have hgetC : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 7)]? =
            some (SyncAct.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 780) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega), wg1Tile_get_tail]; rfl
        exact nl_same_thread hgetC (by dsimp only [j2] at h0; omega) (by omega)

private theorem wg2Tile_tail_wait_classify {isLW isTMA : Bool} {N k j2 o : Nat} {a : SyncAct} {n : ℤ} {rk : Nat}
    (hwa : a = .waitParity o (parNat n) ∨ a = .waitRound o)
    (h : (let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
      ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
       , actWaitP (oVtFull sL) rL (R bL + 620)
       , actContrib (oWg 2 (2 * bL + 1)) 1 0 (R bL + 650)
       , actWaitP (oWg 2 (2 * bL + 1)) 0 (R bL + 700)
       , actContrib (oVtEmpty sL) 1 rL (R bL + 720)
       , (SyncAct.contrib oBar1 1, ((2 * k : Nat) : ℤ), R bL + 750)
       , (SyncAct.waitRound oBar1, ((2 * k : Nat) : ℤ), R bL + 760)
       , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ]
       ++ (if isLW then [ (SyncAct.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R bL + 790)
                        , (SyncAct.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R bL + 810) ] else [])
       ++ (if isTMA then [ actContrib oBarO 1 (k : ℤ) (R bL + 830) ] else [])))[j2]? = some (a, n, rk)) :
    (j2 = 1 ∧ o = oVtFull ((k * N + (N - 1)) % 2) ∧ n = ((k * N + (N - 1)) / 2 : Nat)) ∨
    (o = oWg 2 (2 * (k * N + (N - 1)) + 1) ∧ n = 0) ∨
    (j2 = 6 ∧ o = oBar1 ∧ n = ((2 * k : Nat) : ℤ)) ∨
    (isLW = true ∧ j2 = 9 ∧ o = oBar1 ∧ n = ((2 * k + 1 : Nat) : ℤ)) := by
  dsimp only at h
  have hlt : j2 < 11 := by
    by_contra hc
    have hlen : ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R (k * N + (N - 1)) + 600)
       , actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)
       , actContrib (oWg 2 (2 * (k * N + (N - 1)) + 1)) 1 0 (R (k * N + (N - 1)) + 650)
       , actWaitP (oWg 2 (2 * (k * N + (N - 1)) + 1)) 0 (R (k * N + (N - 1)) + 700)
       , actContrib (oVtEmpty ((k * N + (N - 1)) % 2)) 1 ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 720)
       , (SyncAct.contrib oBar1 1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 750)
       , (SyncAct.waitRound oBar1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 760)
       , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R (k * N + (N - 1)) + 780) ]
       ++ (if isLW then [ (SyncAct.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 790)
                        , (SyncAct.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 810) ] else [])
       ++ (if isTMA then [ actContrib oBarO 1 (k : ℤ) (R (k * N + (N - 1)) + 830) ] else [])).length ≤ 11 := by
      cases isLW <;> cases isTMA <;> simp
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at h <;> (
    have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [actWaitP, actContrib] at h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h' | h' <;> cases h') <;>
      first | exact Or.inl ⟨rfl, rfl, rfl⟩
            | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))

private theorem nl_wg2 {isL isLW isTMA : Bool} {T N o i : Nat} {t : Fin (allThreadsR T N).size} {a : SyncAct} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (ht : (allThreadsR T N)[t.1]'t.2 = wg2Prog isL isLW isTMA T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (a, n, rk))
    (hwa : a = .waitParity o (parNat n) ∨ a = .waitRound o)
    (hph : n + 1 < (fwd2DPlan T N).phases o) :
    ∃ y, (fwd2DModel T N).contribObj? y = some o ∧
      (fwd2DPlan T N).num y = n + 1 ∧
      (fwd2DModel T N).Before (fwd2DPlan T N) (t, i) y := by
  have hget : (wg2Prog isL isLW isTMA T N)[i]? = some (a, n, rk) := by rw [← ht]; exact hi
  rw [wg2Prog_eq] at hget
  rcases inv_pre_flatMap (fun k _ => len_wg2Tile isL isLW isTMA N k) hget with ⟨hj3, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩
  · simp only [List.length_cons, List.length_nil] at hj3
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [actContrib] at hpre <;>
      rcases hpre with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h | h <;> cases h)
    rw [phases_oBar0] at hph; omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [wg2Tile_eq] at htile
    have hheadLen : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
        , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
        , actContrib (oWg 2 (2 * (k * N))) 1 0 (R (k * N) + 535)
        , actWaitP (oWg 2 (2 * (k * N))) 0 (R (k * N) + 545) ]
        ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
        4 + if isL then 1 else 0 := by cases isL <;> simp
    rcases inv_pre_flatMap_post (L := 8 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp) htile with
      ⟨hjH, hhead⟩ | ⟨m, hm, j2, hjI, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · rw [hheadLen] at hjH
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ (isL = true ∧ j = 4) := by cases isL <;> simp at hjH ⊢ <;> omega
      rcases this with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
      · have hq : o = oQFull ∧ n = (k : ℤ) := by
          cases isL <;> simp [actWaitP] at hhead <;> rcases hhead with ⟨rfl, rfl, rfl⟩ <;>
            (rcases hwa with h | h <;> cases h; exact ⟨rfl, rfl⟩)
        rcases hq with ⟨rfl, rfl⟩
        rw [phases_oQFull] at hph
        have hB8 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 0)]? =
            some (SyncAct.contrib oBar8 1, ((k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 600) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega), wg2Tile_get_tail]; rfl
        exact nl_via_QFull (by omega) (by cases isL <;> simp <;> omega) hB8
      · have hk' : o = oKFull (k * N % 2) ∧ n = (k * N / 2 : Nat) := by
          cases isL <;> simp [actWaitP] at hhead <;> rcases hhead with ⟨rfl, rfl, rfl⟩ <;>
            (rcases hwa with h | h <;> cases h; exact ⟨rfl, rfl⟩)
        rcases hk' with ⟨rfl, rfl⟩
        rw [(phases_oStage (T := T) (N := N) (by omega : k * N % 2 < 2)).2.2.1] at hph
        have hb2 : k * N + 2 < T * N := b_add_2_lt_of_stage hph
        have hWg : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + 2]? =
            some (SyncAct.contrib (oWg 2 (2 * (k * N))) 1, 0, R (k * N) + 535) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega),
              wg2Tile_get_head (by cases isL <;> simp)]
          cases isL <;> rfl
        exact nl_via_KFull_wg2 hN hb2 hk (by omega) hWg
      · cases isL <;> simp [actContrib] at hhead <;> rcases hhead with ⟨rfl, _, _⟩ <;> (rcases hwa with h | h <;> cases h)
      · have hw : o = oWg 2 (2 * (k * N)) ∧ n = 0 := by
          cases isL <;> simp [actWaitP] at hhead <;> rcases hhead with ⟨rfl, rfl, rfl⟩ <;>
            (rcases hwa with h | h <;> cases h; exact ⟨rfl, rfl⟩)
        rcases hw with ⟨rfl, rfl⟩
        have := phases_oWg_le1 T N 2 (2 * (k * N)); omega
      · simp [actContrib] at hhead; rcases hhead with ⟨rfl, _, _⟩; rcases hwa with h | h <;> cases h
    · clear htile hget; rw [hheadLen] at hidx2
      have hcase :
          (j2 = 1 ∧ o = oBar10 ∧ n = (k * (N - 1) + m : Nat)) ∨
          (∃ idx, o = oWg 2 idx ∧ n = 0) := by
        cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at hjI hinner
        · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
            rcases hinner with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h | h <;> cases h)
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact Or.inr ⟨_, rfl, rfl⟩
          · exact Or.inr ⟨_, rfl, rfl⟩
        · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
            rcases hinner with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h | h <;> cases h)
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact Or.inr ⟨_, rfl, rfl⟩
          · exact Or.inr ⟨_, rfl, rfl⟩
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨idx, rfl, rfl⟩
      · -- j2=1: oBar10 (k*(N-1)+m), same thread next inner
        rw [phases_oBar10] at hph
        by_cases hm1 : m + 1 < N - 1
        · have hjlt : (4 + if isL then 1 else 0) + (m + 1) * (8 + if isL then 1 else 0) + 0 < Lwg2 isL isLW isTMA N := by
            unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> (
              first
              | (have : (m + 2) * 8 ≤ (N - 1) * 8 := Nat.mul_le_mul_right 8 hm1; rw [Nat.add_mul] at this; omega)
              | (have : (m + 2) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hm1; rw [Nat.add_mul] at this; omega))
          have hgetC : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (m + 1) * (8 + if isL then 1 else 0) + 0)]? =
              some (SyncAct.contrib oBar10 1, ((k * (N - 1) + (m + 1) : Nat) : ℤ), R (k * N + (m + 1)) + 725) := by
            rw [ht, wg2Prog_get_tile hk hjlt, wg2Tile_get_inner hm1 (by cases isL <;> simp)]; cases isL <;> rfl
          exact nl_same_thread hgetC (by cases isL <;> simp at hidx hidx2 ⊢ <;> omega) (by omega)
        · have hmEq : m + 1 = N - 1 := by omega
          have hk1 : k + 1 < T := by
            by_contra hc; have : T ≤ k + 1 := by omega
            have : T * (N - 1) ≤ (k + 1) * (N - 1) := Nat.mul_le_mul_right _ this
            rw [Nat.add_mul, one_mul] at this; omega
          have hgetC : ((allThreadsR T N)[t.1]'t.2)[3 + (k + 1) * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + 0 * (8 + if isL then 1 else 0) + 0)]? =
              some (SyncAct.contrib oBar10 1, (((k + 1) * (N - 1) + 0 : Nat) : ℤ), R ((k + 1) * N + 0) + 725) := by
            rw [ht, wg2Prog_get_tile hk1 (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega),
                wg2Tile_get_inner (by omega) (by cases isL <;> simp)]; cases isL <;> rfl
          have hltC : i < 3 + (k + 1) * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + 0 * (8 + if isL then 1 else 0) + 0) := by
            rw [Nat.add_mul, one_mul]; omega
          have heqN : (((k + 1) * (N - 1) + 0 : Nat) : ℤ) = ((k * (N - 1) + m : Nat) : ℤ) + 1 := by
            rw [Nat.add_mul, one_mul]; omega
          exact nl_same_thread hgetC hltC heqN
      · have := phases_oWg_le1 T N 2 idx; omega
    · clear htile hget; rw [hheadLen] at hge2 htail
      let j2 := j - ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0))
      have hcls := wg2Tile_tail_wait_classify (isLW := isLW) (isTMA := isTMA) (N := N) (k := k) (j2 := j2) hwa htail
      rcases hcls with ⟨hj2eq, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hj2eq, rfl, rfl⟩ | ⟨rfl, hj2eq, rfl, rfl⟩
      · -- tail 1: oVtFull bL, 1 hop via tail 4 contrib oVtEmpty
        rw [(phases_oStage (T := T) (N := N) (by omega : (k * N + (N - 1)) % 2 < 2)).2.2.2.2.1] at hph
        have hb2 : k * N + (N - 1) + 2 < T * N := b_add_2_lt_of_stage hph
        have hVtE : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 4)]? =
            some (SyncAct.contrib (oVtEmpty ((k * N + (N - 1)) % 2)) 1, (((k * N + (N - 1)) / 2 : Nat) : ℤ), R (k * N + (N - 1)) + 720) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega), wg2Tile_get_tail]; rfl
        exact nl_via_VtEmpty_to_VtFull hN hb2 (by dsimp only [j2] at hj2eq; omega) hVtE
      · have := phases_oWg_le1 T N 2 (2 * (k * N + (N - 1)) + 1); omega
      · -- tail 6: oBar1 (2*k), same thread tail 7 contrib oBar1 (2*k+1)
        have hgetC : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 7)]? =
            some (SyncAct.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 780) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega), wg2Tile_get_tail]; rfl
        exact nl_same_thread hgetC (by dsimp only [j2] at hj2eq; omega) (by omega)
      · -- tail 9 (isLW=true): oBar1 (2*k+1), same thread tile k+1 tail 5 contrib oBar1 (2*(k+1))
        rw [phases_oBar1] at hph
        have hk1 : k + 1 < T := by omega
        have hgetC : ((allThreadsR T N)[t.1]'t.2)[3 + (k + 1) * Lwg2 isL true isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 5)]? =
            some (SyncAct.contrib oBar1 1, ((2 * (k + 1) : Nat) : ℤ), R ((k + 1) * N + (N - 1)) + 750) := by
          rw [ht, wg2Prog_get_tile hk1 (by unfold Lwg2; cases isL <;> cases isTMA <;> simp <;> omega), wg2Tile_get_tail]; rfl
        have hltC : i < 3 + (k + 1) * Lwg2 isL true isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 5) := by
          rw [Nat.add_mul, one_mul]; omega
        exact nl_same_thread hgetC hltC (by omega)

theorem fwd2D_noLapping {T N : Nat} (hN : 1 ≤ N) :
    (fwd2DModel T N).NoLapping (fwd2DPlan T N) := by
  intro o w hw hph
  rcases w with ⟨t, i⟩
  have hact : ∃ a n rk, ((allThreadsR T N)[t.1]'t.2)[i]? = some (a, n, rk) ∧
      (a = .waitParity o (parNat n) ∨ a = .waitRound o) ∧ (fwd2DPlan T N).num (t, i) = n := by
    rcases SyncModel.waitObj?_eq.1 hw with ⟨p, hwp⟩ | hwr
    · simp only [SyncModel.actAt, SyncModel.act, fwd2DModel, List.getElem?_map] at hwp
      match hg : ((allThreadsR T N)[t.1]'t.2)[i]? with
      | none => simp [hg] at hwp
      | some (a, n, rk) =>
        simp [hg] at hwp; subst hwp
        have hp : (p : ℤ) = n % 2 := parityBitOk_allThreadsR T N t _ (List.mem_of_getElem? hg) o p rfl
        have hp' : p = parNat n := by unfold parNat; omega
        exact ⟨.waitParity o p, n, rk, rfl, Or.inl (by rw [hp']), by simp [fwd2DPlan, hg]⟩
    · simp only [SyncModel.actAt, SyncModel.act, fwd2DModel, List.getElem?_map] at hwr
      match hg : ((allThreadsR T N)[t.1]'t.2)[i]? with
      | none => simp [hg] at hwr
      | some (a, n, rk) =>
        simp [hg] at hwr; subst hwr
        exact ⟨.waitRound o, n, rk, rfl, Or.inr rfl, by simp [fwd2DPlan, hg]⟩
  obtain ⟨a, n, rk, hi, hwa, hnum⟩ := hact
  rw [hnum] at hph ⊢
  rcases classify_thread T N t with ht | ht | ht | ⟨isL, ht⟩ | ⟨isL, isLW, isTMA, ht⟩ | ⟨k, _, ht⟩
  · exact nl_prod0 hN ht hi hwa hph
  · exact nl_prodW0 hN ht hi hwa hph
  · exact nl_prodRest hN ht hi hwa hph
  · exact nl_wg1 hN ht hi hwa hph
  · exact nl_wg2 hN ht hi hwa hph
  · rcases ht with h | h | h | ⟨m, _, h | h⟩ <;> rw [h] at hi <;> (
      have : i = 0 ∨ i = 1 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
      rcases this with rfl | rfl <;> simp [actWaitP, actContrib] at hi <;>
        rcases hi with ⟨rfl, rfl, rfl⟩ <;> (rcases hwa with h' | h' <;> cases h') <;>
        exact absurd (Int.ofNat_lt.mp hph) (Nat.not_lt.mpr (phases_oCopy_le1 T N _)))

end NoLappingSec
/-! ## 11. `NoEarlyArrival`, `deadlockFree_hb` / `terminates_hb` & Master `Fwd2D` Theorems -/

section NoEarlyArrivalSec

-- Direct `prod0Prog` indexing at `prod0IssueBase` and `prod0ProcBase` (reuses `prod0IssueBase_lt_procBase` & `prod0ProcBase_lt_issueBase2`)
private theorem prod0Prog_get_waitVEmpty {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    ∃ rk, (prod0Prog T N)[prod0IssueBase N b]? = some (actWaitP (oVEmpty (b % 2)) ((b / 2 : Nat) - 1) rk) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  unfold prod0IssueBase
  by_cases hm0 : b % N = 0
  · simp only [hm0, ↓reduceIte]
    have hbe : (b / N) * N = b := by omega
    refine ⟨R b + 10, ?_⟩
    rw [show 2 + (b / N) * Lprod0 N = 2 + (b / N) * Lprod0 N + 0 by omega,
        prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]
    simp [hbe]
  · simp only [hm0, ↓reduceIte]
    let m0 := b % N - 1
    have hm0' : m0 < N - 1 := by omega
    have hbe : (b / N) * N + m0 + 1 = b := by omega
    have hjlt : 11 + m0 * 12 + 0 < Lprod0 N := by
      unfold Lprod0; have : (m0 + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm0'
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨R ((b / N) * N + m0) + 150, ?_⟩
    rw [show 2 + (b / N) * Lprod0 N + (11 + m0 * 12) = 2 + (b / N) * Lprod0 N + (11 + m0 * 12 + 0) by omega,
        prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm0' (by omega)]
    simp [hbe]

private theorem prod0Prog_get_waitVFull {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    (prod0Prog T N)[prod0ProcBase N b]? = some (actWaitP (oVFull (b % 2)) (b / 2 : Nat) (R b + 300)) := by
  have hk : b / N < T := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hm : b % N < N := Nat.mod_lt b (by omega)
  have hbm : (b / N) * N + b % N = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b N
  unfold prod0ProcBase
  by_cases hmlt : b % N < N - 1
  · simp only [hmlt, ↓reduceIte]
    have hjlt : 11 + (b % N) * 12 + 6 < Lprod0 N := by
      unfold Lprod0; have : (b % N + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hmlt
      rw [Nat.add_mul, one_mul] at this; omega
    rw [prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hmlt (by omega)]; simp [hbm]
  · simp only [hmlt, ↓reduceIte]
    have hbe : (b / N) * N + (N - 1) = b := by omega
    rw [show 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12) = 2 + (b / N) * Lprod0 N + (11 + (N - 1) * 12 + 0) by omega,
        prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]; simp [hbe]

theorem tProd0_barO_to_VtFull_tail {T N k : Nat} (hk : k < T) :
    let iBO := 2 + k * Lprod0 N + 10
    let iVt := 2 + k * Lprod0 N + (11 + (N - 1) * 12 + 2)
    let bL := k * N + (N - 1)
    (fwd2DModel T N).waitObj? (tProd0 T N, iBO) = some oBarO ∧
    (fwd2DPlan T N).num (tProd0 T N, iBO) = (k : ℤ) - 1 ∧
    (fwd2DModel T N).contribObj? (tProd0 T N, iVt) = some (oVtFull (bL % 2)) ∧
    (fwd2DPlan T N).num (tProd0 T N, iVt) = (bL / 2 : Nat) ∧
    (fwd2DModel T N).Before (fwd2DPlan T N) (tProd0 T N, iBO) (tProd0 T N, iVt) := by
  have hBO : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 10]? =
      some (actWaitP oBarO ((k : ℤ) - 1) (R (k * N) + 120)) := by
    rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
  have hVt : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + (11 + (N - 1) * 12 + 2)]? =
      some (actContrib (oVtFull ((k * N + (N - 1)) % 2)) 1 ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 450)) := by
    rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]; rfl
  have ⟨wBO, nBO, _⟩ := waitP_of_getElem? hBO
  have ⟨cVt, nVt, lVt⟩ := contrib_of_getElem? hVt
  exact ⟨wBO, nBO, cVt, nVt, before_of_prog_lt (by omega) lVt⟩

theorem tWg1L_QFull_to_bar8 {T N k : Nat} (hk : k < T) :
    let iQ := 4 + k * Lwg1 true N + 0
    let iB8 := 4 + k * Lwg1 true N + (5 + (N - 1) * 11 + 0)
    (fwd2DModel T N).waitObj? (tWg1L T N, iQ) = some oQFull ∧
    (fwd2DPlan T N).num (tWg1L T N, iQ) = (k : ℤ) ∧
    (fwd2DModel T N).contribObj? (tWg1L T N, iB8) = some oBar8 ∧
    (fwd2DPlan T N).num (tWg1L T N, iB8) = ((k + 1 : Nat) : ℤ) ∧
    (fwd2DModel T N).Before (fwd2DPlan T N) (tWg1L T N, iQ) (tWg1L T N, iB8) := by
  have hQ : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + k * Lwg1 true N + 0]? =
      some (actWaitP oQFull (k : ℤ) (R (k * N) + 510)) := by
    rw [prog_tWg1L, wg1Prog_get_tile hk (by unfold Lwg1; simp), wg1Tile_get_head (by simp)]; rfl
  have hB8 : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + k * Lwg1 true N + (5 + (N - 1) * 11 + 0)]? =
      some (actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R (k * N + (N - 1)) + 600)) := by
    rw [prog_tWg1L, wg1Prog_get_tile hk (by unfold Lwg1; simp; omega)]
    have h := wg1Tile_get_tail (isL := true) (N := N) (k := k) (j := 0)
    simp only [ite_true] at h; rw [h]; rfl
  have ⟨wQ, nQ, _⟩ := waitP_of_getElem? hQ
  have ⟨cB8, nB8, lB8⟩ := contrib_of_getElem? hB8
  exact ⟨wQ, nQ, cB8, nB8, before_of_prog_lt (by omega) lB8⟩

theorem tWg1L_inner_to_bar10 {T N k m : Nat} (hk : k < T) (hm : m < N - 1) :
    let base := 4 + k * Lwg1 true N + (5 + m * 11)
    let b := k * N + m; let bn := b + 1; let rBar : ℤ := (k * (N - 1) + m : Nat)
    (fwd2DModel T N).waitObj? (tWg1L T N, base + 0) = some (oKFull (bn % 2)) ∧
    (fwd2DPlan T N).num (tWg1L T N, base + 0) = (bn / 2 : Nat) ∧
    (fwd2DModel T N).waitObj? (tWg1L T N, base + 2) = some oBar9 ∧
    (fwd2DPlan T N).num (tWg1L T N, base + 2) = rBar ∧
    (fwd2DModel T N).waitObj? (tWg1L T N, base + 4) = some (oVtFull (b % 2)) ∧
    (fwd2DPlan T N).num (tWg1L T N, base + 4) = (b / 2 : Nat) ∧
    (fwd2DModel T N).contribObj? (tWg1L T N, base + 6) = some oBar10 ∧
    (fwd2DPlan T N).num (tWg1L T N, base + 6) = rBar ∧
    base + 6 < ((fwd2DModel T N).prog (tWg1L T N)).length := by
  have hjlt : 5 + m * 11 + 6 < Lwg1 true N := by
    unfold Lwg1; simp only [ite_true]
    have : (m + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm
    rw [Nat.add_mul, one_mul] at this; omega
  have h0 : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + k * Lwg1 true N + (5 + m * 11) + 0]? =
      some (actWaitP (oKFull ((k * N + m + 1) % 2)) ((k * N + m + 1) / 2 : Nat) (R (k * N + m) + 610)) := by
    rw [show 4 + k * Lwg1 true N + (5 + m * 11) + 0 = 4 + k * Lwg1 true N + (5 + m * 11 + 0) by omega,
        prog_tWg1L, wg1Prog_get_tile hk (by omega)]
    have h := wg1Tile_get_inner (isL := true) (N := N) (k := k) (m := m) (j := 0) hm (by omega)
    simp only [ite_true] at h; rw [h]; rfl
  have h2 : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + k * Lwg1 true N + (5 + m * 11) + 2]? =
      some (.waitRound oBar9, ((k * (N - 1) + m : Nat) : ℤ), R (k * N + m) + 630) := by
    rw [show 4 + k * Lwg1 true N + (5 + m * 11) + 2 = 4 + k * Lwg1 true N + (5 + m * 11 + 2) by omega,
        prog_tWg1L, wg1Prog_get_tile hk (by omega)]
    have h := wg1Tile_get_inner (isL := true) (N := N) (k := k) (m := m) (j := 2) hm (by omega)
    simp only [ite_true] at h; rw [h]; rfl
  have h4 : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + k * Lwg1 true N + (5 + m * 11) + 4]? =
      some (actWaitP (oVtFull ((k * N + m) % 2)) ((k * N + m) / 2 : Nat) (R (k * N + m) + 670)) := by
    rw [show 4 + k * Lwg1 true N + (5 + m * 11) + 4 = 4 + k * Lwg1 true N + (5 + m * 11 + 4) by omega,
        prog_tWg1L, wg1Prog_get_tile hk (by omega)]
    have h := wg1Tile_get_inner (isL := true) (N := N) (k := k) (m := m) (j := 4) hm (by omega)
    simp only [ite_true] at h; rw [h]; rfl
  have h6 : ((allThreadsR T N)[(tWg1L T N).1]'(tWg1L T N).2)[4 + k * Lwg1 true N + (5 + m * 11) + 6]? =
      some (actContrib oBar10 1 ((k * (N - 1) + m : Nat) : ℤ) (R (k * N + m) + 720)) := by
    rw [show 4 + k * Lwg1 true N + (5 + m * 11) + 6 = 4 + k * Lwg1 true N + (5 + m * 11 + 6) by omega,
        prog_tWg1L, wg1Prog_get_tile hk hjlt]
    have h := wg1Tile_get_inner (isL := true) (N := N) (k := k) (m := m) (j := 6) hm (by omega)
    simp only [ite_true] at h; rw [h]; rfl
  have ⟨w0, n0, _⟩ := waitP_of_getElem? h0
  have ⟨w2, n2, _⟩ := waitR_of_getElem? h2
  have ⟨w4, n4, _⟩ := waitP_of_getElem? h4
  have ⟨c6, n6, l6⟩ := contrib_of_getElem? h6
  exact ⟨w0, n0, w2, n2, w4, n4, c6, n6, l6⟩

theorem tWg2L_bar10_to_bar9 {T N k m : Nat} (hk : k < T) (hm : m < N - 1) :
    let base := 3 + k * Lwg2 true false false N + (5 + m * 9)
    let rBar : ℤ := (k * (N - 1) + m : Nat)
    (fwd2DModel T N).waitObj? (tWg2L T N, base + 1) = some oBar10 ∧
    (fwd2DPlan T N).num (tWg2L T N, base + 1) = rBar ∧
    (fwd2DModel T N).contribObj? (tWg2L T N, base + 4) = some oBar9 ∧
    (fwd2DPlan T N).num (tWg2L T N, base + 4) = rBar + 1 ∧
    (fwd2DModel T N).Before (fwd2DPlan T N) (tWg2L T N, base + 1) (tWg2L T N, base + 4) := by
  have hjlt : 5 + m * 9 + 4 < Lwg2 true false false N := by
    unfold Lwg2; simp only [Bool.false_eq_true, ite_false, ite_true]
    have : (m + 1) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hm
    rw [Nat.add_mul, one_mul] at this; omega
  have h1 : ((allThreadsR T N)[(tWg2L T N).1]'(tWg2L T N).2)[3 + k * Lwg2 true false false N + (5 + m * 9) + 1]? =
      some (.waitRound oBar10, ((k * (N - 1) + m : Nat) : ℤ), R (k * N + m) + 735) := by
    rw [show 3 + k * Lwg2 true false false N + (5 + m * 9) + 1 = 3 + k * Lwg2 true false false N + (5 + m * 9 + 1) by omega,
        prog_tWg2L, wg2Prog_get_tile hk (by omega)]
    have h := wg2Tile_get_inner (isL := true) (isLW := false) (isTMA := false) (N := N) (k := k) (m := m) (j := 1) hm (by omega)
    simp only [ite_true] at h; rw [h]; rfl
  have h4 : ((allThreadsR T N)[(tWg2L T N).1]'(tWg2L T N).2)[3 + k * Lwg2 true false false N + (5 + m * 9) + 4]? =
      some (actContrib oBar9 1 (((k * (N - 1) + m : Nat) : ℤ) + 1) (R (k * N + m) + 810)) := by
    rw [show 3 + k * Lwg2 true false false N + (5 + m * 9) + 4 = 3 + k * Lwg2 true false false N + (5 + m * 9 + 4) by omega,
        prog_tWg2L, wg2Prog_get_tile hk hjlt]
    have h := wg2Tile_get_inner (isL := true) (isLW := false) (isTMA := false) (N := N) (k := k) (m := m) (j := 4) hm (by omega)
    simp only [ite_true] at h; rw [h]; rfl
  have ⟨w1, n1, _⟩ := waitR_of_getElem? h1
  have ⟨c4, n4, l4⟩ := contrib_of_getElem? h4
  exact ⟨w1, n1, c4, n4, before_of_prog_lt (by omega) l4⟩

-- Reusable `NoEarlyArrival` chains
private theorem nea_to_VtFull {T N b : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {iW iC : Nat}
    (hN : 1 ≤ N) (hb2 : 2 ≤ b) (hb : b < T * N) (hlt : iW < iC)
    (hx : (fwd2DModel T N).contribObj? x = some (oVtFull (b % 2)))
    (hnx : (fwd2DPlan T N).num x = ((b / 2 : Nat) : ℤ) - 1)
    (hW : ((allThreadsR T N)[t.1]'t.2)[iW]? = some (actWaitP (oVtEmpty (b % 2)) ((b / 2 : Nat) - 1) (R b + 320)))
    (hClt : iC < ((fwd2DModel T N).prog t).length) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, iC) := by
  obtain ⟨iV, iVE, hVlt, lVE, wV, nV, cVE, nVE⟩ := tWg1L_Vt_step (T := T) (N := N) hN (by omega : b - 2 < T * N)
  have ⟨wW, nW, _⟩ := waitP_of_getElem? hW
  have hmod : (b - 2) % 2 = b % 2 := by omega
  have hdiv : (((b - 2) / 2 : Nat) : ℤ) = (b / 2 : Nat) - 1 := by omega
  exact before_trans (before_of_phase hx (by rw [wV, hmod]) (by rw [hnx, nV, hdiv]))
    (before_trans (before_of_prog_lt hVlt lVE)
      (before_trans (before_of_phase (by rw [cVE, hmod]) wW (by rw [nVE, nW, hdiv]))
        (before_of_prog_lt hlt hClt)))

private theorem nea_to_VtEmpty_direct {T N b : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {iW iC rk : Nat}
    (hN : 1 ≤ N) (hb : b < T * N) (hlt : iW < iC)
    (hx : (fwd2DModel T N).contribObj? x = some (oVtEmpty (b % 2)))
    (hnx : (fwd2DPlan T N).num x = ((b / 2 : Nat) : ℤ) - 1)
    (hW : ((allThreadsR T N)[t.1]'t.2)[iW]? = some (actWaitP (oVtFull (b % 2)) (b / 2 : Nat) rk))
    (hClt : iC < ((fwd2DModel T N).prog t).length) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, iC) := by
  have ⟨_, _, wVE, nVE, cVF, nVF, _, _, _, _, lP⟩ := tProd0_proc_at (T := T) (N := N) hN hb
  have ⟨wW, nW, _⟩ := waitP_of_getElem? hW
  exact before_trans (before_of_phase hx wVE (by rw [hnx, nVE]))
    (before_trans (before_of_prog_lt (by omega) (by omega))
      (before_trans (before_of_phase cVF wW (by rw [nVF, nW]))
        (before_of_prog_lt hlt hClt)))

private theorem nea_to_KEmpty_direct {T N b : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {iW iC rk : Nat}
    (hN : 1 ≤ N) (hb : b < T * N) (hlt : iW < iC)
    (hx : (fwd2DModel T N).contribObj? x = some (oKEmpty (b % 2)))
    (hnx : (fwd2DPlan T N).num x = ((b / 2 : Nat) : ℤ) - 1)
    (hW : ((allThreadsR T N)[t.1]'t.2)[iW]? = some (actWaitP (oKFull (b % 2)) (b / 2 : Nat) rk))
    (hClt : iC < ((fwd2DModel T N).prog t).length) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, iC) := by
  have ⟨_, _, wKE, nKE, cKF, nKF, lIss⟩ := tProd0_issue_at (T := T) (N := N) hN hb
  have ⟨wW, nW, _⟩ := waitP_of_getElem? hW
  exact before_trans (before_of_phase hx wKE (by rw [hnx, nKE]))
    (before_trans (before_of_prog_lt (by omega) lIss)
      (before_trans (before_of_phase cKF wW (by rw [nKF, nW]))
        (before_of_prog_lt hlt hClt)))

private theorem nea_to_Bar8_wg {T N k : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {iW iC : Nat}
    (hk : k < T) (hlt : iW < iC)
    (hx : (fwd2DModel T N).contribObj? x = some oBar8)
    (hnx : (fwd2DPlan T N).num x = (k : ℤ))
    (hW : ((allThreadsR T N)[t.1]'t.2)[iW]? = some (actWaitP oQFull (k : ℤ) (R (k * N) + 510)))
    (hClt : iC < ((fwd2DModel T N).prog t).length) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, iC) := by
  have ⟨wB8, nB8, cQ, nQ, hBef⟩ := tProd0_bar8_to_QFull (T := T) (N := N) hk
  have ⟨wQ, nWQ, _⟩ := waitP_of_getElem? hW
  exact before_trans (before_of_phase hx wB8 (by rw [hnx, nB8]))
    (before_trans hBef
      (before_trans (before_of_phase cQ wQ (by rw [nQ, nWQ]))
        (before_of_prog_lt hlt hClt)))

private theorem nea_to_Bar1_even {T N k : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {iW iC : Nat}
    (hk1 : 1 ≤ k) (hk : k < T) (hlt : iW < iC)
    (hx : (fwd2DModel T N).contribObj? x = some oBar1)
    (hnx : (fwd2DPlan T N).num x = ((2 * k : Nat) : ℤ) - 1)
    (hW : ((allThreadsR T N)[t.1]'t.2)[iW]? =
      some (actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)))
    (hClt : iC < ((fwd2DModel T N).prog t).length) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, iC) := by
  have ⟨_, _, wB1, nB1, cBO, nBO, lBO⟩ := tWg2S_tail_barO (T := T) (N := N) (k := k - 1) (by omega)
  have ⟨wBO, nWBO, cVt, nCVt, hP⟩ := tProd0_barO_to_VtFull_tail (T := T) (N := N) hk
  have ⟨wVt, nWVt, _⟩ := waitP_of_getElem? hW
  exact before_trans (before_of_phase hx wB1 (by rw [hnx, nB1]; omega))
    (before_trans (before_of_prog_lt (by omega) lBO)
      (before_trans (before_of_phase cBO wBO (by rw [nBO, nWBO]; omega))
        (before_trans hP
          (before_trans (before_of_phase cVt wVt (by rw [nCVt, nWVt]))
            (before_of_prog_lt hlt hClt)))))

-- Predecessor `waitRound oBar2 (b - 1)` in `prod0`, `prodW0`, `prodRest`
private theorem prod0_waitBar2_pred {T N k m : Nat} (hN : 1 ≤ N) (hk : k < T) (hm : m < N) (hpos : 0 < k * N + m) :
    ∃ i', (prod0Prog T N)[i']? = some (.waitRound oBar2, ((k * N + m : Nat) : ℤ) - 1, R (k * N + m - 1) + 470) ∧
      (m < N - 1 → i' < 2 + k * Lprod0 N + (11 + m * 12 + 9)) ∧
      (m = N - 1 → i' < 2 + k * Lprod0 N + (11 + (N - 1) * 12 + 3)) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hk1 : 1 ≤ k := by by_contra hc; have hk0 : k = 0 := by omega
                           rw [hk0] at hpos; simp at hpos
    have hbe : (k - 1) * N + (N - 1) = k * N - 1 := by
      have : (k - 1 + 1) * N = k * N := by congr 1; omega
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨2 + (k - 1) * Lprod0 N + (11 + (N - 1) * 12 + 4), ?_, ?_, ?_⟩
    · rw [prod0Prog_get_tile (by omega) (by unfold Lprod0; omega), prod0Tile_get_tail]
      simp [hbe, show (((k * N - 1 : Nat) : ℤ)) = ((k * N + 0 : Nat) : ℤ) - 1 by omega]
    · intro _; have : (k - 1 + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at this ⊢; omega
    · intro _; have : (k - 1 + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at this ⊢; omega
  · have hm' : m - 1 < N - 1 := by omega
    have hjlt : 11 + (m - 1) * 12 + 10 < Lprod0 N := by
      unfold Lprod0; have : (m - 1 + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm'
      rw [Nat.add_mul, one_mul] at this; omega
    have hbe : k * N + (m - 1) = k * N + m - 1 := by omega
    refine ⟨2 + k * Lprod0 N + (11 + (m - 1) * 12 + 10), ?_, fun _ => by omega, fun h => ?_⟩
    · rw [prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm' (by omega)]
      simp [hbe, show (((k * N + m - 1 : Nat) : ℤ)) = ((k * N + m : Nat) : ℤ) - 1 by omega]
    · have : (m - 1 + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm'
      rw [Nat.add_mul, one_mul] at this; omega

private theorem prodW0_waitBar2_pred {T N k m : Nat} (hN : 1 ≤ N) (hk : k < T) (hm : m < N) (hpos : 0 < k * N + m) :
    ∃ i', (prodW0Prog T N)[i']? = some (.waitRound oBar2, ((k * N + m : Nat) : ℤ) - 1, R (k * N + m - 1) + 470) ∧
      (m < N - 1 → i' < 2 + k * LprodW0 N + (3 + m * 5 + 3)) ∧
      (m = N - 1 → i' < 2 + k * LprodW0 N + (3 + (N - 1) * 5 + 3)) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hk1 : 1 ≤ k := by by_contra hc; have hk0 : k = 0 := by omega
                           rw [hk0] at hpos; simp at hpos
    have hbe : (k - 1) * N + (N - 1) = k * N - 1 := by
      have : (k - 1 + 1) * N = k * N := by congr 1; omega
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨2 + (k - 1) * LprodW0 N + (3 + (N - 1) * 5 + 4), ?_, ?_, ?_⟩
    · rw [prodW0Prog_get_tile (by omega) (by unfold LprodW0; omega), prodW0Tile_get_tail]
      simp [hbe, show (((k * N - 1 : Nat) : ℤ)) = ((k * N + 0 : Nat) : ℤ) - 1 by omega]
    · intro _; have : (k - 1 + 1) * LprodW0 N ≤ k * LprodW0 N := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; unfold LprodW0 at this ⊢; omega
    · intro _; have : (k - 1 + 1) * LprodW0 N ≤ k * LprodW0 N := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; unfold LprodW0 at this ⊢; omega
  · have hm' : m - 1 < N - 1 := by omega
    have hjlt : 3 + (m - 1) * 5 + 4 < LprodW0 N := by
      unfold LprodW0; have : (m - 1 + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm'
      rw [Nat.add_mul, one_mul] at this; omega
    have hbe : k * N + (m - 1) = k * N + m - 1 := by omega
    refine ⟨2 + k * LprodW0 N + (3 + (m - 1) * 5 + 4), ?_, fun _ => by omega, fun h => ?_⟩
    · rw [prodW0Prog_get_tile hk hjlt, prodW0Tile_get_inner hm' (by omega)]
      simp [hbe, show (((k * N + m - 1 : Nat) : ℤ)) = ((k * N + m : Nat) : ℤ) - 1 by omega]
    · have : (m - 1 + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm'
      rw [Nat.add_mul, one_mul] at this; omega

private theorem prodRest_waitBar2_pred {T N k m : Nat} (hN : 1 ≤ N) (hk : k < T) (hm : m < N) (hpos : 0 < k * N + m) :
    ∃ i', (prodRestProg T N)[i']? = some (.waitRound oBar2, ((k * N + m : Nat) : ℤ) - 1, R (k * N + m - 1) + 470) ∧
      (m < N - 1 → i' < 2 + k * LprodRest N + (1 + m * 5 + 3)) ∧
      (m = N - 1 → i' < 2 + k * LprodRest N + (1 + (N - 1) * 5 + 3)) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hk1 : 1 ≤ k := by by_contra hc; have hk0 : k = 0 := by omega
                           rw [hk0] at hpos; simp at hpos
    have hbe : (k - 1) * N + (N - 1) = k * N - 1 := by
      have : (k - 1 + 1) * N = k * N := by congr 1; omega
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨2 + (k - 1) * LprodRest N + (1 + (N - 1) * 5 + 4), ?_, ?_, ?_⟩
    · rw [prodRestProg_get_tile (by omega) (by unfold LprodRest; omega), prodRestTile_get_tail]
      simp [hbe, show (((k * N - 1 : Nat) : ℤ)) = ((k * N + 0 : Nat) : ℤ) - 1 by omega]
    · intro _; have : (k - 1 + 1) * LprodRest N ≤ k * LprodRest N := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; unfold LprodRest at this ⊢; omega
    · intro _; have : (k - 1 + 1) * LprodRest N ≤ k * LprodRest N := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; unfold LprodRest at this ⊢; omega
  · have hm' : m - 1 < N - 1 := by omega
    have hjlt : 1 + (m - 1) * 5 + 4 < LprodRest N := by
      unfold LprodRest; have : (m - 1 + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm'
      rw [Nat.add_mul, one_mul] at this; omega
    have hbe : k * N + (m - 1) = k * N + m - 1 := by omega
    refine ⟨2 + k * LprodRest N + (1 + (m - 1) * 5 + 4), ?_, fun _ => by omega, fun h => ?_⟩
    · rw [prodRestProg_get_tile hk hjlt, prodRestTile_get_inner hm' (by omega)]
      simp [hbe, show (((k * N + m - 1 : Nat) : ℤ)) = ((k * N + m : Nat) : ℤ) - 1 by omega]
    · have : (m - 1 + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm'
      rw [Nat.add_mul, one_mul] at this; omega

-- Per-role `NoEarlyArrival` lemmas (classified on `y`)
private theorem nea_prod0 {T N o amt i : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (hx : (fwd2DModel T N).contribObj? x = some o)
    (hnx_ge : 0 ≤ (fwd2DPlan T N).num x) (hny : n = (fwd2DPlan T N).num x + 1)
    (ht : (allThreadsR T N)[t.1]'t.2 = prod0Prog T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (.contrib o amt, n, rk)) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, i) := by
  have hlti : i < ((fwd2DModel T N).prog t).length := (ev_of_getElem? hi).2.2
  have hpos : 1 ≤ n := by omega
  have hget : (prod0Prog T N)[i]? = some (.contrib o amt, n, rk) := by rw [← ht]; exact hi
  unfold prod0Prog actBarSync at hget
  rcases inv_pre_flatMap_post (fun k _ => len_prod0Tile N k) hget with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
  · simp only [List.length_cons, List.length_nil] at hj2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp at hpre; omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [prod0Tile_eq] at htile
    rcases inv_pre_flatMap_post (L := 12) (fun _ _ => rfl) htile with ⟨hj11, hhead⟩ | ⟨m, hm, j2, hj12, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · simp only [List.length_cons, List.length_nil] at hj11
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hhead <;>
        rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> (try omega)
      · -- j=1: oVFull (k*N%2), k*N ≥ 2, 1 hop via prod0ProcBase N (k*N - 2)
        have hb' : k * N - 2 < T * N := by have := b_lt_TN (N := N) hk (show 0 < N by omega); omega
        have hW := prod0Prog_get_waitVFull (T := T) (N := N) (b := k * N - 2) hN hb'
        rw [← ht] at hW; have ⟨wW, nW, _⟩ := waitP_of_getElem? hW
        have hltW : prod0ProcBase N (k * N - 2) < i := by
          have h1 := prod0ProcBase_lt_issueBase2 (N := N) (b := k * N - 2) hN
          rw [show k * N - 2 + 2 = k * N by omega] at h1
          unfold prod0IssueBase at h1
          rw [Nat.mul_mod_left, Nat.mul_div_cancel k (by omega)] at h1; simp only [↓reduceIte] at h1; omega
        have hmod : (k * N - 2) % 2 = k * N % 2 := by omega
        have hdiv : (((k * N - 2) / 2 : Nat) : ℤ) = (k * N / 2 : Nat) - 1 := by omega
        exact before_trans (before_of_phase hx (by rw [wW, hmod]) (by rw [nW, hdiv]; omega)) (before_of_prog_lt hltW hlti)
      · -- j=4: oKFull (k*N%2), 2 hops via tWg1L (k*N - 2) -> j=3 waitP oKEmpty -> j=4
        have hb' : k * N - 2 < T * N := by have := b_lt_TN (N := N) hk (show 0 < N by omega); omega
        obtain ⟨iK1, iWg1, iKE1, h1, h2, lKE1, wK1, nK1, _, _, cKE1, nKE1⟩ := tWg1L_K_step (T := T) (N := N) hN hb'
        have hW3 : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + 3]? =
            some (actWaitP (oKEmpty (k * N % 2)) ((k * N / 2 : Nat) - 1) (R (k * N) + 40)) := by
          rw [ht, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
        have ⟨w3, n3, _⟩ := waitP_of_getElem? hW3
        have hmod : (k * N - 2) % 2 = k * N % 2 := by omega
        have hdiv : (((k * N - 2) / 2 : Nat) : ℤ) = (k * N / 2 : Nat) - 1 := by omega
        exact before_trans (before_of_phase hx (by rw [wK1, hmod]) (by rw [nK1, hdiv]; omega))
          (before_trans (before_of_prog_lt (by omega) lKE1)
            (before_trans (before_of_phase (by rw [cKE1, hmod]) w3 (by rw [nKE1, n3, hdiv]))
              (before_of_prog_lt (by omega) hlti)))
      · -- j=6: oBar8 k, k ≥ 1, 1 hop via tile k-1 head[7]
        have hW : ((allThreadsR T N)[t.1]'t.2)[2 + (k - 1) * Lprod0 N + 7]? =
            some (.waitRound oBar8, ((k - 1 : Nat) : ℤ), R ((k - 1) * N) + 80) := by
          rw [ht, prod0Prog_get_tile (by omega) (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
        have ⟨w8, n8, _⟩ := waitR_of_getElem? hW
        have hltW : 2 + (k - 1) * Lprod0 N + 7 < i := by
          have : (k - 1 + 1) * Lprod0 N ≤ k * Lprod0 N := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; unfold Lprod0 at hidx this ⊢; omega
        exact before_trans (before_of_phase hx w8 (by rw [n8]; omega)) (before_of_prog_lt hltW hlti)
      · -- j=8: oQFull k, k ≥ 1, 2 hops via tWg1L tile (k-1) -> head[7] waitRound oBar8 k -> head[8]
        have ⟨wQ, nQ, cB8, nB8, hW1⟩ := tWg1L_QFull_to_bar8 (T := T) (N := N) (k := k - 1) (by omega)
        have hW7 : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + 7]? =
            some (.waitRound oBar8, (k : ℤ), R (k * N) + 80) := by
          rw [ht, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
        have ⟨w8, n8, _⟩ := waitR_of_getElem? hW7
        exact before_trans (before_of_phase hx wQ (by rw [nQ]; omega))
          (before_trans hW1
            (before_trans (before_of_phase cB8 w8 (by rw [nB8, n8]; omega))
              (before_of_prog_lt (by omega) hlti)))
    · simp only [List.length_cons, List.length_nil] at hidx2
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 ∨ j2 = 11 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
        rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> (try omega)
      · -- j2=1: oVFull ((k*N+m+1)%2), 1 hop via prod0ProcBase N (k*N+m+1 - 2)
        let bn := k * N + m + 1
        have hb' : bn - 2 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); dsimp only [bn]; omega
        have hW := prod0Prog_get_waitVFull (T := T) (N := N) (b := bn - 2) hN hb'
        rw [← ht] at hW; have ⟨wW, nW, _⟩ := waitP_of_getElem? hW
        have hltW : prod0ProcBase N (bn - 2) < i := by
          have h1 := prod0ProcBase_lt_issueBase2 (N := N) (b := bn - 2) hN
          rw [show bn - 2 + 2 = bn by omega] at h1
          have hdiv : bn / N = k := by
            have : bn = N * k + (m + 1) := by dsimp only [bn]; rw [Nat.mul_comm]; omega
            rw [this, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega)]; omega
          have hrem : bn % N = m + 1 := by
            have : bn = N * k + (m + 1) := by dsimp only [bn]; rw [Nat.mul_comm]; omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          unfold prod0IssueBase at h1; rw [hdiv, hrem] at h1
          simp only [show m + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel] at h1; omega
        have hmod : (bn - 2) % 2 = bn % 2 := by omega
        have hdiv : (((bn - 2) / 2 : Nat) : ℤ) = (bn / 2 : Nat) - 1 := by omega
        exact before_trans (before_of_phase hx (by rw [wW, hmod]) (by rw [nW, hdiv]; omega)) (before_of_prog_lt hltW hlti)
      · -- j2=4: oKFull ((k*N+m+1)%2), 2 hops via tWg1L -> j2=3 waitP oKEmpty -> j2=4
        have hb' : k * N + m + 1 - 2 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); omega
        obtain ⟨iK1, iWg1, iKE1, h1, h2, lKE1, wK1, nK1, _, _, cKE1, nKE1⟩ := tWg1L_K_step (T := T) (N := N) hN hb'
        have hjlt : 11 + m * 12 + 3 < Lprod0 N := by
          unfold Lprod0; have : (m + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hW3 : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + m * 12 + 3)]? =
            some (actWaitP (oKEmpty ((k * N + m + 1) % 2)) (((k * N + m + 1) / 2 : Nat) - 1) (R (k * N + m) + 180)) := by
          rw [ht, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm (by omega)]; rfl
        have ⟨w3, n3, _⟩ := waitP_of_getElem? hW3
        have hmod : (k * N + m + 1 - 2) % 2 = (k * N + m + 1) % 2 := by omega
        have hdiv : (((k * N + m + 1 - 2) / 2 : Nat) : ℤ) = ((k * N + m + 1) / 2 : Nat) - 1 := by omega
        exact before_trans (before_of_phase hx (by rw [wK1, hmod]) (by rw [nK1, hdiv]; omega))
          (before_trans (before_of_prog_lt (by omega) lKE1)
            (before_trans (before_of_phase (by rw [cKE1, hmod]) w3 (by rw [nKE1, n3, hdiv]))
              (before_of_prog_lt (by omega) hlti)))
      · -- j2=8: oVtFull ((k*N+m)%2), 2 hops via nea_to_VtFull
        have hb : k * N + m < T * N := b_lt_TN (N := N) hk (by omega)
        have hjlt : 11 + m * 12 + 7 < Lprod0 N := by
          unfold Lprod0; have : (m + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hW7 : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + m * 12 + 7)]? =
            some (actWaitP (oVtEmpty ((k * N + m) % 2)) (((k * N + m) / 2 : Nat) - 1) (R (k * N + m) + 320)) := by
          rw [ht, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm (by omega)]; rfl
        exact nea_to_VtFull hN (by omega) hb (by omega) hx (by omega) hW7 hlti
      · -- j2=9: oBar2 (k*N+m), 1 hop via prod0_waitBar2_pred
        obtain ⟨iW, hW, hlt1, _⟩ := prod0_waitBar2_pred hN hk (by omega : m < N) (by omega)
        rw [← ht] at hW; have ⟨w2, n2, _⟩ := waitR_of_getElem? hW
        exact before_trans (before_of_phase hx w2 (by rw [n2]; omega)) (before_of_prog_lt (by have := hlt1 hm; omega) hlti)
      · -- j2=11: oVEmpty ((k*N+m)%2), 1 hop via prod0IssueBase N (k*N+m)
        let b := k * N + m
        have hb : b < T * N := b_lt_TN (N := N) hk (by omega)
        obtain ⟨rkW, hW⟩ := prod0Prog_get_waitVEmpty (T := T) (N := N) (b := b) hN hb
        rw [← ht] at hW; have ⟨wW, nW, _⟩ := waitP_of_getElem? hW
        have hltW : prod0IssueBase N b < i := by
          have h1 := prod0IssueBase_lt_procBase (N := N) (b := b) hN
          have hdiv : b / N = k := by
            have : b = N * k + m := by dsimp only [b]; rw [Nat.mul_comm]
            rw [this, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega)]; omega
          have hrem : b % N = m := by
            have : b = N * k + m := by dsimp only [b]; rw [Nat.mul_comm]
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          unfold prod0ProcBase at h1; rw [hdiv, hrem] at h1; simp only [hm, ↓reduceIte] at h1; omega
        exact before_trans (before_of_phase hx wW (by rw [nW]; omega)) (before_of_prog_lt hltW hlti)
    · simp only [List.length_cons, List.length_nil] at hge2 htail
      let j2 := j - (11 + (N - 1) * 12)
      have hj2 : j2 < 6 := by dsimp only [j2]; unfold Lprod0 at hj; omega
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 := by omega
      rcases this with h0|h0|h0|h0|h0|h0 <;> rw [show j - (11 + (N - 1) * 12) = j2 from rfl, h0] at htail <;>
        simp [actWaitP, actContrib] at htail <;> rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> (try omega)
      · -- tail 2: oVtFull bL
        have hb : k * N + (N - 1) < T * N := b_lt_TN (N := N) hk (by omega)
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[2 + k * Lprod0 N + (11 + (N - 1) * 12 + 1)]? =
            some (actWaitP (oVtEmpty ((k * N + (N - 1)) % 2)) (((k * N + (N - 1)) / 2 : Nat) - 1) (R (k * N + (N - 1)) + 320)) := by
          rw [ht, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_tail]; rfl
        exact nea_to_VtFull hN (by omega) hb (by dsimp only [j2] at h0; omega) hx (by omega) hW1 hlti
      · -- tail 3: oBar2 bL
        obtain ⟨iW, hW, _, hlt2⟩ := prod0_waitBar2_pred hN hk (by omega : N - 1 < N) (by omega)
        rw [← ht] at hW; have ⟨w2, n2, _⟩ := waitR_of_getElem? hW
        exact before_trans (before_of_phase hx w2 (by rw [n2]; omega)) (before_of_prog_lt (by have := hlt2 rfl; dsimp only [j2] at h0; omega) hlti)
      · -- tail 5: oVEmpty bL
        let bL := k * N + (N - 1)
        have hb : bL < T * N := b_lt_TN (N := N) hk (by omega)
        obtain ⟨rkW, hW⟩ := prod0Prog_get_waitVEmpty (T := T) (N := N) (b := bL) hN hb
        rw [← ht] at hW; have ⟨wW, nW, _⟩ := waitP_of_getElem? hW
        have hltW : prod0IssueBase N bL < i := by
          have h1 := prod0IssueBase_lt_procBase (N := N) (b := bL) hN
          have hdiv : bL / N = k := by
            have : bL = N * k + (N - 1) := by dsimp only [bL]; rw [Nat.mul_comm]
            rw [this, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega)]; omega
          have hrem : bL % N = N - 1 := by
            have : bL = N * k + (N - 1) := by dsimp only [bL]; rw [Nat.mul_comm]
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          unfold prod0ProcBase at h1; rw [hdiv, hrem] at h1
          simp only [lt_self_iff_false, ↓reduceIte] at h1; dsimp only [j2] at h0; omega
        exact before_trans (before_of_phase hx wW (by rw [nW]; omega)) (before_of_prog_lt hltW hlti)
  · simp only [List.length_cons, List.length_nil] at hge hpost
    let d := i - (2 + T * Lprod0 N)
    have hd : d < 7 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases this with h0|h0|h0|h0|h0|h0|h0 <;> rw [show i - (2 + T * Lprod0 N) = d from rfl, h0] at hpost <;>
      simp [actWaitP] at hpost

private theorem nea_prodW0 {T N o amt i : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (hx : (fwd2DModel T N).contribObj? x = some o)
    (hnx_ge : 0 ≤ (fwd2DPlan T N).num x) (hny : n = (fwd2DPlan T N).num x + 1)
    (ht : (allThreadsR T N)[t.1]'t.2 = prodW0Prog T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (.contrib o amt, n, rk)) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, i) := by
  have hlti : i < ((fwd2DModel T N).prog t).length := (ev_of_getElem? hi).2.2
  have hpos : 1 ≤ n := by omega
  have hget : (prodW0Prog T N)[i]? = some (.contrib o amt, n, rk) := by rw [← ht]; exact hi
  unfold prodW0Prog actBarSync at hget
  rcases inv_pre_flatMap_post (fun k _ => len_prodW0Tile N k) hget with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
  · simp only [List.length_cons, List.length_nil] at hj2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp at hpre; omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [prodW0Tile_eq] at htile
    rcases inv_pre_flatMap_post (L := 5) (fun _ _ => rfl) htile with ⟨hj3, hhead⟩ | ⟨m, hm, j2, hj5, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · simp only [List.length_cons, List.length_nil] at hj3
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl|rfl|rfl <;> simp [actWaitP] at hhead
      rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      have hW : ((allThreadsR T N)[t.1]'t.2)[2 + (k - 1) * LprodW0 N + 1]? =
          some (.waitRound oBar8, ((k - 1 : Nat) : ℤ), R ((k - 1) * N) + 80) := by
        rw [ht, prodW0Prog_get_tile (by omega) (by unfold LprodW0; omega), prodW0Tile_get_head (by omega)]; rfl
      have ⟨w8, n8, _⟩ := waitR_of_getElem? hW
      have hltW : 2 + (k - 1) * LprodW0 N + 1 < i := by
        have : (k - 1 + 1) * LprodW0 N ≤ k * LprodW0 N := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; unfold LprodW0 at hidx this ⊢; omega
      exact before_trans (before_of_phase hx w8 (by rw [n8]; omega)) (before_of_prog_lt hltW hlti)
    · simp only [List.length_cons, List.length_nil] at hidx2
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
        rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · have hb : k * N + m < T * N := b_lt_TN (N := N) hk (by omega)
        have hjlt : 3 + m * 5 + 1 < LprodW0 N := by
          unfold LprodW0; have : (m + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodW0 N + (3 + m * 5 + 1)]? =
            some (actWaitP (oVtEmpty ((k * N + m) % 2)) (((k * N + m) / 2 : Nat) - 1) (R (k * N + m) + 320)) := by
          rw [ht, prodW0Prog_get_tile hk hjlt, prodW0Tile_get_inner hm (by omega)]; rfl
        exact nea_to_VtFull hN (by omega) hb (by omega) hx (by omega) hW1 hlti
      · obtain ⟨iW, hW, hlt1, _⟩ := prodW0_waitBar2_pred hN hk (by omega : m < N) (by omega)
        rw [← ht] at hW; have ⟨w2, n2, _⟩ := waitR_of_getElem? hW
        exact before_trans (before_of_phase hx w2 (by rw [n2]; omega)) (before_of_prog_lt (by have := hlt1 hm; omega) hlti)
    · simp only [List.length_cons, List.length_nil] at hge2 htail
      let j2 := j - (3 + (N - 1) * 5)
      have hj2 : j2 < 5 := by dsimp only [j2]; unfold LprodW0 at hj; omega
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases this with h0|h0|h0|h0|h0 <;> rw [show j - (3 + (N - 1) * 5) = j2 from rfl, h0] at htail <;>
        simp [actWaitP, actContrib] at htail <;> rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · have hb : k * N + (N - 1) < T * N := b_lt_TN (N := N) hk (by omega)
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodW0 N + (3 + (N - 1) * 5 + 1)]? =
            some (actWaitP (oVtEmpty ((k * N + (N - 1)) % 2)) (((k * N + (N - 1)) / 2 : Nat) - 1) (R (k * N + (N - 1)) + 320)) := by
          rw [ht, prodW0Prog_get_tile hk (by unfold LprodW0; omega), prodW0Tile_get_tail]; rfl
        exact nea_to_VtFull hN (by omega) hb (by dsimp only [j2] at h0; omega) hx (by omega) hW1 hlti
      · obtain ⟨iW, hW, _, hlt2⟩ := prodW0_waitBar2_pred hN hk (by omega : N - 1 < N) (by omega)
        rw [← ht] at hW; have ⟨w2, n2, _⟩ := waitR_of_getElem? hW
        exact before_trans (before_of_phase hx w2 (by rw [n2]; omega)) (before_of_prog_lt (by have := hlt2 rfl; dsimp only [j2] at h0; omega) hlti)
  · simp only [List.length_cons, List.length_nil] at hge hpost
    have hd0 : i - (2 + T * LprodW0 N) = 0 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
    rw [hd0] at hpost; simp [actWaitP] at hpost

private theorem nea_prodRest {T N o amt i : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (hx : (fwd2DModel T N).contribObj? x = some o)
    (hnx_ge : 0 ≤ (fwd2DPlan T N).num x) (hny : n = (fwd2DPlan T N).num x + 1)
    (ht : (allThreadsR T N)[t.1]'t.2 = prodRestProg T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (.contrib o amt, n, rk)) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, i) := by
  have hlti : i < ((fwd2DModel T N).prog t).length := (ev_of_getElem? hi).2.2
  have hpos : 1 ≤ n := by omega
  have hget : (prodRestProg T N)[i]? = some (.contrib o amt, n, rk) := by rw [← ht]; exact hi
  unfold prodRestProg actBarSync at hget
  rcases inv_pre_flatMap_post (fun k _ => len_prodRestTile N k) hget with ⟨hj2, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩ | ⟨hge, hpost⟩
  · simp only [List.length_cons, List.length_nil] at hj2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp at hpre; omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [prodRestTile_eq] at htile
    rcases inv_pre_flatMap_post (L := 5) (fun _ _ => rfl) htile with ⟨hj1, hhead⟩ | ⟨m, hm, j2, hj5, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · simp only [List.length_cons, List.length_nil] at hj1
      have hj0 : j = 0 := by omega
      subst hj0; simp [actWaitP] at hhead
    · simp only [List.length_cons, List.length_nil] at hidx2
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
        rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · have hb : k * N + m < T * N := b_lt_TN (N := N) hk (by omega)
        have hjlt : 1 + m * 5 + 1 < LprodRest N := by
          unfold LprodRest; have : (m + 1) * 5 ≤ (N - 1) * 5 := Nat.mul_le_mul_right 5 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodRest N + (1 + m * 5 + 1)]? =
            some (actWaitP (oVtEmpty ((k * N + m) % 2)) (((k * N + m) / 2 : Nat) - 1) (R (k * N + m) + 320)) := by
          rw [ht, prodRestProg_get_tile hk hjlt, prodRestTile_get_inner hm (by omega)]; rfl
        exact nea_to_VtFull hN (by omega) hb (by omega) hx (by omega) hW1 hlti
      · obtain ⟨iW, hW, hlt1, _⟩ := prodRest_waitBar2_pred hN hk (by omega : m < N) (by omega)
        rw [← ht] at hW; have ⟨w2, n2, _⟩ := waitR_of_getElem? hW
        exact before_trans (before_of_phase hx w2 (by rw [n2]; omega)) (before_of_prog_lt (by have := hlt1 hm; omega) hlti)
    · simp only [List.length_cons, List.length_nil] at hge2 htail
      let j2 := j - (1 + (N - 1) * 5)
      have hj2 : j2 < 5 := by dsimp only [j2]; unfold LprodRest at hj; omega
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases this with h0|h0|h0|h0|h0 <;> rw [show j - (1 + (N - 1) * 5) = j2 from rfl, h0] at htail <;>
        simp [actWaitP, actContrib] at htail <;> rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · have hb : k * N + (N - 1) < T * N := b_lt_TN (N := N) hk (by omega)
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[2 + k * LprodRest N + (1 + (N - 1) * 5 + 1)]? =
            some (actWaitP (oVtEmpty ((k * N + (N - 1)) % 2)) (((k * N + (N - 1)) / 2 : Nat) - 1) (R (k * N + (N - 1)) + 320)) := by
          rw [ht, prodRestProg_get_tile hk (by unfold LprodRest; omega), prodRestTile_get_tail]; rfl
        exact nea_to_VtFull hN (by omega) hb (by dsimp only [j2] at h0; omega) hx (by omega) hW1 hlti
      · obtain ⟨iW, hW, _, hlt2⟩ := prodRest_waitBar2_pred hN hk (by omega : N - 1 < N) (by omega)
        rw [← ht] at hW; have ⟨w2, n2, _⟩ := waitR_of_getElem? hW
        exact before_trans (before_of_phase hx w2 (by rw [n2]; omega)) (before_of_prog_lt (by have := hlt2 rfl; dsimp only [j2] at h0; omega) hlti)
  · simp only [List.length_cons, List.length_nil] at hge hpost
    have hd0 : i - (2 + T * LprodRest N) = 0 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hpost; cases hpost
    rw [hd0] at hpost; simp [actWaitP] at hpost

private theorem nea_wg1 {isL : Bool} {T N o amt i : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (hx : (fwd2DModel T N).contribObj? x = some o)
    (hnx_ge : 0 ≤ (fwd2DPlan T N).num x) (hny : n = (fwd2DPlan T N).num x + 1)
    (ht : (allThreadsR T N)[t.1]'t.2 = wg1Prog isL T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (.contrib o amt, n, rk)) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, i) := by
  have hlti : i < ((fwd2DModel T N).prog t).length := (ev_of_getElem? hi).2.2
  have hpos : 1 ≤ n := by omega
  have hget : (wg1Prog isL T N)[i]? = some (.contrib o amt, n, rk) := by rw [← ht]; exact hi
  rw [wg1Prog_eq] at hget
  rcases inv_pre_flatMap (fun k _ => len_wg1Tile isL N k) hget with ⟨hj4, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩
  · simp only [List.length_cons, List.length_nil] at hj4
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp [actContrib] at hpre <;> omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [wg1Tile_eq] at htile
    have hheadLen : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
        , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
        , actContrib (oWg 1 (2 * (k * N))) 1 0 (R (k * N) + 535)
        , actWaitP (oWg 1 (2 * (k * N))) 0 (R (k * N) + 545) ]
        ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
        4 + if isL then 1 else 0 := by cases isL <;> simp
    rcases inv_pre_flatMap_post (L := 10 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp) htile with
      ⟨hjH, hhead⟩ | ⟨m, hm, j2, hjI, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · rw [hheadLen] at hjH
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ (isL = true ∧ j = 4) := by cases isL <;> simp at hjH ⊢ <;> omega
      rcases this with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
      · cases isL <;> simp [actWaitP] at hhead
      · cases isL <;> simp [actWaitP] at hhead
      · cases isL <;> simp [actContrib] at hhead <;> omega
      · cases isL <;> simp [actWaitP] at hhead
      · -- isL=true, j=4: oKEmpty (k*N%2), 2 hops via nea_to_KEmpty_direct
        simp [actContrib] at hhead; rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        have hb : k * N < T * N := by simpa using b_lt_TN (N := N) hk (show 0 < N by omega)
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 true N + 1]? =
            some (actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; simp; omega), wg1Tile_get_head (by simp)]; rfl
        exact nea_to_KEmpty_direct hN hb (by omega) hx (by omega) hW1 hlti
    · clear htile hget; rw [hheadLen] at hidx2
      -- Classify contrib with n ≥ 1 in wg1 inner: j2=1 (oBar9), j2=6 (oBar10), j2=8 (isL=true oKEmpty), last (oVtEmpty)
      have hcase :
          (j2 = 1 ∧ o = oBar9 ∧ n = (k * (N - 1) + m : Nat)) ∨
          (j2 = 6 ∧ o = oBar10 ∧ n = (k * (N - 1) + m : Nat)) ∨
          (isL = true ∧ j2 = 8 ∧ o = oKEmpty ((k * N + m + 1) % 2) ∧ n = ((k * N + m + 1) / 2 : Nat)) ∨
          (j2 = 9 + (if isL then 1 else 0) ∧ o = oVtEmpty ((k * N + m) % 2) ∧ n = ((k * N + m) / 2 : Nat)) := by
        cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at hjI hinner
        · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
            rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;>
            first | omega | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
            rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;>
            first | omega | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hj2eq, rfl, rfl⟩
      · -- j2=1: oBar9 (k*(N-1)+m) ≥ 1, 1 hop via same-thread prev inner waitRound oBar9
        by_cases hm0 : m = 0
        · subst hm0
          have hk1 : 1 ≤ k := by by_contra hc; have hk0 : k = 0 := by omega
                                 rw [hk0] at hpos; simp at hpos
          have hmL : N - 2 < N - 1 := by omega
          have hjlt : (4 + if isL then 1 else 0) + (N - 2) * (10 + if isL then 1 else 0) + 2 < Lwg1 isL N := by
            unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
            · have : (N - 2 + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hmL; rw [Nat.add_mul, one_mul] at this; omega
            · have : (N - 2 + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hmL; rw [Nat.add_mul, one_mul] at this; omega
          have hW : ((allThreadsR T N)[t.1]'t.2)[4 + (k - 1) * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 2) * (10 + if isL then 1 else 0) + 2)]? =
              some (.waitRound oBar9, (((k - 1) * (N - 1) + (N - 2) : Nat) : ℤ), R ((k - 1) * N + (N - 2)) + 630) := by
            rw [ht, wg1Prog_get_tile (by omega) hjlt, wg1Tile_get_inner hmL (by cases isL <;> simp)]; cases isL <;> rfl
          have ⟨w9, n9, _⟩ := waitR_of_getElem? hW
          have hltW : 4 + (k - 1) * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 2) * (10 + if isL then 1 else 0) + 2) < i := by
            have : (k - 1 + 1) * Lwg1 isL N ≤ k * Lwg1 isL N := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          have hreq : (((k - 1) * (N - 1) + (N - 2) : Nat) : ℤ) = ((k * (N - 1) + 0 : Nat) : ℤ) - 1 := by
            have : (k - 1 + 1) * (N - 1) = k * (N - 1) := by congr 1; omega
            rw [Nat.add_mul, one_mul] at this; omega
          exact before_trans (before_of_phase hx w9 (by rw [n9, hreq]; omega)) (before_of_prog_lt hltW hlti)
        · have hm' : m - 1 < N - 1 := by omega
          have hjlt : (4 + if isL then 1 else 0) + (m - 1) * (10 + if isL then 1 else 0) + 2 < Lwg1 isL N := by
            unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
            · have : (m - 1 + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hm'; rw [Nat.add_mul, one_mul] at this; omega
            · have : (m - 1 + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm'; rw [Nat.add_mul, one_mul] at this; omega
          have hW : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (m - 1) * (10 + if isL then 1 else 0) + 2)]? =
              some (.waitRound oBar9, ((k * (N - 1) + (m - 1) : Nat) : ℤ), R (k * N + (m - 1)) + 630) := by
            rw [ht, wg1Prog_get_tile hk hjlt, wg1Tile_get_inner hm' (by cases isL <;> simp)]; cases isL <;> rfl
          have ⟨w9, n9, _⟩ := waitR_of_getElem? hW
          have hltW : 4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (m - 1) * (10 + if isL then 1 else 0) + 2) < i := by
            cases isL <;> simp at hidx hidx2 ⊢ <;> omega
          exact before_trans (before_of_phase hx w9 (by rw [n9]; omega)) (before_of_prog_lt hltW hlti)
      · -- j2=6: oBar10 (k*(N-1)+m) ≥ 1, 2 hops via tWg2L prev inner (oBar10 -> oBar9) -> same thread j2=2 waitRound oBar9
        have hjlt2 : (4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + 2 < Lwg1 isL N := by
          unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
          · have : (m + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hm; rw [Nat.add_mul, one_mul] at this; omega
          · have : (m + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm; rw [Nat.add_mul, one_mul] at this; omega
        have hW9 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + 2)]? =
            some (.waitRound oBar9, ((k * (N - 1) + m : Nat) : ℤ), R (k * N + m) + 630) := by
          rw [ht, wg1Prog_get_tile hk hjlt2, wg1Tile_get_inner hm (by cases isL <;> simp)]; cases isL <;> rfl
        have ⟨w9, n9, _⟩ := waitR_of_getElem? hW9
        by_cases hm0 : m = 0
        · subst hm0
          have hk1 : 1 ≤ k := by by_contra hc; have hk0 : k = 0 := by omega
                                 rw [hk0] at hpos; simp at hpos
          have ⟨w10, n10, c9, nc9, hBef⟩ := tWg2L_bar10_to_bar9 (T := T) (N := N) (k := k - 1) (m := N - 2) (by omega) (by omega)
          have hreq : (((k - 1) * (N - 1) + (N - 2) : Nat) : ℤ) + 1 = ((k * (N - 1) + 0 : Nat) : ℤ) := by
            have : (k - 1 + 1) * (N - 1) = k * (N - 1) := by congr 1; omega
            rw [Nat.add_mul, one_mul] at this; omega
          exact before_trans (before_of_phase hx w10 (by rw [n10]; omega))
            (before_trans hBef
              (before_trans (before_of_phase c9 w9 (by rw [nc9, n9, hreq]))
                (before_of_prog_lt (by omega) hlti)))
        · have ⟨w10, n10, c9, nc9, hBef⟩ := tWg2L_bar10_to_bar9 (T := T) (N := N) (k := k) (m := m - 1) hk (by omega)
          exact before_trans (before_of_phase hx w10 (by rw [n10]; omega))
            (before_trans hBef
              (before_trans (before_of_phase c9 w9 (by rw [nc9, n9]; omega))
                (before_of_prog_lt (by omega) hlti)))
      · -- isL=true, j2=8: oKEmpty ((k*N+m+1)%2), 2 hops via nea_to_KEmpty_direct
        have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); omega
        have hjlt0 : 5 + m * 11 + 0 < Lwg1 true N := by
          unfold Lwg1; simp only [ite_true]
          have : (m + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm
          rw [Nat.add_mul, one_mul] at this; omega
        have hW0 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 true N + (5 + m * 11 + 0)]? =
            some (actWaitP (oKFull ((k * N + m + 1) % 2)) ((k * N + m + 1) / 2 : Nat) (R (k * N + m) + 610)) := by
          rw [ht, wg1Prog_get_tile hk hjlt0]
          have h := wg1Tile_get_inner (isL := true) (N := N) (k := k) (m := m) (j := 0) hm (by omega)
          simp only [ite_true] at h; rw [h]; rfl
        exact nea_to_KEmpty_direct hN hbn (by simp at hidx2; omega) hx (by omega) hW0 hlti
      · -- j2=9+isL: oVtEmpty ((k*N+m)%2), 2 hops via nea_to_VtEmpty_direct
        have hb : k * N + m < T * N := b_lt_TN (N := N) hk (by omega)
        have hjlt4 : (4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + 4 < Lwg1 isL N := by
          unfold Lwg1; cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true]
          · have : (m + 1) * 10 ≤ (N - 1) * 10 := Nat.mul_le_mul_right 10 hm; rw [Nat.add_mul, one_mul] at this; omega
          · have : (m + 1) * 11 ≤ (N - 1) * 11 := Nat.mul_le_mul_right 11 hm; rw [Nat.add_mul, one_mul] at this; omega
        have hW4 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + m * (10 + if isL then 1 else 0) + 4)]? =
            some (actWaitP (oVtFull ((k * N + m) % 2)) ((k * N + m) / 2 : Nat) (R (k * N + m) + 670)) := by
          rw [ht, wg1Prog_get_tile hk hjlt4, wg1Tile_get_inner hm (by cases isL <;> simp)]; cases isL <;> rfl
        exact nea_to_VtEmpty_direct hN hb (by cases isL <;> simp at hj2eq hidx hidx2 ⊢ <;> omega) hx (by omega) hW4 hlti
    · clear htile hget; rw [hheadLen] at hge2 htail
      let j2 := j - ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0))
      have hj2 : j2 < 8 := by dsimp only [j2]; unfold Lwg1 at hj; cases isL <;> simp at hj ⊢ <;> omega
      have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 := by omega
      rcases this with h0|h0|h0|h0|h0|h0|h0|h0 <;>
        rw [show j - ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0)) = j2 from rfl, h0] at htail <;>
        simp [actWaitP, actContrib] at htail <;> rcases htail with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> (try omega)
      · -- tail 0: oBar8 (k+1), 2 hops via nea_to_Bar8_wg
        have hW0 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + 0]? =
            some (actWaitP oQFull (k : ℤ) (R (k * N) + 510)) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega),
              wg1Tile_get_head (by cases isL <;> simp)]; cases isL <;> rfl
        exact nea_to_Bar8_wg hk (by dsimp only [j2] at h0; cases isL <;> simp at h0 hge2 ⊢ <;> omega) hx (by omega) hW0 hlti
      · -- tail 4: oVtEmpty bL, 2 hops via nea_to_VtEmpty_direct
        have hb : k * N + (N - 1) < T * N := b_lt_TN (N := N) hk (by omega)
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 1)]? =
            some (actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega), wg1Tile_get_tail]; rfl
        exact nea_to_VtEmpty_direct hN hb (by dsimp only [j2] at h0; omega) hx (by omega) hW1 hlti
      · -- tail 5: oBar1 (2*k), k ≥ 1, 3 hops via nea_to_Bar1_even
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 1)]? =
            some (actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega), wg1Tile_get_tail]; rfl
        exact nea_to_Bar1_even (by omega) hk (by dsimp only [j2] at h0; omega) hx (by omega) hW1 hlti
      · -- tail 7: oBar1 (2*k+1), 1 hop via tail 6 waitRound oBar1 (2*k)
        have hW6 : ((allThreadsR T N)[t.1]'t.2)[4 + k * Lwg1 isL N + ((4 + if isL then 1 else 0) + (N - 1) * (10 + if isL then 1 else 0) + 6)]? =
            some (.waitRound oBar1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 760) := by
          rw [ht, wg1Prog_get_tile hk (by unfold Lwg1; cases isL <;> simp <;> omega), wg1Tile_get_tail]; rfl
        have ⟨w6, n6, _⟩ := waitR_of_getElem? hW6
        exact before_trans (before_of_phase hx w6 (by rw [n6]; omega)) (before_of_prog_lt (by dsimp only [j2] at h0; omega) hlti)

private theorem wg2Tile_tail_contrib_pos {isLW isTMA : Bool} {N k j2 o amt : Nat} {n : ℤ} {rk : Nat}
    (hpos : 1 ≤ n)
    (h : (let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
      ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R bL + 600)
       , actWaitP (oVtFull sL) rL (R bL + 620)
       , actContrib (oWg 2 (2 * bL + 1)) 1 0 (R bL + 650)
       , actWaitP (oWg 2 (2 * bL + 1)) 0 (R bL + 700)
       , actContrib (oVtEmpty sL) 1 rL (R bL + 720)
       , (SyncAct.contrib oBar1 1, ((2 * k : Nat) : ℤ), R bL + 750)
       , (SyncAct.waitRound oBar1, ((2 * k : Nat) : ℤ), R bL + 760)
       , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R bL + 780) ]
       ++ (if isLW then [ (SyncAct.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R bL + 790)
                        , (SyncAct.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R bL + 810) ] else [])
       ++ (if isTMA then [ actContrib oBarO 1 (k : ℤ) (R bL + 830) ] else [])))[j2]? = some (.contrib o amt, n, rk)) :
    (j2 = 0 ∧ o = oBar8 ∧ n = ((k + 1 : Nat) : ℤ)) ∨
    (j2 = 4 ∧ o = oVtEmpty ((k * N + (N - 1)) % 2) ∧ n = ((k * N + (N - 1)) / 2 : Nat)) ∨
    (j2 = 5 ∧ o = oBar1 ∧ n = ((2 * k : Nat) : ℤ)) ∨
    (7 ≤ j2 ∧ o = oBar1 ∧ n = ((2 * k + 1 : Nat) : ℤ)) ∨
    (8 ≤ j2 ∧ o = oBarO ∧ n = (k : ℤ)) := by
  dsimp only at h
  have hlt : j2 < 11 := by
    by_contra hc
    have hlen : ([ actContrib oBar8 1 ((k + 1 : Nat) : ℤ) (R (k * N + (N - 1)) + 600)
       , actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)
       , actContrib (oWg 2 (2 * (k * N + (N - 1)) + 1)) 1 0 (R (k * N + (N - 1)) + 650)
       , actWaitP (oWg 2 (2 * (k * N + (N - 1)) + 1)) 0 (R (k * N + (N - 1)) + 700)
       , actContrib (oVtEmpty ((k * N + (N - 1)) % 2)) 1 ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 720)
       , (SyncAct.contrib oBar1 1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 750)
       , (SyncAct.waitRound oBar1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 760)
       , actContrib oBar1 1 ((2 * k + 1 : Nat) : ℤ) (R (k * N + (N - 1)) + 780) ]
       ++ (if isLW then [ (SyncAct.contrib oBar1 1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 790)
                        , (SyncAct.waitRound oBar1, ((2 * k + 1 : Nat) : ℤ), R (k * N + (N - 1)) + 810) ] else [])
       ++ (if isTMA then [ actContrib oBarO 1 (k : ℤ) (R (k * N + (N - 1)) + 830) ] else [])).length ≤ 11 := by
      cases isLW <;> cases isTMA <;> simp
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at h <;> (
    have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 ∨ j2 = 9 ∨ j2 = 10 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [actWaitP, actContrib] at h <;> rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;>
      first | omega
            | exact Or.inl ⟨rfl, rfl, rfl⟩
            | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
            | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl, rfl⟩))))

private theorem nea_wg2 {isL isLW isTMA : Bool} {T N o amt i : Nat} {x : SyncEv (allThreadsR T N).size}
    {t : Fin (allThreadsR T N).size} {n : ℤ} {rk : Nat}
    (hN : 1 ≤ N) (hx : (fwd2DModel T N).contribObj? x = some o)
    (hnx_ge : 0 ≤ (fwd2DPlan T N).num x) (hny : n = (fwd2DPlan T N).num x + 1)
    (ht : (allThreadsR T N)[t.1]'t.2 = wg2Prog isL isLW isTMA T N)
    (hi : ((allThreadsR T N)[t.1]'t.2)[i]? = some (.contrib o amt, n, rk)) :
    (fwd2DModel T N).Before (fwd2DPlan T N) x (t, i) := by
  have hlti : i < ((fwd2DModel T N).prog t).length := (ev_of_getElem? hi).2.2
  have hpos : 1 ≤ n := by omega
  have hget : (wg2Prog isL isLW isTMA T N)[i]? = some (.contrib o amt, n, rk) := by rw [← ht]; exact hi
  rw [wg2Prog_eq] at hget
  rcases inv_pre_flatMap (fun k _ => len_wg2Tile isL isLW isTMA N k) hget with ⟨hj3, hpre⟩ | ⟨k, hk, j, hj, hidx, htile⟩
  · simp only [List.length_cons, List.length_nil] at hj3
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [actContrib] at hpre <;> omega
  · simp only [List.length_cons, List.length_nil] at hidx
    rw [wg2Tile_eq] at htile
    have hheadLen : ([ actWaitP oQFull (k : ℤ) (R (k * N) + 510)
        , actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)
        , actContrib (oWg 2 (2 * (k * N))) 1 0 (R (k * N) + 535)
        , actWaitP (oWg 2 (2 * (k * N))) 0 (R (k * N) + 545) ]
        ++ if isL then [ actContrib (oKEmpty (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 570) ] else []).length =
        4 + if isL then 1 else 0 := by cases isL <;> simp
    rcases inv_pre_flatMap_post (L := 8 + if isL then 1 else 0) (fun _ _ => by cases isL <;> simp) htile with
      ⟨hjH, hhead⟩ | ⟨m, hm, j2, hjI, hidx2, hinner⟩ | ⟨hge2, htail⟩
    · rw [hheadLen] at hjH
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ (isL = true ∧ j = 4) := by cases isL <;> simp at hjH ⊢ <;> omega
      rcases this with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
      · cases isL <;> simp [actWaitP] at hhead
      · cases isL <;> simp [actWaitP] at hhead
      · cases isL <;> simp [actContrib] at hhead <;> omega
      · cases isL <;> simp [actWaitP] at hhead
      · simp [actContrib] at hhead; rcases hhead with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        have hb : k * N < T * N := by simpa using b_lt_TN (N := N) hk (show 0 < N by omega)
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 true isLW isTMA N + 1]? =
            some (actWaitP (oKFull (k * N % 2)) (k * N / 2 : Nat) (R (k * N) + 520)) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isLW <;> cases isTMA <;> simp <;> omega),
              wg2Tile_get_head (by simp)]; rfl
        exact nea_to_KEmpty_direct hN hb (by omega) hx (by omega) hW1 hlti
    · clear htile hget; rw [hheadLen] at hidx2
      have hcase :
          (j2 = 0 ∧ o = oBar10 ∧ n = (k * (N - 1) + m : Nat)) ∨
          (j2 = 4 ∧ o = oBar9 ∧ n = ((k * (N - 1) + m : Nat) : ℤ) + 1) ∨
          (isL = true ∧ j2 = 6 ∧ o = oKEmpty ((k * N + m + 1) % 2) ∧ n = ((k * N + m + 1) / 2 : Nat)) ∨
          (j2 = 7 + (if isL then 1 else 0) ∧ o = oVtEmpty ((k * N + m) % 2) ∧ n = ((k * N + m) / 2 : Nat)) := by
        cases isL <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append] at hjI hinner
        · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
            rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;>
            first | omega | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        · have : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 ∨ j2 = 6 ∨ j2 = 7 ∨ j2 = 8 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actWaitP, actContrib] at hinner <;>
            rcases hinner with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;>
            first | omega | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hj2eq, rfl, rfl⟩
      · -- j2=0: oBar10 (k*(N-1)+m) ≥ 1, 1 hop via same-thread prev inner waitRound oBar10
        by_cases hm0 : m = 0
        · subst hm0
          have hk1 : 1 ≤ k := by by_contra hc; have hk0 : k = 0 := by omega
                                 rw [hk0] at hpos; simp at hpos
          have hmL : N - 2 < N - 1 := by omega
          have hjlt : (4 + if isL then 1 else 0) + (N - 2) * (8 + if isL then 1 else 0) + 1 < Lwg2 isL isLW isTMA N := by
            unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> (
              first
              | (have : (N - 2 + 1) * 8 ≤ (N - 1) * 8 := Nat.mul_le_mul_right 8 hmL; rw [Nat.add_mul, one_mul] at this; omega)
              | (have : (N - 2 + 1) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hmL; rw [Nat.add_mul, one_mul] at this; omega))
          have hW : ((allThreadsR T N)[t.1]'t.2)[3 + (k - 1) * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 2) * (8 + if isL then 1 else 0) + 1)]? =
              some (.waitRound oBar10, (((k - 1) * (N - 1) + (N - 2) : Nat) : ℤ), R ((k - 1) * N + (N - 2)) + 735) := by
            rw [ht, wg2Prog_get_tile (by omega) hjlt, wg2Tile_get_inner hmL (by cases isL <;> simp)]; cases isL <;> rfl
          have ⟨w10, n10, _⟩ := waitR_of_getElem? hW
          have hltW : 3 + (k - 1) * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 2) * (8 + if isL then 1 else 0) + 1) < i := by
            have : (k - 1 + 1) * Lwg2 isL isLW isTMA N ≤ k * Lwg2 isL isLW isTMA N := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          have hreq : (((k - 1) * (N - 1) + (N - 2) : Nat) : ℤ) = ((k * (N - 1) + 0 : Nat) : ℤ) - 1 := by
            have : (k - 1 + 1) * (N - 1) = k * (N - 1) := by congr 1; omega
            rw [Nat.add_mul, one_mul] at this; omega
          exact before_trans (before_of_phase hx w10 (by rw [n10, hreq]; omega)) (before_of_prog_lt hltW hlti)
        · have hm' : m - 1 < N - 1 := by omega
          have hjlt : (4 + if isL then 1 else 0) + (m - 1) * (8 + if isL then 1 else 0) + 1 < Lwg2 isL isLW isTMA N := by
            unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> (
              first
              | (have : (m - 1 + 1) * 8 ≤ (N - 1) * 8 := Nat.mul_le_mul_right 8 hm'; rw [Nat.add_mul, one_mul] at this; omega)
              | (have : (m - 1 + 1) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hm'; rw [Nat.add_mul, one_mul] at this; omega))
          have hW : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (m - 1) * (8 + if isL then 1 else 0) + 1)]? =
              some (.waitRound oBar10, ((k * (N - 1) + (m - 1) : Nat) : ℤ), R (k * N + (m - 1)) + 735) := by
            rw [ht, wg2Prog_get_tile hk hjlt, wg2Tile_get_inner hm' (by cases isL <;> simp)]; cases isL <;> rfl
          have ⟨w10, n10, _⟩ := waitR_of_getElem? hW
          have hltW : 3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (m - 1) * (8 + if isL then 1 else 0) + 1) < i := by
            cases isL <;> simp at hidx hidx2 ⊢ <;> omega
          exact before_trans (before_of_phase hx w10 (by rw [n10]; omega)) (before_of_prog_lt hltW hlti)
      · -- j2=4: oBar9 (rBar + 1), 2 hops via tWg1L (waitRound oBar9 -> contrib oBar10) -> j2=1 waitRound oBar10
        have ⟨_, _, w9, n9, _, _, c10, nc10, l10⟩ := tWg1L_inner_to_bar10 (T := T) (N := N) hk hm
        have hjlt1 : (4 + if isL then 1 else 0) + m * (8 + if isL then 1 else 0) + 1 < Lwg2 isL isLW isTMA N := by
          unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> (
            first
            | (have : (m + 1) * 8 ≤ (N - 1) * 8 := Nat.mul_le_mul_right 8 hm; rw [Nat.add_mul, one_mul] at this; omega)
            | (have : (m + 1) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hm; rw [Nat.add_mul, one_mul] at this; omega))
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + m * (8 + if isL then 1 else 0) + 1)]? =
            some (.waitRound oBar10, ((k * (N - 1) + m : Nat) : ℤ), R (k * N + m) + 735) := by
          rw [ht, wg2Prog_get_tile hk hjlt1, wg2Tile_get_inner hm (by cases isL <;> simp)]; cases isL <;> rfl
        have ⟨w10, n10, _⟩ := waitR_of_getElem? hW1
        exact before_trans (before_of_phase hx w9 (by rw [n9]; omega))
          (before_trans (before_of_prog_lt (by omega) l10)
            (before_trans (before_of_phase c10 w10 (by rw [nc10, n10]))
              (before_of_prog_lt (by omega) hlti)))
      · -- isL=true, j2=6: oKEmpty ((k*N+m+1)%2), 3 hops: tProd0 -> tWg1L (oKFull -> oBar10) -> j2=1 waitRound oBar10 -> j2=6
        have hbn : k * N + m + 1 < T * N := by have := b_lt_TN (N := N) hk (show m + 1 < N by omega); omega
        have ⟨_, _, wKE, nKE, cKF, nKF, lIss⟩ := tProd0_issue_at (T := T) (N := N) hN hbn
        have ⟨wKF, nKF1, _, _, _, _, c10, nc10, l10⟩ := tWg1L_inner_to_bar10 (T := T) (N := N) hk hm
        have hjlt1 : 5 + m * 9 + 1 < Lwg2 true isLW isTMA N := by
          unfold Lwg2; cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> (
            have : (m + 1) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hm; rw [Nat.add_mul, one_mul] at this; omega)
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 true isLW isTMA N + (5 + m * 9 + 1)]? =
            some (.waitRound oBar10, ((k * (N - 1) + m : Nat) : ℤ), R (k * N + m) + 735) := by
          rw [ht, wg2Prog_get_tile hk hjlt1]
          have h := wg2Tile_get_inner (isL := true) (isLW := isLW) (isTMA := isTMA) (N := N) (k := k) (m := m) (j := 1) hm (by omega)
          simp only [ite_true] at h; rw [h]; rfl
        have ⟨w10, n10, _⟩ := waitR_of_getElem? hW1
        exact before_trans (before_of_phase hx wKE (by rw [nKE]; omega))
          (before_trans (before_of_prog_lt (by omega) lIss)
            (before_trans (before_of_phase cKF wKF (by rw [nKF, nKF1]))
              (before_trans (before_of_prog_lt (by omega) l10)
                (before_trans (before_of_phase c10 w10 (by rw [nc10, n10]))
                  (before_of_prog_lt (by simp at hidx2; omega) hlti)))))
      · -- j2=7+isL: oVtEmpty ((k*N+m)%2), 3 hops: tProd0 -> tWg1L (oVtFull -> oBar10) -> j2=1 waitRound oBar10 -> j2
        have hb : k * N + m < T * N := b_lt_TN (N := N) hk (by omega)
        have ⟨_, _, wVE, nVE, cVF, nVF, _, _, _, _, lP⟩ := tProd0_proc_at (T := T) (N := N) hN hb
        have ⟨_, _, _, _, wVF, nVF1, c10, nc10, l10⟩ := tWg1L_inner_to_bar10 (T := T) (N := N) hk hm
        have hjlt1 : (4 + if isL then 1 else 0) + m * (8 + if isL then 1 else 0) + 1 < Lwg2 isL isLW isTMA N := by
          unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> (
            first
            | (have : (m + 1) * 8 ≤ (N - 1) * 8 := Nat.mul_le_mul_right 8 hm; rw [Nat.add_mul, one_mul] at this; omega)
            | (have : (m + 1) * 9 ≤ (N - 1) * 9 := Nat.mul_le_mul_right 9 hm; rw [Nat.add_mul, one_mul] at this; omega))
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + m * (8 + if isL then 1 else 0) + 1)]? =
            some (.waitRound oBar10, ((k * (N - 1) + m : Nat) : ℤ), R (k * N + m) + 735) := by
          rw [ht, wg2Prog_get_tile hk hjlt1, wg2Tile_get_inner hm (by cases isL <;> simp)]; cases isL <;> rfl
        have ⟨w10, n10, _⟩ := waitR_of_getElem? hW1
        exact before_trans (before_of_phase hx wVE (by rw [nVE]; omega))
          (before_trans (before_of_prog_lt (by omega) (by omega))
            (before_trans (before_of_phase cVF wVF (by rw [nVF, nVF1]))
              (before_trans (before_of_prog_lt (by omega) l10)
                (before_trans (before_of_phase c10 w10 (by rw [nc10, n10]))
                  (before_of_prog_lt (by cases isL <;> simp at hj2eq hidx hidx2 ⊢ <;> omega) hlti)))))
    · clear htile hget; rw [hheadLen] at hge2 htail
      let j2 := j - ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0))
      have hcls := wg2Tile_tail_contrib_pos (isLW := isLW) (isTMA := isTMA) (N := N) (k := k) (j2 := j2) hpos htail
      rcases hcls with ⟨hj2eq, rfl, rfl⟩ | ⟨hj2eq, rfl, rfl⟩ | ⟨hj2eq, rfl, rfl⟩ | ⟨hj2ge, rfl, rfl⟩ | ⟨hj2ge, rfl, rfl⟩
      · -- tail 0: oBar8 (k+1)
        have hW0 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + 0]? =
            some (actWaitP oQFull (k : ℤ) (R (k * N) + 510)) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega),
              wg2Tile_get_head (by cases isL <;> simp)]; cases isL <;> rfl
        exact nea_to_Bar8_wg hk (by dsimp only [j2] at hj2eq; cases isL <;> simp at hj2eq hge2 ⊢ <;> omega) hx (by omega) hW0 hlti
      · -- tail 4: oVtEmpty bL
        have hb : k * N + (N - 1) < T * N := b_lt_TN (N := N) hk (by omega)
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 1)]? =
            some (actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega), wg2Tile_get_tail]; rfl
        exact nea_to_VtEmpty_direct hN hb (by dsimp only [j2] at hj2eq; omega) hx (by omega) hW1 hlti
      · -- tail 5: oBar1 (2*k), k ≥ 1
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 1)]? =
            some (actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega), wg2Tile_get_tail]; rfl
        exact nea_to_Bar1_even (by omega) hk (by dsimp only [j2] at hj2eq; omega) hx (by omega) hW1 hlti
      · -- tail ≥ 7: oBar1 (2*k+1), 1 hop via tail 6 waitRound oBar1 (2*k)
        have hW6 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 6)]? =
            some (.waitRound oBar1, ((2 * k : Nat) : ℤ), R (k * N + (N - 1)) + 760) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega), wg2Tile_get_tail]; rfl
        have ⟨w6, n6, _⟩ := waitR_of_getElem? hW6
        exact before_trans (before_of_phase hx w6 (by rw [n6]; omega)) (before_of_prog_lt (by dsimp only [j2] at hj2ge; omega) hlti)
      · -- tail ≥ 8: oBarO k (k ≥ 1), 2 hops via tProd0 (waitP oBarO (k-1) -> tail oVtFull) -> tail 1 waitP oVtFull -> y
        have ⟨wBO, nWBO, cVt, nCVt, hP⟩ := tProd0_barO_to_VtFull_tail (T := T) (N := N) hk
        have hW1 : ((allThreadsR T N)[t.1]'t.2)[3 + k * Lwg2 isL isLW isTMA N + ((4 + if isL then 1 else 0) + (N - 1) * (8 + if isL then 1 else 0) + 1)]? =
            some (actWaitP (oVtFull ((k * N + (N - 1)) % 2)) ((k * N + (N - 1)) / 2 : Nat) (R (k * N + (N - 1)) + 620)) := by
          rw [ht, wg2Prog_get_tile hk (by unfold Lwg2; cases isL <;> cases isLW <;> cases isTMA <;> simp <;> omega), wg2Tile_get_tail]; rfl
        have ⟨wVt, nWVt, _⟩ := waitP_of_getElem? hW1
        exact before_trans (before_of_phase hx wBO (by rw [nWBO]; omega))
          (before_trans hP
            (before_trans (before_of_phase cVt wVt (by rw [nCVt, nWVt]))
              (before_of_prog_lt (by dsimp only [j2] at hj2ge; omega) hlti)))

-- Main `NoEarlyArrival` theorem
theorem fwd2D_noEarlyArrival {T N : Nat} (hN : 1 ≤ N) :
    (fwd2DModel T N).NoEarlyArrival (fwd2DPlan T N) := by
  intro o x y hx hy hny
  have hnx_ge : 0 ≤ (fwd2DPlan T N).num x := (fwd2D_exact_contrib hN o x hx).2.1
  rcases y with ⟨t, i⟩
  have hyget : ∃ amt n rk, ((allThreadsR T N)[t.1]'t.2)[i]? = some (.contrib o amt, n, rk) ∧
      (fwd2DPlan T N).num (t, i) = n := by
    rcases SyncModel.contribObj?_eq.1 hy with ⟨amt, hact⟩
    simp only [SyncModel.actAt, SyncModel.act, fwd2DModel, List.getElem?_map] at hact
    match hg : ((allThreadsR T N)[t.1]'t.2)[i]? with
    | none => simp [hg] at hact
    | some (a, n, rk) =>
      simp [hg] at hact; subst hact
      exact ⟨amt, n, rk, rfl, by simp [fwd2DPlan, hg]⟩
  obtain ⟨amt, n, rk, hi, hnumy⟩ := hyget
  rw [hnumy] at hny
  rcases classify_thread T N t with ht | ht | ht | ⟨isL, ht⟩ | ⟨isL, isLW, isTMA, ht⟩ | ⟨k, hk, ht⟩
  · exact nea_prod0 hN hx hnx_ge hny ht hi
  · exact nea_prodW0 hN hx hnx_ge hny ht hi
  · exact nea_prodRest hN hx hnx_ge hny ht hi
  · exact nea_wg1 hN hx hnx_ge hny ht hi
  · exact nea_wg2 hN hx hnx_ge hny ht hi
  · -- Copy threads: reuse `nea_prod0` at `tProd0`, then 1 hop via `oCopy slot`!
    have hlti : i < ((fwd2DModel T N).prog t).length := (ev_of_getElem? hi).2.2
    rcases ht with h | h | h | ⟨m, hm, h | h⟩
    · -- slotV0 k -> oVFull (k*N%2)
      have hi1 : i = 1 ∧ o = oVFull (k * N % 2) ∧ n = (k * N / 2 : Nat) := by
        rw [h] at hi
        have : i = 0 ∨ i = 1 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
        rcases this with rfl | rfl <;> simp [actWaitP, actContrib] at hi
        exact ⟨rfl, hi.1.1.symm, hi.2.1.symm⟩
      rcases hi1 with ⟨rfl, rfl, rfl⟩
      have hP1 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 1]? =
          some (actContrib (oVFull (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 20)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
      have hP2 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 2]? =
          some (actContrib (oCopy (slotV0 k)) 1 0 (R (k * N) + 25)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
      have hW0 : ((allThreadsR T N)[t.1]'t.2)[0]? = some (actWaitP (oCopy (slotV0 k)) 0 (R (k * N) + 30)) := by
        rw [h]; rfl
      have h1 := nea_prod0 hN hx hnx_ge hny (prog_tProd0 T N) hP1
      have ⟨c2, n2, l2⟩ := contrib_of_getElem? hP2
      have ⟨w0, nw0, _⟩ := waitP_of_getElem? hW0
      exact before_trans h1 (before_trans (before_of_prog_lt (by omega) l2)
        (before_trans (before_of_phase c2 w0 (by rw [n2, nw0])) (before_of_prog_lt (by omega) hlti)))
    · -- slotK0 k -> oKFull (k*N%2)
      have hi1 : i = 1 ∧ o = oKFull (k * N % 2) ∧ n = (k * N / 2 : Nat) := by
        rw [h] at hi
        have : i = 0 ∨ i = 1 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
        rcases this with rfl | rfl <;> simp [actWaitP, actContrib] at hi
        exact ⟨rfl, hi.1.1.symm, hi.2.1.symm⟩
      rcases hi1 with ⟨rfl, rfl, rfl⟩
      have hP4 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 4]? =
          some (actContrib (oKFull (k * N % 2)) 1 (k * N / 2 : Nat) (R (k * N) + 50)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
      have hP5 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 5]? =
          some (actContrib (oCopy (slotK0 k)) 1 0 (R (k * N) + 55)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
      have hW0 : ((allThreadsR T N)[t.1]'t.2)[0]? = some (actWaitP (oCopy (slotK0 k)) 0 (R (k * N) + 60)) := by
        rw [h]; rfl
      have h1 := nea_prod0 hN hx hnx_ge hny (prog_tProd0 T N) hP4
      have ⟨c5, n5, l5⟩ := contrib_of_getElem? hP5
      have ⟨w0, nw0, _⟩ := waitP_of_getElem? hW0
      exact before_trans h1 (before_trans (before_of_prog_lt (by omega) l5)
        (before_trans (before_of_phase c5 w0 (by rw [n5, nw0])) (before_of_prog_lt (by omega) hlti)))
    · -- slotQ k -> oQFull k
      have hi1 : i = 1 ∧ o = oQFull ∧ n = (k : ℤ) := by
        rw [h] at hi
        have : i = 0 ∨ i = 1 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
        rcases this with rfl | rfl <;> simp [actWaitP, actContrib] at hi
        exact ⟨rfl, hi.1.1.symm, hi.2.1.symm⟩
      rcases hi1 with ⟨rfl, rfl, rfl⟩
      have hP8 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 8]? =
          some (actContrib oQFull 1 (k : ℤ) (R (k * N) + 90)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
      have hP9 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + 9]? =
          some (actContrib (oCopy (slotQ k)) 1 0 (R (k * N) + 95)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk (by unfold Lprod0; omega), prod0Tile_get_head (by omega)]; rfl
      have hW0 : ((allThreadsR T N)[t.1]'t.2)[0]? = some (actWaitP (oCopy (slotQ k)) 0 (R (k * N) + 100)) := by
        rw [h]; rfl
      have h1 := nea_prod0 hN hx hnx_ge hny (prog_tProd0 T N) hP8
      have ⟨c9, n9, l9⟩ := contrib_of_getElem? hP9
      have ⟨w0, nw0, _⟩ := waitP_of_getElem? hW0
      exact before_trans h1 (before_trans (before_of_prog_lt (by omega) l9)
        (before_trans (before_of_phase c9 w0 (by rw [n9, nw0])) (before_of_prog_lt (by omega) hlti)))
    · -- slotV1 k m -> oVFull ((k*N+m+1)%2)
      have hi1 : i = 1 ∧ o = oVFull ((k * N + m + 1) % 2) ∧ n = ((k * N + m + 1) / 2 : Nat) := by
        rw [h] at hi
        have : i = 0 ∨ i = 1 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
        rcases this with rfl | rfl <;> simp [actWaitP, actContrib] at hi
        exact ⟨rfl, hi.1.1.symm, hi.2.1.symm⟩
      rcases hi1 with ⟨rfl, rfl, rfl⟩
      have hjlt : 11 + m * 12 + 2 < Lprod0 N := by
        unfold Lprod0; have : (m + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm
        rw [Nat.add_mul, one_mul] at this; omega
      have hP1 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + (11 + m * 12 + 1)]? =
          some (actContrib (oVFull ((k * N + m + 1) % 2)) 1 ((k * N + m + 1) / 2 : Nat) (R (k * N + m) + 160)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hm (by omega)]; rfl
      have hP2 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + (11 + m * 12 + 2)]? =
          some (actContrib (oCopy (slotV1 k m)) 1 0 (R (k * N + m) + 165)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm (by omega)]; rfl
      have hW0 : ((allThreadsR T N)[t.1]'t.2)[0]? = some (actWaitP (oCopy (slotV1 k m)) 0 (R (k * N + m) + 170)) := by
        rw [h]; rfl
      have h1 := nea_prod0 hN hx hnx_ge hny (prog_tProd0 T N) hP1
      have ⟨c2, n2, l2⟩ := contrib_of_getElem? hP2
      have ⟨w0, nw0, _⟩ := waitP_of_getElem? hW0
      exact before_trans h1 (before_trans (before_of_prog_lt (by omega) l2)
        (before_trans (before_of_phase c2 w0 (by rw [n2, nw0])) (before_of_prog_lt (by omega) hlti)))
    · -- slotK1 k m -> oKFull ((k*N+m+1)%2)
      have hi1 : i = 1 ∧ o = oKFull ((k * N + m + 1) % 2) ∧ n = ((k * N + m + 1) / 2 : Nat) := by
        rw [h] at hi
        have : i = 0 ∨ i = 1 := by by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
        rcases this with rfl | rfl <;> simp [actWaitP, actContrib] at hi
        exact ⟨rfl, hi.1.1.symm, hi.2.1.symm⟩
      rcases hi1 with ⟨rfl, rfl, rfl⟩
      have hjlt : 11 + m * 12 + 5 < Lprod0 N := by
        unfold Lprod0; have : (m + 1) * 12 ≤ (N - 1) * 12 := Nat.mul_le_mul_right 12 hm
        rw [Nat.add_mul, one_mul] at this; omega
      have hP4 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + (11 + m * 12 + 4)]? =
          some (actContrib (oKFull ((k * N + m + 1) % 2)) 1 ((k * N + m + 1) / 2 : Nat) (R (k * N + m) + 190)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk (by omega), prod0Tile_get_inner hm (by omega)]; rfl
      have hP5 : ((allThreadsR T N)[(tProd0 T N).1]'(tProd0 T N).2)[2 + k * Lprod0 N + (11 + m * 12 + 5)]? =
          some (actContrib (oCopy (slotK1 k m)) 1 0 (R (k * N + m) + 195)) := by
        rw [prog_tProd0, prod0Prog_get_tile hk hjlt, prod0Tile_get_inner hm (by omega)]; rfl
      have hW0 : ((allThreadsR T N)[t.1]'t.2)[0]? = some (actWaitP (oCopy (slotK1 k m)) 0 (R (k * N + m) + 200)) := by
        rw [h]; rfl
      have h1 := nea_prod0 hN hx hnx_ge hny (prog_tProd0 T N) hP4
      have ⟨c5, n5, l5⟩ := contrib_of_getElem? hP5
      have ⟨w0, nw0, _⟩ := waitP_of_getElem? hW0
      exact before_trans h1 (before_trans (before_of_prog_lt (by omega) l5)
        (before_trans (before_of_phase c5 w0 (by rw [n5, nw0])) (before_of_prog_lt (by omega) hlti)))

end NoEarlyArrivalSec

/-! ## 12. `deadlockFree_hb` / `terminates_hb` & Master `Fwd2D` Theorems -/

section MasterHB

/-- Master 6-condition DLF certificate (`WellNumberedHB`) for the 2D Hopper FlashAttnFwdSm90 pipeline. -/
theorem fwd2D_six_conditions {T N : Nat} (hN : 1 ≤ N) (hT : T < 4294967296) (hNb : N < 4294967296) :
    (fwd2DModel T N).Exact (fwd2DPlan T N) ∧
    (fwd2DModel T N).Enough (fwd2DPlan T N) ∧
    (fwd2DModel T N).NoEarlyArrival (fwd2DPlan T N) ∧
    (fwd2DModel T N).NoLapping (fwd2DPlan T N) ∧
    (fwd2DModel T N).NoCircularWait (fwd2DPlan T N) ∧
    (fwd2DModel T N).WellNumberedHB (fwd2DPlan T N) :=
  ⟨fwd2D_exact hN hT hNb, fwd2D_enough hN, fwd2D_noEarlyArrival hN,
   fwd2D_noLapping hN, fwd2D_noCircularWait hN hT hNb, fwd2D_wellNumberedHB hN⟩

theorem fwd2D_deadlockFree {T N : Nat} (hN : 1 ≤ N) (hT : T < 4294967296) (hNb : N < 4294967296) :
    (fwd2DModel T N).DeadlockFree := by
  obtain ⟨hE, hEn, hG1, hG2, hO, hW⟩ := fwd2D_six_conditions hN hT hNb
  exact SyncModel.deadlockFree_hb hE hEn hG1 hG2 hO hW

theorem fwd2D_terminates {T N : Nat} (hN : 1 ≤ N) (hT : T < 4294967296) (hNb : N < 4294967296) :
    (fwd2DModel T N).Terminates := by
  obtain ⟨hE, hEn, hG1, hG2, hO, hW⟩ := fwd2D_six_conditions hN hT hNb
  exact SyncModel.terminates_hb hE hEn hG1 hG2 hO hW

end MasterHB

end PtxSem.Symbolic.Reconstruct.DlfDrf.Fwd2D
