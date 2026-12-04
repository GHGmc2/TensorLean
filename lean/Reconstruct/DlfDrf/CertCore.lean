import Lean
import Reconstruct.DlfDrf.SyncModel
import Reconstruct.DlfDrf.DrfModel
import Lean

/-!
# Release-Clean DLF & DRF Certificate Checker Core (`Reconstruct.DlfDrf.CertCore`)

Public `ProofCore` certificate representations, kernel-reducible $O(N \log N)$ finite byte-span
disjointness checker (`checkThreadPartDisjoint`, verified via `decide` with **zero axioms**),
modular address-base cancellation lemmas, and three-layer theorem support (unconditional theorems,
formal counterexample disproofs, and explicit `SafeFromIssue*` conditional theorems) for exported
`DLF/Certificate.lean` and `DRF/Certificate.lean` modules.

Zero imports from `Check.*`, `Smt`/`Cvc5`, `HB`, `DLF`, `DRF`, `Alias`, `ErrorBound`, or the
private symbolic-execution engine. Zero `sorryAx` and zero non-standard axioms. -/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics

/-! ## 1. Exact Modular Byte-Span Disjointness (`DisjointMod`) -/

/-- Modular byte-span disjointness of `[a, a + la)` and `[b, b + lb)` modulo `modW = 2^w`,
matching `Alias.disjointClaim` and `Main.vcClaimTerm`:
`la ≤ (b - a) % modW ∧ lb ≤ (a - b) % modW`. -/
def DisjointMod (modW a la b lb : Int) : Prop :=
  la ≤ (b - a) % modW ∧ lb ≤ (a - b) % modW

theorem disjointMod_symm {modW a la b lb : Int} (h : DisjointMod modW a la b lb) :
    DisjointMod modW b lb a la :=
  ⟨h.2, h.1⟩

/-- Non-wrapping non-overlapping intervals inside `[0, modW)` are disjoint modulo `modW`. -/
theorem disjointMod_of_nonoverlap {modW a la b lb : Int}
    (ha0 : 0 ≤ a) (hla : 0 < la) (haM : a + la ≤ modW)
    (hb0 : 0 ≤ b) (hlb : 0 < lb) (hbM : b + lb ≤ modW)
    (hsep : a + la ≤ b ∨ b + lb ≤ a) :
    DisjointMod modW a la b lb := by
  have hm : 0 < modW := by omega
  rcases hsep with hab | hba
  · refine ⟨?_, ?_⟩
    · have h1 : (b - a) % modW = b - a := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · have h1 : (a - b + modW * 1) % modW = (a - b) % modW := Int.add_mul_emod_self_left (a - b) modW 1
      rw [mul_one] at h1
      have h2 : (a - b + modW) % modW = a - b + modW := Int.emod_eq_of_lt (by omega) (by omega)
      omega
  · refine ⟨?_, ?_⟩
    · have h1 : (b - a + modW * 1) % modW = (b - a) % modW := Int.add_mul_emod_self_left (b - a) modW 1
      rw [mul_one] at h1
      have h2 : (b - a + modW) % modW = b - a + modW := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · have h1 : (a - b) % modW = a - b := Int.emod_eq_of_lt (by omega) (by omega)
      omega

/-- Cancelling any common symbolic base `base : Int` (CTA shared window, stage base, or global
pointer base) preserves modular byte-span disjointness. -/
theorem disjointMod_add_base (modW base a la b lb : Int)
    (h : DisjointMod modW a la b lb) :
    DisjointMod modW ((base + a) % modW) la ((base + b) % modW) lb := by
  unfold DisjointMod at h ⊢
  have h1 : (((base + b) % modW) - ((base + a) % modW)) % modW = (b - a) % modW := by
    rw [← Int.sub_emod (base + b) (base + a) modW]
    have heq : (base + b) - (base + a) = b - a := by omega
    rw [heq]
  have h2 : (((base + a) % modW) - ((base + b) % modW)) % modW = (a - b) % modW := by
    rw [← Int.sub_emod (base + a) (base + b) modW]
    have heq : (base + a) - (base + b) = a - b := by omega
    rw [heq]
  rw [h1, h2]
  exact h

/-! ## 2. Kernel-Reducible $O(N \log N)$ Finite Byte-Span Disjointness Checker -/

/-- Tagged concrete byte interval `[lo, hi)` owned by thread `owner`. -/
structure SpanItem where
  isB   : Bool
  owner : Nat
  lo    : Nat
  hi    : Nat
  deriving DecidableEq, Repr

def splitSpans : List SpanItem → List SpanItem × List SpanItem
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: zs =>
    let (xs, ys) := splitSpans zs
    (x :: xs, y :: ys)

theorem mem_splitSpans : ∀ (zs : List SpanItem) (s : SpanItem),
    s ∈ zs ↔ s ∈ (splitSpans zs).1 ∨ s ∈ (splitSpans zs).2
  | [], s => by simp [splitSpans]
  | [x], s => by simp [splitSpans]
  | x :: y :: zs, s => by
    simp only [splitSpans, List.mem_cons]
    rw [mem_splitSpans zs s]
    tauto

def mergeSpansAcc : Nat → List SpanItem → List SpanItem → List SpanItem → List SpanItem
  | _, [], ys, acc => acc.reverse ++ ys
  | _, xs, [], acc => acc.reverse ++ xs
  | 0, x :: xs, y :: ys, acc => acc.reverse ++ (x :: xs) ++ (y :: ys)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.lo ≤ y.lo then mergeSpansAcc fuel xs (y :: ys) (x :: acc)
    else mergeSpansAcc fuel (x :: xs) ys (y :: acc)

def mergeSpans (fuel : Nat) (xs ys : List SpanItem) : List SpanItem :=
  mergeSpansAcc fuel xs ys []

private theorem mem_mergeSpansAcc : ∀ (fuel : Nat) (xs ys acc : List SpanItem) (s : SpanItem),
    s ∈ mergeSpansAcc fuel xs ys acc ↔ s ∈ acc ∨ s ∈ xs ∨ s ∈ ys
  | _, [], ys, acc, s => by simp [mergeSpansAcc]
  | _, x :: xs, [], acc, s => by simp [mergeSpansAcc]
  | 0, x :: xs, y :: ys, acc, s => by simp [mergeSpansAcc]; tauto
  | fuel + 1, x :: xs, y :: ys, acc, s => by
    simp only [mergeSpansAcc]
    split_ifs
    · rw [mem_mergeSpansAcc fuel xs (y :: ys) (x :: acc) s]
      simp only [List.mem_cons]; tauto
    · rw [mem_mergeSpansAcc fuel (x :: xs) ys (y :: acc) s]
      simp only [List.mem_cons]; tauto

theorem mem_mergeSpans (fuel : Nat) (xs ys : List SpanItem) (s : SpanItem) :
    s ∈ mergeSpans fuel xs ys ↔ s ∈ xs ∨ s ∈ ys := by
  unfold mergeSpans
  rw [mem_mergeSpansAcc]
  simp

def sortSpansFuel : Nat → List SpanItem → List SpanItem
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    match splitSpans xs with
    | (p1, p2) => mergeSpans 8192 (sortSpansFuel fuel p1) (sortSpansFuel fuel p2)

theorem mem_sortSpansFuel : ∀ (fuel : Nat) (xs : List SpanItem) (s : SpanItem),
    s ∈ sortSpansFuel fuel xs ↔ s ∈ xs
  | 0, xs, s => Iff.rfl
  | _ + 1, [], s => Iff.rfl
  | _ + 1, [x], s => Iff.rfl
  | fuel + 1, x :: y :: zs, s => by
    unfold sortSpansFuel
    rcases hsp : splitSpans (x :: y :: zs) with ⟨p1, p2⟩
    simp only [mem_mergeSpans, mem_sortSpansFuel fuel]
    have hm := mem_splitSpans (x :: y :: zs) s
    rw [hsp] at hm
    exact hm.symm

def sortSpans (xs : List SpanItem) : List SpanItem :=
  sortSpansFuel 20 xs

theorem mem_sortSpans (xs : List SpanItem) (s : SpanItem) :
    s ∈ sortSpans xs ↔ s ∈ xs :=
  mem_sortSpansFuel 20 xs s

/-- Effective maximum `hi` among previously scanned spans applicable to `owner`. -/
def boundFor (diffOwner : Bool) (topOw topHi secHi owner : Nat) : Nat :=
  if diffOwner && owner == topOw then secHi else topHi

/-- Update the top-two distinct-owner `hi` watermarks with `(ow, hi)`. -/
def updateTop (topOw topHi secHi ow hi : Nat) : Nat × Nat × Nat :=
  if ow == topOw then
    (topOw, max topHi hi, secHi)
  else if topHi ≤ hi then
    (ow, hi, topHi)
  else
    (topOw, topHi, max secHi hi)

theorem updateTop_sec_le_top {topOw topHi secHi ow hi : Nat} (hle : secHi ≤ topHi) :
    (updateTop topOw topHi secHi ow hi).2.2 ≤ (updateTop topOw topHi secHi ow hi).2.1 := by
  unfold updateTop
  split_ifs <;> simp <;> omega

theorem updateTop_new {diffOwner : Bool} {topOw topHi secHi ow hi q : Nat}
    (hok : diffOwner = false ∨ ow ≠ q) :
    let u := updateTop topOw topHi secHi ow hi
    hi ≤ boundFor diffOwner u.1 u.2.1 u.2.2 q := by
  intro u
  dsimp only [u, updateTop, boundFor]
  by_cases h1 : ow == topOw
  · have how : ow = topOw := beq_iff_eq.mp h1
    simp only [h1, ↓reduceIte]
    cases diffOwner
    · simp
    · simp only [Bool.true_and]
      rcases hok with hf | hne
      · cases hf
      · have hqb : (q == topOw) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [hqb]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : topHi ≤ hi
    · simp only [h2, ↓reduceIte]
      cases diffOwner
      · simp
      · rcases hok with hf | hne
        · cases hf
        · have hqb : (q == ow) = false := beq_eq_false_iff_ne.mpr hne.symm
          simp [hqb]
    · simp only [h2, ↓reduceIte]
      cases diffOwner
      · simp; omega
      · simp only [Bool.true_and]
        by_cases hq : q == topOw
        · simp [hq]
        · simp [hq]; omega

theorem updateTop_mono {diffOwner : Bool} {topOw topHi secHi ow hi ow₀ hi₀ q : Nat}
    (_hle : secHi ≤ topHi)
    (hold : ∀ r, (diffOwner = false ∨ ow₀ ≠ r) → hi₀ ≤ boundFor diffOwner topOw topHi secHi r)
    (hok : diffOwner = false ∨ ow₀ ≠ q) :
    let u := updateTop topOw topHi secHi ow hi
    hi₀ ≤ boundFor diffOwner u.1 u.2.1 u.2.2 q := by
  intro u
  dsimp only [u, updateTop, boundFor]
  by_cases h1 : ow == topOw
  · simp only [h1, ↓reduceIte]
    have hprev := hold q hok
    unfold boundFor at hprev
    cases diffOwner <;> by_cases hq : q == topOw <;> simp_all
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : topHi ≤ hi
    · simp only [h2, ↓reduceIte]
      have hhi₀_top : hi₀ ≤ topHi := by
        have hpf := hold (ow₀ + topOw + 1) (Or.inr (by omega))
        have hfresh_top : (ow₀ + topOw + 1 == topOw) = false := beq_eq_false_iff_ne.mpr (by omega)
        unfold boundFor at hpf
        cases diffOwner <;> simp [hfresh_top] at hpf <;> exact hpf
      cases diffOwner <;> by_cases hq : q == ow <;> simp_all <;> omega
    · simp only [h2, ↓reduceIte]
      have hprev := hold q hok
      unfold boundFor at hprev
      cases diffOwner <;> by_cases hq : q == topOw <;> simp_all

/-- Linear-time scan over `SpanItem`s checking non-decreasing `lo`, valid bounds `lo < hi ≤ modW`,
and pairwise disjointness between A-spans (`isB = false`) and B-spans (`isB = true`). -/
def scanSortedSpans (modW : Nat) (diffOwner : Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → List SpanItem → Bool
  | _, _, _, _, _, _, _, [] => true
  | prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, s :: rest =>
    if prevLo ≤ s.lo && s.lo < s.hi && s.hi ≤ modW then
      if s.isB then
        if boundFor diffOwner tAOw tAHi sAHi s.owner ≤ s.lo then
          let u := updateTop tBOw tBHi sBHi s.owner s.hi
          scanSortedSpans modW diffOwner s.lo tAOw tAHi sAHi u.1 u.2.1 u.2.2 rest
        else false
      else
        if boundFor diffOwner tBOw tBHi sBHi s.owner ≤ s.lo then
          let u := updateTop tAOw tAHi sAHi s.owner s.hi
          scanSortedSpans modW diffOwner s.lo u.1 u.2.1 u.2.2 tBOw tBHi sBHi rest
        else false
    else false

def checkSortedSpans (modW : Nat) (diffOwner : Bool) (L : List SpanItem) : Bool :=
  scanSortedSpans modW diffOwner 0 0 0 0 0 0 0 L

private theorem scanSortedSpans_spec {modW : Nat} {diffOwner : Bool} :
    ∀ (L : List SpanItem) (prevLo tAOw tAHi sAHi tBOw tBHi sBHi : Nat)
      (seen : List SpanItem),
      sAHi ≤ tAHi →
      sBHi ≤ tBHi →
      (∀ x ∈ seen, x.lo < x.hi ∧ x.hi ≤ modW ∧ x.lo ≤ prevLo) →
      (∀ x ∈ seen, x.isB = false → ∀ q, (diffOwner = false ∨ x.owner ≠ q) →
        x.hi ≤ boundFor diffOwner tAOw tAHi sAHi q) →
      (∀ y ∈ seen, y.isB = true → ∀ q, (diffOwner = false ∨ y.owner ≠ q) →
        y.hi ≤ boundFor diffOwner tBOw tBHi sBHi q) →
      (∀ x ∈ seen, ∀ y ∈ seen, x.isB = false → y.isB = true →
        (diffOwner = false ∨ x.owner ≠ y.owner) → x.hi ≤ y.lo ∨ y.hi ≤ x.lo) →
      scanSortedSpans modW diffOwner prevLo tAOw tAHi sAHi tBOw tBHi sBHi L = true →
      (∀ z ∈ seen ++ L, z.lo < z.hi ∧ z.hi ≤ modW) ∧
      (∀ x ∈ seen ++ L, ∀ y ∈ seen ++ L, x.isB = false → y.isB = true →
        (diffOwner = false ∨ x.owner ≠ y.owner) → x.hi ≤ y.lo ∨ y.hi ≤ x.lo)
  | [], prevLo, _, _, _, _, _, _, seen, _, _, hwf, _, _, hdisj, _ => by
    simp only [List.append_nil]
    exact ⟨fun z hz => ⟨(hwf z hz).1, (hwf z hz).2.1⟩, hdisj⟩
  | s :: rest, prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, seen,
    hleA, hleB, hwf, hboundA, hboundB, hdisj, hscan => by
    unfold scanSortedSpans at hscan
    by_cases hcond : prevLo ≤ s.lo && s.lo < s.hi && s.hi ≤ modW
    · simp only [hcond, ↓reduceIte] at hscan
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hprev, hlt⟩, hhiM⟩ := hcond
      have hwf' : ∀ z ∈ seen ++ [s], z.lo < z.hi ∧ z.hi ≤ modW ∧ z.lo ≤ s.lo := by
        intro z hz
        rcases List.mem_append.mp hz with hzs | hzs
        · obtain ⟨h1, h2, h3⟩ := hwf z hzs
          exact ⟨h1, h2, Nat.le_trans h3 hprev⟩
        · simp only [List.mem_singleton] at hzs
          subst hzs
          exact ⟨hlt, hhiM, Nat.le_refl _⟩
      cases hsB : s.isB
      · simp only [hsB, Bool.false_eq_true, ↓reduceIte] at hscan
        by_cases hchk : boundFor diffOwner tBOw tBHi sBHi s.owner ≤ s.lo
        · simp only [hchk, ↓reduceIte] at hscan
          let u := updateTop tAOw tAHi sAHi s.owner s.hi
          have hdisj' : ∀ x ∈ seen ++ [s], ∀ y ∈ seen ++ [s],
              x.isB = false → y.isB = true → (diffOwner = false ∨ x.owner ≠ y.owner) →
              x.hi ≤ y.lo ∨ y.hi ≤ x.lo := by
            intro x hx y hy hxB hyB hok
            rcases List.mem_append.mp hx with hxs | hxs
            · rcases List.mem_append.mp hy with hys | hys
              · exact hdisj x hxs y hys hxB hyB hok
              · simp only [List.mem_singleton] at hys
                subst hys; rw [hsB] at hyB; cases hyB
            · simp only [List.mem_singleton] at hxs
              subst hxs
              rcases List.mem_append.mp hy with hys | hys
              · have hok' : diffOwner = false ∨ y.owner ≠ x.owner :=
                  hok.imp id (fun h => h.symm)
                have hy_hi := hboundB y hys hyB x.owner hok'
                exact Or.inr (Nat.le_trans hy_hi hchk)
              · simp only [List.mem_singleton] at hys
                subst hys; rw [hsB] at hyB; cases hyB
          have hbA' : ∀ x ∈ seen ++ [s], x.isB = false → ∀ q, (diffOwner = false ∨ x.owner ≠ q) →
              x.hi ≤ boundFor diffOwner u.1 u.2.1 u.2.2 q := by
            intro x hx hxB q hok
            rcases List.mem_append.mp hx with hxs | hxs
            · exact updateTop_mono hleA (hboundA x hxs hxB) hok
            · simp only [List.mem_singleton] at hxs
              subst hxs
              exact updateTop_new hok
          have hbB' : ∀ y ∈ seen ++ [s], y.isB = true → ∀ q, (diffOwner = false ∨ y.owner ≠ q) →
              y.hi ≤ boundFor diffOwner tBOw tBHi sBHi q := by
            intro y hy hyB q hok
            rcases List.mem_append.mp hy with hys | hys
            · exact hboundB y hys hyB q hok
            · simp only [List.mem_singleton] at hys
              subst hys; rw [hsB] at hyB; cases hyB
          have ih := scanSortedSpans_spec rest s.lo u.1 u.2.1 u.2.2 tBOw tBHi sBHi (seen ++ [s])
            (updateTop_sec_le_top hleA) hleB hwf' hbA' hbB' hdisj' hscan
          simpa only [List.append_assoc, List.singleton_append] using ih
        · simp [hchk] at hscan
      · simp only [hsB, ↓reduceIte] at hscan
        by_cases hchk : boundFor diffOwner tAOw tAHi sAHi s.owner ≤ s.lo
        · simp only [hchk, ↓reduceIte] at hscan
          let u := updateTop tBOw tBHi sBHi s.owner s.hi
          have hdisj' : ∀ x ∈ seen ++ [s], ∀ y ∈ seen ++ [s],
              x.isB = false → y.isB = true → (diffOwner = false ∨ x.owner ≠ y.owner) →
              x.hi ≤ y.lo ∨ y.hi ≤ x.lo := by
            intro x hx y hy hxB hyB hok
            rcases List.mem_append.mp hy with hys | hys
            · rcases List.mem_append.mp hx with hxs | hxs
              · exact hdisj x hxs y hys hxB hyB hok
              · simp only [List.mem_singleton] at hxs
                subst hxs; rw [hsB] at hxB; cases hxB
            · simp only [List.mem_singleton] at hys
              subst hys
              rcases List.mem_append.mp hx with hxs | hxs
              · have hx_hi := hboundA x hxs hxB y.owner hok
                exact Or.inl (Nat.le_trans hx_hi hchk)
              · simp only [List.mem_singleton] at hxs
                subst hxs; rw [hsB] at hxB; cases hxB
          have hbA' : ∀ x ∈ seen ++ [s], x.isB = false → ∀ q, (diffOwner = false ∨ x.owner ≠ q) →
              x.hi ≤ boundFor diffOwner tAOw tAHi sAHi q := by
            intro x hx hxB q hok
            rcases List.mem_append.mp hx with hxs | hxs
            · exact hboundA x hxs hxB q hok
            · simp only [List.mem_singleton] at hxs
              subst hxs; rw [hsB] at hxB; cases hxB
          have hbB' : ∀ y ∈ seen ++ [s], y.isB = true → ∀ q, (diffOwner = false ∨ y.owner ≠ q) →
              y.hi ≤ boundFor diffOwner u.1 u.2.1 u.2.2 q := by
            intro y hy hyB q hok
            rcases List.mem_append.mp hy with hys | hys
            · exact updateTop_mono hleB (hboundB y hys hyB) hok
            · simp only [List.mem_singleton] at hys
              subst hys
              exact updateTop_new hok
          have ih := scanSortedSpans_spec rest s.lo tAOw tAHi sAHi u.1 u.2.1 u.2.2 (seen ++ [s])
            hleA (updateTop_sec_le_top hleB) hwf' hbA' hbB' hdisj' hscan
          simpa only [List.append_assoc, List.singleton_append] using ih
        · simp [hchk] at hscan
    · simp [hcond] at hscan

/-- Sort `spansA ++ spansB` and check pairwise byte-span disjointness in $O(N \log N)$ time. -/
def checkSpansDisjoint (modW : Nat) (diffOwner : Bool)
    (spansA spansB : List (Nat × Nat × Nat)) : Bool :=
  let itemsA := spansA.map fun (ow, lo, hi) => SpanItem.mk false ow lo hi
  let itemsB := spansB.map fun (ow, lo, hi) => SpanItem.mk true ow lo hi
  checkSortedSpans modW diffOwner (sortSpans (itemsA ++ itemsB))

theorem checkSpansDisjoint_sound {modW : Nat} {diffOwner : Bool}
    {spansA spansB : List (Nat × Nat × Nat)}
    (h : checkSpansDisjoint modW diffOwner spansA spansB = true) :
    ∀ a ∈ spansA, ∀ b ∈ spansB,
      (diffOwner = false ∨ a.1 ≠ b.1) →
      DisjointMod (modW : Int) (a.2.1 : Int) ((a.2.2 : Int) - (a.2.1 : Int))
        (b.2.1 : Int) ((b.2.2 : Int) - (b.2.1 : Int)) := by
  unfold checkSpansDisjoint checkSortedSpans at h
  set items := (spansA.map fun (ow, lo, hi) => SpanItem.mk false ow lo hi) ++
               (spansB.map fun (ow, lo, hi) => SpanItem.mk true ow lo hi)
  obtain ⟨hwf, hdisj⟩ := scanSortedSpans_spec (sortSpans items) 0 0 0 0 0 0 0 []
    (Nat.le_refl 0) (Nat.le_refl 0)
    (by simp) (by simp) (by simp) (by simp) h
  simp only [List.nil_append] at hwf hdisj
  rintro ⟨owA, loA, hiA⟩ ha ⟨owB, loB, hiB⟩ hb hok
  dsimp only at hok ⊢
  let sA : SpanItem := ⟨false, owA, loA, hiA⟩
  let sB : SpanItem := ⟨true, owB, loB, hiB⟩
  have hsA : sA ∈ sortSpans items := (mem_sortSpans items sA).mpr
    (List.mem_append_left _ (List.mem_map.mpr ⟨(owA, loA, hiA), ha, rfl⟩))
  have hsB : sB ∈ sortSpans items := (mem_sortSpans items sB).mpr
    (List.mem_append_right _ (List.mem_map.mpr ⟨(owB, loB, hiB), hb, rfl⟩))
  obtain ⟨hltA, hhiMA⟩ := hwf sA hsA
  obtain ⟨hltB, hhiMB⟩ := hwf sB hsB
  have hsep := hdisj sA hsA sB hsB rfl rfl hok
  change loA < hiA at hltA
  change hiA ≤ modW at hhiMA
  change loB < hiB at hltB
  change hiB ≤ modW at hhiMB
  change hiA ≤ loB ∨ hiB ≤ loA at hsep
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg loA
  · omega
  · omega
  · exact Nat.cast_nonneg loB
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-- Build active `(tid, lo, lo + len)` spans over `tid ∈ [0, ntid)` and `part ∈ [0, parts)`. -/
def buildThreadPartSpans (ntid parts len : Nat)
    (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) : List (Nat × Nat × Nat) :=
  (List.range ntid).flatMap fun tid =>
    (List.range parts).filterMap fun part =>
      if guardFn tid part then
        let lo := addrFn tid part
        some (tid, lo, lo + len)
      else none

/-- Fast decidable check (`by decide`, **0 axioms**) that two `(tid, part)`-indexed accesses of byte
lengths `lenA > 0` and `lenB > 0` are disjoint modulo `modW` across all active `(tid, part)` pairs! -/
def checkThreadPartDisjoint (modW : Nat) (diffTid : Bool)
    (ntidA partsA lenA ntidB partsB lenB : Nat)
    (guardA : Nat → Nat → Bool) (addrA : Nat → Nat → Nat)
    (guardB : Nat → Nat → Bool) (addrB : Nat → Nat → Nat) : Bool :=
  (0 < lenA) && (0 < lenB) &&
  checkSpansDisjoint modW diffTid
    (buildThreadPartSpans ntidA partsA lenA guardA addrA)
    (buildThreadPartSpans ntidB partsB lenB guardB addrB)

theorem disjoint_of_checkThreadPartDisjoint {modW : Nat} {diffTid : Bool}
    {ntidA partsA lenA ntidB partsB lenB : Nat}
    {guardA : Nat → Nat → Bool} {addrA : Nat → Nat → Nat}
    {guardB : Nat → Nat → Bool} {addrB : Nat → Nat → Nat}
    (hchk : checkThreadPartDisjoint modW diffTid ntidA partsA lenA ntidB partsB lenB
      guardA addrA guardB addrB = true) :
    ∀ tA pA tB pB : Nat,
      tA < ntidA → pA < partsA → tB < ntidB → pB < partsB →
      guardA tA pA = true → guardB tB pB = true →
      (diffTid = false ∨ tA ≠ tB) →
      DisjointMod (modW : Int) (addrA tA pA : Int) (lenA : Int) (addrB tB pB : Int) (lenB : Int) := by
  unfold checkThreadPartDisjoint at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨_, _⟩, hspans⟩ := hchk
  intro tA pA tB pB htA hpA htB hpB hgA hgB hok
  have hmA : (tA, addrA tA pA, addrA tA pA + lenA) ∈ buildThreadPartSpans ntidA partsA lenA guardA addrA := by
    unfold buildThreadPartSpans
    rw [List.mem_flatMap]
    refine ⟨tA, List.mem_range.mpr htA, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨pA, List.mem_range.mpr hpA, by simp [hgA]⟩
  have hmB : (tB, addrB tB pB, addrB tB pB + lenB) ∈ buildThreadPartSpans ntidB partsB lenB guardB addrB := by
    unfold buildThreadPartSpans
    rw [List.mem_flatMap]
    refine ⟨tB, List.mem_range.mpr htB, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨pB, List.mem_range.mpr hpB, by simp [hgB]⟩
  have hd := checkSpansDisjoint_sound hspans _ hmA _ hmB hok
  dsimp only at hd
  have hsubA : ((addrA tA pA + lenA : Nat) : Int) - (addrA tA pA : Int) = (lenA : Int) := by omega
  have hsubB : ((addrB tB pB + lenB : Nat) : Int) - (addrB tB pB : Int) = (lenB : Int) := by omega
  rw [hsubA, hsubB] at hd
  exact hd

/-- Collect active `(tid, addrFn tid part)` pairs once per access site. -/
def buildThreadPartPairs (ntid parts : Nat)
    (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) : List (Nat × Nat) :=
  (List.range ntid).flatMap fun tid =>
    (List.range parts).filterMap fun part =>
      if guardFn tid part then some (tid, addrFn tid part) else none

/-- Sort `(owner, lo)` pairs in non-decreasing `lo` order once per access site. -/
def sortPairs (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  (sortSpans (xs.map fun (ow, lo) => SpanItem.mk false ow lo lo)).map fun s => (s.owner, s.lo)

theorem mem_sortPairs (xs : List (Nat × Nat)) (p : Nat × Nat) :
    p ∈ sortPairs xs ↔ p ∈ xs := by
  unfold sortPairs
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' := (mem_sortSpans _ s).mp hs
    rw [List.mem_map] at hs'
    rcases hs' with ⟨⟨ow, lo⟩, hmem, heq⟩
    cases heq
    exact hmem
  · intro hp
    refine ⟨SpanItem.mk false p.1 p.2 p.2, ?_, rfl⟩
    exact (mem_sortSpans _ _).mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- Linear $O(N)$ merge + watermark scan over two pre-sorted `(owner, lo)` tables:
evaluates zero `addrFn` calls and zero $O(N \log N)$ sorts per pair! -/
def checkPreSortedDisjoint (modW : Nat) (diffTid : Bool) (lenA lenB : Nat)
    (tableA tableB : List (Nat × Nat)) : Bool :=
  (0 < lenA) && (0 < lenB) &&
  checkSortedSpans modW diffTid (mergeSpans 16384
    (tableA.map fun (ow, lo) => SpanItem.mk false ow lo (lo + lenA))
    (tableB.map fun (ow, lo) => SpanItem.mk true ow lo (lo + lenB)))

/-- Per-site DP span-disjointness theorem: each site's sorted `(tid, lo)` table is certified
**once** (`hA`, `hB`), and each pair checks only linear $O(N)$ `checkPreSortedDisjoint` (`by decide`, 0 axioms)! -/
theorem disjoint_of_sideTables {modW : Nat} {diffTid : Bool}
    {ntidA partsA lenA ntidB partsB lenB : Nat}
    {guardA : Nat → Nat → Bool} {addrA : Nat → Nat → Nat}
    {guardB : Nat → Nat → Bool} {addrB : Nat → Nat → Nat}
    {tableA tableB : List (Nat × Nat)}
    (hA : sortPairs (buildThreadPartPairs ntidA partsA guardA addrA) = tableA)
    (hB : sortPairs (buildThreadPartPairs ntidB partsB guardB addrB) = tableB)
    (hchk : checkPreSortedDisjoint modW diffTid lenA lenB tableA tableB = true) :
    ∀ tA pA tB pB : Nat,
      tA < ntidA → pA < partsA → tB < ntidB → pB < partsB →
      guardA tA pA = true → guardB tB pB = true →
      (diffTid = false ∨ tA ≠ tB) →
      DisjointMod (modW : Int) (addrA tA pA : Int) (lenA : Int) (addrB tB pB : Int) (lenB : Int) := by
  unfold checkPreSortedDisjoint checkSortedSpans at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨_, _⟩, hscan⟩ := hchk
  set itemsA := tableA.map fun (ow, lo) => SpanItem.mk false ow lo (lo + lenA)
  set itemsB := tableB.map fun (ow, lo) => SpanItem.mk true ow lo (lo + lenB)
  set merged := mergeSpans 16384 itemsA itemsB
  obtain ⟨hwf, hdisj⟩ := scanSortedSpans_spec merged 0 0 0 0 0 0 0 []
    (Nat.le_refl 0) (Nat.le_refl 0)
    (by simp) (by simp) (by simp) (by simp) hscan
  simp only [List.nil_append] at hwf hdisj
  intro tA pA tB pB htA hpA htB hpB hgA hgB hok
  have hpA_mem : (tA, addrA tA pA) ∈ tableA := by
    rw [← hA, mem_sortPairs]
    unfold buildThreadPartPairs
    rw [List.mem_flatMap]
    refine ⟨tA, List.mem_range.mpr htA, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨pA, List.mem_range.mpr hpA, by simp [hgA]⟩
  have hpB_mem : (tB, addrB tB pB) ∈ tableB := by
    rw [← hB, mem_sortPairs]
    unfold buildThreadPartPairs
    rw [List.mem_flatMap]
    refine ⟨tB, List.mem_range.mpr htB, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨pB, List.mem_range.mpr hpB, by simp [hgB]⟩
  let sA : SpanItem := ⟨false, tA, addrA tA pA, addrA tA pA + lenA⟩
  let sB : SpanItem := ⟨true, tB, addrB tB pB, addrB tB pB + lenB⟩
  have hsA : sA ∈ merged := (mem_mergeSpans _ itemsA itemsB sA).mpr
    (Or.inl (List.mem_map.mpr ⟨(tA, addrA tA pA), hpA_mem, rfl⟩))
  have hsB : sB ∈ merged := (mem_mergeSpans _ itemsA itemsB sB).mpr
    (Or.inr (List.mem_map.mpr ⟨(tB, addrB tB pB), hpB_mem, rfl⟩))
  obtain ⟨hltA, hhiMA⟩ := hwf sA hsA
  obtain ⟨hltB, hhiMB⟩ := hwf sB hsB
  have hsep := hdisj sA hsA sB hsB rfl rfl hok
  change addrA tA pA < addrA tA pA + lenA at hltA
  change addrA tA pA + lenA ≤ modW at hhiMA
  change addrB tB pB < addrB tB pB + lenB at hltB
  change addrB tB pB + lenB ≤ modW at hhiMB
  change addrA tA pA + lenA ≤ addrB tB pB ∨ addrB tB pB + lenB ≤ addrA tA pA at hsep
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-- Bounding-box interval `[minLo, maxLo]` of active `(tid, part)` base addresses at one access site. -/
structure SiteBBox where
  empty : Bool
  minLo : Nat
  maxLo : Nat
  deriving DecidableEq, Repr

def foldSiteBBox : List (Nat × Nat) → Nat → Nat → SiteBBox
  | [], mn, mx => ⟨false, mn, mx⟩
  | (_, lo) :: rest, mn, mx => foldSiteBBox rest (min mn lo) (max mx lo)

private theorem foldSiteBBox_spec :
    ∀ (xs : List (Nat × Nat)) (mn mx : Nat),
      mn ≤ mx →
      (foldSiteBBox xs mn mx).empty = false ∧
      (foldSiteBBox xs mn mx).minLo ≤ mn ∧
      mx ≤ (foldSiteBBox xs mn mx).maxLo ∧
      (∀ p ∈ xs, (foldSiteBBox xs mn mx).minLo ≤ p.2 ∧ p.2 ≤ (foldSiteBBox xs mn mx).maxLo)
  | [], mn, mx, _ => ⟨rfl, Nat.le_refl mn, Nat.le_refl mx, by simp⟩
  | (_, lo) :: rest, mn, mx, _ => by
    unfold foldSiteBBox
    have hle' : min mn lo ≤ max mx lo := by omega
    obtain ⟨he, hmn, hmx, hall⟩ := foldSiteBBox_spec rest (min mn lo) (max mx lo) hle'
    refine ⟨he, by omega, by omega, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨by omega, by omega⟩
    · exact hall p hrest

def computeSiteBBox (ntid parts : Nat)
    (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) : SiteBBox :=
  match buildThreadPartPairs ntid parts guardFn addrFn with
  | [] => ⟨true, 0, 0⟩
  | (_, lo0) :: rest => foldSiteBBox rest lo0 lo0

theorem computeSiteBBox_sound {ntid parts : Nat}
    {guardFn : Nat → Nat → Bool} {addrFn : Nat → Nat → Nat}
    {b : SiteBBox}
    (hb : computeSiteBBox ntid parts guardFn addrFn = b)
    {t p : Nat} (ht : t < ntid) (hp : p < parts) (hg : guardFn t p = true) :
    b.empty = false ∧ b.minLo ≤ addrFn t p ∧ addrFn t p ≤ b.maxLo := by
  subst hb
  have hmem : (t, addrFn t p) ∈ buildThreadPartPairs ntid parts guardFn addrFn := by
    unfold buildThreadPartPairs
    rw [List.mem_flatMap]
    refine ⟨t, List.mem_range.mpr ht, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨p, List.mem_range.mpr hp, by simp [hg]⟩
  unfold computeSiteBBox
  rcases hl : buildThreadPartPairs ntid parts guardFn addrFn with _ | ⟨⟨ow0, lo0⟩, rest⟩
  · rw [hl] at hmem; cases hmem
  · rw [hl] at hmem
    obtain ⟨he, hmn, hmx, hall⟩ := foldSiteBBox_spec rest lo0 lo0 (Nat.le_refl lo0)
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      exact ⟨he, hmn, hmx⟩
    · exact ⟨he, (hall _ hrest).1, (hall _ hrest).2⟩

structure SiteAccessSpec where
  ntid    : Nat
  parts   : Nat
  guardFn : Nat → Nat → Bool
  addrFn  : Nat → Nat → Nat

inductive ValidSiteBBoxes : List SiteAccessSpec → List SiteBBox → Prop
  | nil : ValidSiteBBoxes [] []
  | cons {s : SiteAccessSpec} {b : SiteBBox} {ss : List SiteAccessSpec} {bs : List SiteBBox} :
      computeSiteBBox s.ntid s.parts s.guardFn s.addrFn = b →
      ValidSiteBBoxes ss bs →
      ValidSiteBBoxes (s :: ss) (b :: bs)

def maskBit : Nat → Nat → Bool
  | mask, 0 => (mask &&& 1) == 1
  | mask, j + 1 => if mask == 0 then false else maskBit (mask >>> 1) j

def scanBBoxMask (modW maxHiA minA lenB : Nat) : List SiteBBox → Nat → Bool
  | [], _ => true
  | bB :: rest, mask =>
    if mask == 0 then true
    else
      let ok :=
        if (mask &&& 1) == 0 || bB.empty then true
        else bB.maxLo + lenB ≤ modW && (maxHiA ≤ bB.minLo || bB.maxLo + lenB ≤ minA)
      ok && scanBBoxMask modW maxHiA minA lenB rest (mask >>> 1)

def checkBBoxRow (modW : Nat) (bA : SiteBBox) (lenA lenB : Nat)
    (bbs : List SiteBBox) (mask : Nat) : Bool :=
  (0 < lenA) && (0 < lenB) &&
  if bA.empty then true
  else (bA.maxLo + lenA ≤ modW) && scanBBoxMask modW (bA.maxLo + lenA) bA.minLo lenB bbs mask

private theorem scanBBoxMask_sound {modW maxHiA minA lenB : Nat} :
    ∀ {specs : List SiteAccessSpec} {bbs : List SiteBBox},
      ValidSiteBBoxes specs bbs →
      ∀ (mask : Nat),
        scanBBoxMask modW maxHiA minA lenB bbs mask = true →
        ∀ (j : Nat) (sB : SiteAccessSpec),
          specs[j]? = some sB →
          maskBit mask j = true →
          ∀ tB pB : Nat,
            tB < sB.ntid → pB < sB.parts → sB.guardFn tB pB = true →
            sB.addrFn tB pB + lenB ≤ modW ∧ (maxHiA ≤ sB.addrFn tB pB ∨ sB.addrFn tB pB + lenB ≤ minA)
  | _, _, .nil, _, _, j, _, hj, _, _, _, _, _, _ => by simp at hj
  | s :: ss, b :: bs, .cons hb hrest, mask, hscan, 0, sB, hj, hm, tB, pB, htB, hpB, hgB => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [maskBit, beq_iff_eq] at hm
    have hne0 : (mask == 0) = false := by
      cases h0 : (mask == 0)
      · rfl
      · have hz : mask = 0 := beq_iff_eq.mp h0
        subst hz; simp at hm
    obtain ⟨hbEmp, hbMin, hbMax⟩ := computeSiteBBox_sound hb htB hpB hgB
    unfold scanBBoxMask at hscan
    have hbit0 : ((mask &&& 1) == 0) = false := by
      rw [hm]; rfl
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hbit0, hbEmp, Bool.or_self,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hscan
    obtain ⟨⟨hbMod, hsep⟩, _⟩ := hscan
    refine ⟨by omega, ?_⟩
    rcases hsep with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  | s :: ss, b :: bs, .cons _ hrest, mask, hscan, j + 1, sB, hj, hm, tB, pB, htB, hpB, hgB => by
    simp only [List.getElem?_cons_succ] at hj
    unfold maskBit at hm
    cases h0 : (mask == 0)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hm
      unfold scanBBoxMask at hscan
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hscan
      exact scanBBoxMask_sound hrest (mask >>> 1) hscan.2 j sB hj hm tB pB htB hpB hgB
    · simp [h0] at hm

theorem checkBBoxRow_sound {modW : Nat} {sA : SiteAccessSpec} {bA : SiteBBox}
    {lenA lenB : Nat} {specs : List SiteAccessSpec} {bbs : List SiteBBox} {mask : Nat}
    (hbA : computeSiteBBox sA.ntid sA.parts sA.guardFn sA.addrFn = bA)
    (hValid : ValidSiteBBoxes specs bbs)
    (hRow : checkBBoxRow modW bA lenA lenB bbs mask = true) :
    ∀ (j : Nat) (sB : SiteAccessSpec),
      specs[j]? = some sB →
      maskBit mask j = true →
      ∀ tA pA tB pB : Nat,
        tA < sA.ntid → pA < sA.parts → tB < sB.ntid → pB < sB.parts →
        sA.guardFn tA pA = true → sB.guardFn tB pB = true →
        DisjointMod (modW : Int) (sA.addrFn tA pA : Int) (lenA : Int)
          (sB.addrFn tB pB : Int) (lenB : Int) := by
  intro j sB hj hm tA pA tB pB htA hpA htB hpB hgA hgB
  obtain ⟨hAEmp, hAMin, hAMax⟩ := computeSiteBBox_sound hbA htA hpA hgA
  unfold checkBBoxRow at hRow
  simp only [hAEmp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hRow
  obtain ⟨⟨hlenA, hlenB⟩, hAMod, hscan⟩ := hRow
  obtain ⟨hBMod, hsep⟩ := scanBBoxMask_sound hValid mask hscan j sB hj hm tB pB htB hpB hgB
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-! ### Offset-Factored Site Tables & Bounding Boxes (`O(1)` Shift Reuse Across Tiles/Stages) -/

def shiftPairs (off : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  xs.map fun p => (p.1, p.2 + off)

def CoversSite (ntid parts : Nat) (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat)
    (table : List (Nat × Nat)) : Prop :=
  ∀ t p : Nat, t < ntid → p < parts → guardFn t p = true → (t, addrFn t p) ∈ table

theorem coversSite_of_sortPairs {ntid parts : Nat}
    {guardFn : Nat → Nat → Bool} {addrFn : Nat → Nat → Nat} {table : List (Nat × Nat)}
    (h : sortPairs (buildThreadPartPairs ntid parts guardFn addrFn) = table) :
    CoversSite ntid parts guardFn addrFn table := by
  intro t p ht hp hg
  rw [← h, mem_sortPairs]
  unfold buildThreadPartPairs
  rw [List.mem_flatMap]
  refine ⟨t, List.mem_range.mpr ht, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨p, List.mem_range.mpr hp, by simp [hg]⟩

theorem coversSite_shift {ntid parts : Nat}
    {guardFn : Nat → Nat → Bool} {baseAddr : Nat → Nat → Nat} {baseTable : List (Nat × Nat)}
    (hc : CoversSite ntid parts guardFn baseAddr baseTable) (off : Nat) :
    CoversSite ntid parts guardFn (fun t p => baseAddr t p + off) (shiftPairs off baseTable) := by
  intro t p ht hp hg
  unfold shiftPairs
  exact List.mem_map.mpr ⟨(t, baseAddr t p), hc t p ht hp hg, rfl⟩

theorem disjoint_of_covers {modW : Nat} {diffTid : Bool}
    {ntidA partsA lenA ntidB partsB lenB : Nat}
    {guardA : Nat → Nat → Bool} {addrA : Nat → Nat → Nat}
    {guardB : Nat → Nat → Bool} {addrB : Nat → Nat → Nat}
    {tableA tableB : List (Nat × Nat)}
    (hA : CoversSite ntidA partsA guardA addrA tableA)
    (hB : CoversSite ntidB partsB guardB addrB tableB)
    (hchk : checkPreSortedDisjoint modW diffTid lenA lenB tableA tableB = true) :
    ∀ tA pA tB pB : Nat,
      tA < ntidA → pA < partsA → tB < ntidB → pB < partsB →
      guardA tA pA = true → guardB tB pB = true →
      (diffTid = false ∨ tA ≠ tB) →
      DisjointMod (modW : Int) (addrA tA pA : Int) (lenA : Int) (addrB tB pB : Int) (lenB : Int) := by
  unfold checkPreSortedDisjoint checkSortedSpans at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨_, _⟩, hscan⟩ := hchk
  set itemsA := tableA.map fun (ow, lo) => SpanItem.mk false ow lo (lo + lenA)
  set itemsB := tableB.map fun (ow, lo) => SpanItem.mk true ow lo (lo + lenB)
  set merged := mergeSpans 16384 itemsA itemsB
  obtain ⟨hwf, hdisj⟩ := scanSortedSpans_spec merged 0 0 0 0 0 0 0 []
    (Nat.le_refl 0) (Nat.le_refl 0)
    (by simp) (by simp) (by simp) (by simp) hscan
  simp only [List.nil_append] at hwf hdisj
  intro tA pA tB pB htA hpA htB hpB hgA hgB hok
  have hpA_mem : (tA, addrA tA pA) ∈ tableA := hA tA pA htA hpA hgA
  have hpB_mem : (tB, addrB tB pB) ∈ tableB := hB tB pB htB hpB hgB
  let sA : SpanItem := ⟨false, tA, addrA tA pA, addrA tA pA + lenA⟩
  let sB : SpanItem := ⟨true, tB, addrB tB pB, addrB tB pB + lenB⟩
  have hsA : sA ∈ merged := (mem_mergeSpans _ itemsA itemsB sA).mpr
    (Or.inl (List.mem_map.mpr ⟨(tA, addrA tA pA), hpA_mem, rfl⟩))
  have hsB : sB ∈ merged := (mem_mergeSpans _ itemsA itemsB sB).mpr
    (Or.inr (List.mem_map.mpr ⟨(tB, addrB tB pB), hpB_mem, rfl⟩))
  obtain ⟨hltA, hhiMA⟩ := hwf sA hsA
  obtain ⟨hltB, hhiMB⟩ := hwf sB hsB
  have hsep := hdisj sA hsA sB hsB rfl rfl hok
  change addrA tA pA < addrA tA pA + lenA at hltA
  change addrA tA pA + lenA ≤ modW at hhiMA
  change addrB tB pB < addrB tB pB + lenB at hltB
  change addrB tB pB + lenB ≤ modW at hhiMB
  change addrA tA pA + lenA ≤ addrB tB pB ∨ addrB tB pB + lenB ≤ addrA tA pA at hsep
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

def CoversBBox (ntid parts : Nat) (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat)
    (b : SiteBBox) : Prop :=
  (b.empty = true → ∀ t p : Nat, t < ntid → p < parts → guardFn t p = false) ∧
  (b.empty = false → ∀ t p : Nat, t < ntid → p < parts → guardFn t p = true →
    b.minLo ≤ addrFn t p ∧ addrFn t p ≤ b.maxLo)

theorem coversBBox_of_compute {ntid parts : Nat}
    {guardFn : Nat → Nat → Bool} {addrFn : Nat → Nat → Nat} {b : SiteBBox}
    (hb : computeSiteBBox ntid parts guardFn addrFn = b) :
    CoversBBox ntid parts guardFn addrFn b := by
  subst hb
  constructor
  · intro hemp t p ht hp
    cases hg : guardFn t p
    · rfl
    · exfalso
      unfold computeSiteBBox at hemp
      rcases hl : buildThreadPartPairs ntid parts guardFn addrFn with _ | ⟨⟨ow0, lo0⟩, rest⟩
      · have hm : (t, addrFn t p) ∈ buildThreadPartPairs ntid parts guardFn addrFn := by
          unfold buildThreadPartPairs
          rw [List.mem_flatMap]; refine ⟨t, List.mem_range.mpr ht, ?_⟩
          rw [List.mem_filterMap]; exact ⟨p, List.mem_range.mpr hp, by simp [hg]⟩
        rw [hl] at hm; cases hm
      · rw [hl] at hemp
        obtain ⟨he, _, _, _⟩ := foldSiteBBox_spec rest lo0 lo0 (Nat.le_refl lo0)
        rw [he] at hemp; cases hemp
  · intro _ t p ht hp hg
    have hs := computeSiteBBox_sound (addrFn := addrFn) rfl ht hp hg
    exact ⟨hs.2.1, hs.2.2⟩

def bboxOfTable : List (Nat × Nat) → SiteBBox
  | [] => ⟨true, 0, 0⟩
  | (_, lo0) :: rest => foldSiteBBox rest lo0 lo0

theorem coversBBox_of_coversSite {ntid parts : Nat}
    {guardFn : Nat → Nat → Bool} {addrFn : Nat → Nat → Nat}
    {table : List (Nat × Nat)} {b : SiteBBox}
    (hc : CoversSite ntid parts guardFn addrFn table)
    (hb : bboxOfTable table = b) :
    CoversBBox ntid parts guardFn addrFn b := by
  subst hb
  constructor
  · intro hemp t p ht hp
    cases hg : guardFn t p
    · rfl
    · exfalso
      have hmem := hc t p ht hp hg
      unfold bboxOfTable at hemp
      rcases hl : table with _ | ⟨⟨ow0, lo0⟩, rest⟩
      · rw [hl] at hmem; cases hmem
      · rw [hl] at hemp
        obtain ⟨he, _, _, _⟩ := foldSiteBBox_spec rest lo0 lo0 (Nat.le_refl lo0)
        rw [he] at hemp; cases hemp
  · intro _ t p ht hp hg
    have hmem := hc t p ht hp hg
    unfold bboxOfTable
    rcases hl : table with _ | ⟨⟨ow0, lo0⟩, rest⟩
    · rw [hl] at hmem; cases hmem
    · obtain ⟨_, hmn, hmx, hall⟩ := foldSiteBBox_spec rest lo0 lo0 (Nat.le_refl lo0)
      rw [hl] at hmem
      rcases List.mem_cons.mp hmem with heq | hrest
      · cases heq; exact ⟨hmn, hmx⟩
      · exact hall _ hrest

theorem coversBBox_shift {ntid parts mn mx : Nat}
    {guardFn : Nat → Nat → Bool} {baseAddr : Nat → Nat → Nat}
    (hb : CoversBBox ntid parts guardFn baseAddr ⟨false, mn, mx⟩) (off : Nat) :
    CoversBBox ntid parts guardFn (fun t p => baseAddr t p + off) ⟨false, mn + off, mx + off⟩ := by
  constructor
  · intro hemp; cases hemp
  · intro _ t p ht hp hg
    obtain ⟨h1, h2⟩ := hb.2 rfl t p ht hp hg
    dsimp only at h1 h2 ⊢
    exact ⟨by omega, by omega⟩

inductive ValidSiteBBoxesCov : List SiteAccessSpec → List SiteBBox → Prop
  | nil : ValidSiteBBoxesCov [] []
  | cons {s : SiteAccessSpec} {b : SiteBBox} {ss : List SiteAccessSpec} {bs : List SiteBBox} :
      CoversBBox s.ntid s.parts s.guardFn s.addrFn b →
      ValidSiteBBoxesCov ss bs →
      ValidSiteBBoxesCov (s :: ss) (b :: bs)

def maskBitFast : Nat → Nat → Bool
  | mask, 0 => Nat.beq (mask % 2) 1
  | mask, j + 1 => if Nat.beq mask 0 then false else maskBitFast (mask / 2) j

def scanBBoxMaskFast (modW maxHiA minA lenB : Nat) : List SiteBBox → Nat → Bool
  | [], _ => true
  | bB :: rest, mask =>
    if Nat.beq mask 0 then true
    else
      let ok :=
        if Nat.beq (mask % 2) 0 || bB.empty then true
        else Nat.ble (bB.maxLo + lenB) modW && (Nat.ble maxHiA bB.minLo || Nat.ble (bB.maxLo + lenB) minA)
      ok && scanBBoxMaskFast modW maxHiA minA lenB rest (mask / 2)

def checkBBoxRowFast (modW : Nat) (bA : SiteBBox) (lenA lenB : Nat)
    (bbs : List SiteBBox) (mask : Nat) : Bool :=
  Nat.ble 1 lenA && Nat.ble 1 lenB &&
  if bA.empty then true
  else Nat.ble (bA.maxLo + lenA) modW && scanBBoxMaskFast modW (bA.maxLo + lenA) bA.minLo lenB bbs mask

private theorem scanBBoxMaskFast_sound {modW maxHiA minA lenB : Nat} :
    ∀ {specs : List SiteAccessSpec} {bbs : List SiteBBox},
      ValidSiteBBoxesCov specs bbs →
      ∀ (mask : Nat),
        scanBBoxMaskFast modW maxHiA minA lenB bbs mask = true →
        ∀ (j : Nat) (sB : SiteAccessSpec),
          specs[j]? = some sB →
          maskBitFast mask j = true →
          ∀ tB pB : Nat,
            tB < sB.ntid → pB < sB.parts → sB.guardFn tB pB = true →
            sB.addrFn tB pB + lenB ≤ modW ∧ (maxHiA ≤ sB.addrFn tB pB ∨ sB.addrFn tB pB + lenB ≤ minA)
  | _, _, .nil, _, _, j, _, hj, _, _, _, _, _, _ => by simp at hj
  | s :: ss, b :: bs, .cons hb hrest, mask, hscan, 0, sB, hj, hm, tB, pB, htB, hpB, hgB => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    unfold maskBitFast at hm
    have hm1 : mask % 2 = 1 := Nat.beq_eq.mp hm
    have hne0 : Nat.beq mask 0 = false := by
      cases h0 : Nat.beq mask 0
      · rfl
      · have hz : mask = 0 := Nat.beq_eq.mp h0
        omega
    have hbEmp : b.empty = false := by
      cases he : b.empty
      · rfl
      · have hgf := hb.1 he tB pB htB hpB
        rw [hgf] at hgB; cases hgB
    obtain ⟨hbMin, hbMax⟩ := hb.2 hbEmp tB pB htB hpB hgB
    unfold scanBBoxMaskFast at hscan
    have hbit0 : Nat.beq (mask % 2) 0 = false := by
      rw [hm1]; rfl
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hbit0, hbEmp, Bool.or_self, Bool.and_eq_true] at hscan
    obtain ⟨⟨hbMod, hsep⟩, _⟩ := hscan
    have hbMod' : b.maxLo + lenB ≤ modW := Nat.le_of_ble_eq_true hbMod
    refine ⟨by omega, ?_⟩
    rcases Bool.or_eq_true_iff.mp hsep with h1 | h2
    · have h1' := Nat.le_of_ble_eq_true h1; exact Or.inl (by omega)
    · have h2' := Nat.le_of_ble_eq_true h2; exact Or.inr (by omega)
  | s :: ss, b :: bs, .cons _ hrest, mask, hscan, j + 1, sB, hj, hm, tB, pB, htB, hpB, hgB => by
    simp only [List.getElem?_cons_succ] at hj
    unfold maskBitFast at hm
    cases h0 : Nat.beq mask 0
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hm
      unfold scanBBoxMaskFast at hscan
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hscan
      exact scanBBoxMaskFast_sound hrest (mask / 2) hscan.2 j sB hj hm tB pB htB hpB hgB
    · simp [h0] at hm

theorem checkBBoxRowFast_sound {modW : Nat} {sA : SiteAccessSpec} {bA : SiteBBox}
    {lenA lenB : Nat} {specs : List SiteAccessSpec} {bbs : List SiteBBox} {mask : Nat}
    (hbA : CoversBBox sA.ntid sA.parts sA.guardFn sA.addrFn bA)
    (hValid : ValidSiteBBoxesCov specs bbs)
    (hRow : checkBBoxRowFast modW bA lenA lenB bbs mask = true) :
    ∀ (j : Nat) (sB : SiteAccessSpec),
      specs[j]? = some sB →
      maskBitFast mask j = true →
      ∀ tA pA tB pB : Nat,
        tA < sA.ntid → pA < sA.parts → tB < sB.ntid → pB < sB.parts →
        sA.guardFn tA pA = true → sB.guardFn tB pB = true →
        DisjointMod (modW : Int) (sA.addrFn tA pA : Int) (lenA : Int)
          (sB.addrFn tB pB : Int) (lenB : Int) := by
  intro j sB hj hm tA pA tB pB htA hpA htB hpB hgA hgB
  have hAEmp : bA.empty = false := by
    cases he : bA.empty
    · rfl
    · have hgf := hbA.1 he tA pA htA hpA
      rw [hgf] at hgA; cases hgA
  obtain ⟨hAMin, hAMax⟩ := hbA.2 hAEmp tA pA htA hpA hgA
  unfold checkBBoxRowFast at hRow
  simp only [hAEmp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hRow
  obtain ⟨⟨hlenA, hlenB⟩, hAMod, hscan⟩ := hRow
  have hlenA' := Nat.le_of_ble_eq_true hlenA
  have hlenB' := Nat.le_of_ble_eq_true hlenB
  have hAMod' := Nat.le_of_ble_eq_true hAMod
  obtain ⟨hBMod, hsep⟩ := scanBBoxMaskFast_sound hValid mask hscan j sB hj hm tB pB htB hpB hgB
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-! ## 3. Public DLF & DRF Certificate Records (Three-Layer Bug/Safe-Domain Support) -/

/-- Per-obligation verification status in an exported `DLF` or `DRF` certificate:
- `.proved`: holds unconditionally under the original `memSpec.pre` contract;
- `.safeDomainOnly issueId note`: fails under the raw upstream contract due to real upstream bug
  `issueId` (accompanied by a formal counterexample disproof theorem in `Certificate.lean`), and
  holds under the explicit `SafeFromIssue*` safe-domain predicate. -/
inductive ObligationVerdict where
  | proved
  | safeDomainOnly (issueId : String) (note : String)
  deriving DecidableEq, Repr

def ObligationVerdict.isUnconditional : ObligationVerdict → Bool
  | .proved => true
  | .safeDomainOnly _ _ => false

def ObligationVerdict.holdsOnSafeDomain : ObligationVerdict → Bool
  | .proved => true
  | .safeDomainOnly issueId _ => !issueId.isEmpty

/-- Record for one (or a grouped batch `count` of) synchronization deadlock-freedom VC(s). -/
structure DlfVcCert where
  idx     : Nat
  name    : String
  verdict : ObligationVerdict
  count   : Nat := 1
  deriving DecidableEq, Repr

/-- Complete public DLF certificate metadata for one compiled kernel instance. -/
structure KernelDlfCert where
  kernelName         : String
  instanceTag        : String
  arch               : String
  loweredModule      : String
  ptxPath            : String
  ntid               : Nat
  totalObligations   : Nat
  unconditionalCount : Nat
  knownIssues        : List String := []
  vcs                : List DlfVcCert

def KernelDlfCert.coveredCount (c : KernelDlfCert) : Nat :=
  c.vcs.foldl (fun acc v => acc + v.count) 0

def KernelDlfCert.allUnconditional (c : KernelDlfCert) : Bool :=
  c.knownIssues.isEmpty &&
  c.unconditionalCount == c.totalObligations &&
  c.coveredCount == c.totalObligations &&
  c.vcs.all (fun v => 0 < v.count && v.verdict.isUnconditional)

def KernelDlfCert.allSafeDomainHold (c : KernelDlfCert) : Bool :=
  c.coveredCount == c.totalObligations &&
  c.vcs.all (fun v => 0 < v.count && v.verdict.holdsOnSafeDomain)

theorem KernelDlfCert.every_vc_unconditional {c : KernelDlfCert}
    (h : c.allUnconditional = true) :
    ∀ v ∈ c.vcs, v.verdict = .proved := by
  simp only [KernelDlfCert.allUnconditional, Bool.and_eq_true, List.all_eq_true] at h
  intro v hv
  have h1 := (h.2 v hv).2
  cases h2 : v.verdict <;> simp [ObligationVerdict.isUnconditional, h2] at h1 ⊢

/-- Record for one (or a grouped batch `count` of) DRF verification obligation(s). -/
structure DrfObligationCert where
  idx      : Nat
  category : String
  name     : String
  verdict  : ObligationVerdict
  count    : Nat := 1
  deriving DecidableEq, Repr

/-- Complete public DRF certificate metadata for one compiled kernel instance. -/
structure KernelDrfCert where
  kernelName         : String
  instanceTag        : String
  arch               : String
  loweredModule      : String
  ptxPath            : String
  ntid               : Nat
  gridGoals          : Nat
  raceQueries        : Nat
  auxObligations     : Nat
  unconditionalCount : Nat
  knownIssues        : List String := []
  obligations        : List DrfObligationCert

def KernelDrfCert.totalObligations (c : KernelDrfCert) : Nat :=
  c.gridGoals + c.raceQueries + c.auxObligations

def KernelDrfCert.coveredCount (c : KernelDrfCert) : Nat :=
  c.obligations.foldl (fun acc o => acc + o.count) 0

def KernelDrfCert.allUnconditional (c : KernelDrfCert) : Bool :=
  c.knownIssues.isEmpty &&
  c.unconditionalCount == c.totalObligations &&
  c.coveredCount == c.totalObligations &&
  c.obligations.all (fun o => 0 < o.count && o.verdict.isUnconditional)

def KernelDrfCert.allSafeDomainHold (c : KernelDrfCert) : Bool :=
  c.coveredCount == c.totalObligations &&
  c.obligations.all (fun o => 0 < o.count && o.verdict.holdsOnSafeDomain)

theorem KernelDrfCert.every_obligation_unconditional {c : KernelDrfCert}
    (h : c.allUnconditional = true) :
    ∀ o ∈ c.obligations, o.verdict = .proved := by
  simp only [KernelDrfCert.allUnconditional, Bool.and_eq_true, List.all_eq_true] at h
  intro o ho
  have h1 := (h.2 o ho).2
  cases h2 : o.verdict <;> simp [ObligationVerdict.isUnconditional, h2] at h1 ⊢

structure FactKeep (P : Prop) : Prop where
  val : P

theorem neg_eq_false_of_pos {P : Prop} (h : P) : (¬ P) = False :=
  eq_false (fun hn => hn h)

theorem emod_le_pred_of_pos (a k : Int) (hk : 0 < k) : a % k ≤ k - 1 := by
  have := Int.emod_lt_of_pos a hk
  omega

theorem emod_le_of_nonneg (a k : Int) (ha : 0 ≤ a) (hk : 0 ≤ k) : a % k ≤ a := by
  have h1 := Int.mul_ediv_add_emod a k
  have h2 : 0 ≤ k * (a / k) := Int.mul_nonneg hk (Int.ediv_nonneg ha hk)
  omega

/-! ## 4. Fast `Nat.ble`/`Nat.beq` Site-Graph & Same-Thread-Parts Disjointness Checkers -/

private theorem nat_ble_true_iff : ∀ a b : Nat, Nat.ble a b = true ↔ a ≤ b
  | 0, _ => by simp [Nat.ble]
  | _ + 1, 0 => by simp [Nat.ble]
  | a + 1, b + 1 => by simp [Nat.ble, nat_ble_true_iff a b]

private theorem mem_reverseAux {α : Type} : ∀ (acc ys : List α) (x : α),
    x ∈ acc.reverseAux ys ↔ x ∈ acc ∨ x ∈ ys
  | [], ys, x => by simp [List.reverseAux]
  | a :: as, ys, x => by
    simp only [List.reverseAux, mem_reverseAux as (a :: ys) x, List.mem_cons]
    tauto

def natMaxFast (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

def natMinFast (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

private theorem natMaxFast_eq (a b : Nat) : natMaxFast a b = max a b := by
  unfold natMaxFast
  cases h : Nat.ble a b
  · have hle : ¬ (a ≤ b) := fun h1 => by rw [(nat_ble_true_iff a b).mpr h1] at h; cases h
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have hle : a ≤ b := (nat_ble_true_iff a b).mp h
    simp only [↓reduceIte]; omega

private theorem natMinFast_eq (a b : Nat) : natMinFast a b = min a b := by
  unfold natMinFast
  cases h : Nat.ble a b
  · have hle : ¬ (a ≤ b) := fun h1 => by rw [(nat_ble_true_iff a b).mpr h1] at h; cases h
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have hle : a ≤ b := (nat_ble_true_iff a b).mp h
    simp only [↓reduceIte]; omega

def splitPairsFast : List (Nat × Nat) → List (Nat × Nat) × List (Nat × Nat)
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: zs =>
    let r := splitPairsFast zs
    (x :: r.1, y :: r.2)

private theorem mem_splitPairsFast : ∀ (zs : List (Nat × Nat)) (p : Nat × Nat),
    p ∈ zs ↔ p ∈ (splitPairsFast zs).1 ∨ p ∈ (splitPairsFast zs).2
  | [], p => by simp [splitPairsFast]
  | [x], p => by simp [splitPairsFast]
  | x :: y :: zs, p => by
    simp only [splitPairsFast, List.mem_cons]
    rw [mem_splitPairsFast zs p]
    tauto

def mergePairsFastAcc : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | _, [], ys, acc => acc.reverseAux ys
  | _, xs, [], acc => acc.reverseAux xs
  | 0, x :: xs, y :: ys, acc => acc.reverseAux ((x :: xs) ++ (y :: ys))
  | fuel + 1, x :: xs, y :: ys, acc =>
    if Nat.ble x.2 y.2 then mergePairsFastAcc fuel xs (y :: ys) (x :: acc)
    else mergePairsFastAcc fuel (x :: xs) ys (y :: acc)

private theorem mem_mergePairsFastAcc :
    ∀ (fuel : Nat) (xs ys acc : List (Nat × Nat)) (p : Nat × Nat),
      p ∈ mergePairsFastAcc fuel xs ys acc ↔ p ∈ acc ∨ p ∈ xs ∨ p ∈ ys
  | _, [], ys, acc, p => by unfold mergePairsFastAcc; rw [mem_reverseAux]; simp only [List.not_mem_nil]; tauto
  | _, x :: xs, [], acc, p => by unfold mergePairsFastAcc; rw [mem_reverseAux]; simp only [List.not_mem_nil]; tauto
  | 0, x :: xs, y :: ys, acc, p => by unfold mergePairsFastAcc; rw [mem_reverseAux, List.mem_append]
  | fuel + 1, x :: xs, y :: ys, acc, p => by
    simp only [mergePairsFastAcc]
    split_ifs
    · rw [mem_mergePairsFastAcc fuel xs (y :: ys) (x :: acc) p]
      simp only [List.mem_cons]; tauto
    · rw [mem_mergePairsFastAcc fuel (x :: xs) ys (y :: acc) p]
      simp only [List.mem_cons]; tauto

def sortPairsFastFuel : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let r := splitPairsFast xs
    mergePairsFastAcc 16384 (sortPairsFastFuel fuel r.1) (sortPairsFastFuel fuel r.2) []

private theorem mem_sortPairsFastFuel : ∀ (fuel : Nat) (xs : List (Nat × Nat)) (p : Nat × Nat),
    p ∈ sortPairsFastFuel fuel xs ↔ p ∈ xs
  | 0, xs, p => Iff.rfl
  | _ + 1, [], p => Iff.rfl
  | _ + 1, [x], p => Iff.rfl
  | fuel + 1, x :: y :: zs, p => by
    unfold sortPairsFastFuel
    simp only [mem_mergePairsFastAcc, List.not_mem_nil, false_or, mem_sortPairsFastFuel fuel]
    exact (mem_splitPairsFast (x :: y :: zs) p).symm

def sortPairsFast (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  sortPairsFastFuel 15 xs

theorem mem_sortPairsFast (xs : List (Nat × Nat)) (p : Nat × Nat) :
    p ∈ sortPairsFast xs ↔ p ∈ xs :=
  mem_sortPairsFastFuel 15 xs p

def foldSiteBBoxFast : List (Nat × Nat) → Nat → Nat → SiteBBox
  | [], mn, mx => ⟨false, mn, mx⟩
  | (_, lo) :: rest, mn, mx => foldSiteBBoxFast rest (natMinFast mn lo) (natMaxFast mx lo)

private theorem foldSiteBBoxFast_eq : ∀ (xs : List (Nat × Nat)) (mn mx : Nat),
    foldSiteBBoxFast xs mn mx = foldSiteBBox xs mn mx
  | [], _, _ => rfl
  | (_, lo) :: rest, mn, mx => by
    simp only [foldSiteBBoxFast, foldSiteBBox, natMinFast_eq, natMaxFast_eq]
    exact foldSiteBBoxFast_eq rest (min mn lo) (max mx lo)

def bboxOfTableFast : List (Nat × Nat) → SiteBBox
  | [] => ⟨true, 0, 0⟩
  | (_, lo0) :: rest => foldSiteBBoxFast rest lo0 lo0

private theorem bboxOfTableFast_eq (tbl : List (Nat × Nat)) :
    bboxOfTableFast tbl = bboxOfTable tbl := by
  cases tbl with
  | nil => rfl
  | cons hd rest => exact foldSiteBBoxFast_eq rest hd.2 hd.2

private theorem nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  cases h1 : Nat.beq a b <;> cases h2 : (a == b)
  · rfl
  · rw [beq_iff_eq] at h2; rw [Nat.beq_eq.mpr h2] at h1; cases h1
  · rw [beq_iff_eq.mpr (Nat.beq_eq.mp h1)] at h2; cases h2
  · rfl

def boundForFast (diffOwner : Bool) (topOw topHi secHi owner : Nat) : Nat :=
  if diffOwner && Nat.beq owner topOw then secHi else topHi

private theorem boundForFast_eq (diffOwner : Bool) (topOw topHi secHi owner : Nat) :
    boundForFast diffOwner topOw topHi secHi owner = boundFor diffOwner topOw topHi secHi owner := by
  unfold boundForFast boundFor
  rw [nat_beq_eq_beq]

def updateTopFast (topOw topHi secHi ow hi : Nat) : Nat × Nat × Nat :=
  if Nat.beq ow topOw then (topOw, natMaxFast topHi hi, secHi)
  else if Nat.ble topHi hi then (ow, hi, topHi)
  else (topOw, topHi, natMaxFast secHi hi)

private theorem updateTopFast_eq (topOw topHi secHi ow hi : Nat) :
    updateTopFast topOw topHi secHi ow hi = updateTop topOw topHi secHi ow hi := by
  unfold updateTopFast updateTop
  rw [nat_beq_eq_beq, natMaxFast_eq, natMaxFast_eq]
  cases h1 : (ow == topOw)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : Nat.ble topHi hi
    · have hle : ¬ (topHi ≤ hi) := fun hle => by rw [(nat_ble_true_iff topHi hi).mpr hle] at h2; cases h2
      simp only [Bool.false_eq_true, ↓reduceIte, hle]
    · have hle : topHi ≤ hi := (nat_ble_true_iff topHi hi).mp h2
      simp only [↓reduceIte, hle]
  · simp only [↓reduceIte]

def scanSortedSpansFast (modW : Nat) (diffOwner : Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → List SpanItem → Bool
  | _, _, _, _, _, _, _, [] => true
  | prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, s :: rest =>
    if Nat.ble prevLo s.lo && Nat.ble (s.lo + 1) s.hi && Nat.ble s.hi modW then
      if s.isB then
        if Nat.ble (boundForFast diffOwner tAOw tAHi sAHi s.owner) s.lo then
          let u := updateTopFast tBOw tBHi sBHi s.owner s.hi
          scanSortedSpansFast modW diffOwner s.lo tAOw tAHi sAHi u.1 u.2.1 u.2.2 rest
        else false
      else
        if Nat.ble (boundForFast diffOwner tBOw tBHi sBHi s.owner) s.lo then
          let u := updateTopFast tAOw tAHi sAHi s.owner s.hi
          scanSortedSpansFast modW diffOwner s.lo u.1 u.2.1 u.2.2 tBOw tBHi sBHi rest
        else false
    else false

private theorem scanSortedSpansFast_imp {modW : Nat} {diffOwner : Bool} :
    ∀ (L : List SpanItem) (prevLo tAOw tAHi sAHi tBOw tBHi sBHi : Nat),
      scanSortedSpansFast modW diffOwner prevLo tAOw tAHi sAHi tBOw tBHi sBHi L = true →
      scanSortedSpans modW diffOwner prevLo tAOw tAHi sAHi tBOw tBHi sBHi L = true
  | [], _, _, _, _, _, _, _, _ => rfl
  | s :: rest, prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, h => by
    unfold scanSortedSpansFast at h
    unfold scanSortedSpans
    cases hc : (Nat.ble prevLo s.lo && Nat.ble (s.lo + 1) s.hi && Nat.ble s.hi modW)
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h
      simp only [Bool.and_eq_true, nat_ble_true_iff] at hc
      have hc' : (prevLo ≤ s.lo && s.lo < s.hi && s.hi ≤ modW) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hc', ↓reduceIte]
      cases hsB : s.isB
      · simp only [hsB, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hb : Nat.ble (boundForFast diffOwner tBOw tBHi sBHi s.owner) s.lo
        · simp [hb] at h
        · simp only [hb, ↓reduceIte] at h
          have hb' : boundFor diffOwner tBOw tBHi sBHi s.owner ≤ s.lo := by
            rw [← boundForFast_eq]; exact (nat_ble_true_iff _ _).mp hb
          simp only [hb', ↓reduceIte, ← updateTopFast_eq]
          exact scanSortedSpansFast_imp rest s.lo _ _ _ tBOw tBHi sBHi h
      · simp only [hsB, ↓reduceIte] at h ⊢
        cases hb : Nat.ble (boundForFast diffOwner tAOw tAHi sAHi s.owner) s.lo
        · simp [hb] at h
        · simp only [hb, ↓reduceIte] at h
          have hb' : boundFor diffOwner tAOw tAHi sAHi s.owner ≤ s.lo := by
            rw [← boundForFast_eq]; exact (nat_ble_true_iff _ _).mp hb
          simp only [hb', ↓reduceIte, ← updateTopFast_eq]
          exact scanSortedSpansFast_imp rest s.lo tAOw tAHi sAHi _ _ _ h

def mergeTwoTablesFastAcc (lenA lenB : Nat) :
    Nat → List (Nat × Nat) → List (Nat × Nat) → List SpanItem → List SpanItem
  | _, [], ys, acc => acc.reverseAux (ys.map fun (ow, lo) => SpanItem.mk true ow lo (lo + lenB))
  | _, xs, [], acc => acc.reverseAux (xs.map fun (ow, lo) => SpanItem.mk false ow lo (lo + lenA))
  | 0, x :: xs, y :: ys, acc =>
    acc.reverseAux (((x :: xs).map fun (ow, lo) => SpanItem.mk false ow lo (lo + lenA)) ++
                    ((y :: ys).map fun (ow, lo) => SpanItem.mk true ow lo (lo + lenB)))
  | fuel + 1, x :: xs, y :: ys, acc =>
    if Nat.ble x.2 y.2 then
      mergeTwoTablesFastAcc lenA lenB fuel xs (y :: ys) (SpanItem.mk false x.1 x.2 (x.2 + lenA) :: acc)
    else
      mergeTwoTablesFastAcc lenA lenB fuel (x :: xs) ys (SpanItem.mk true y.1 y.2 (y.2 + lenB) :: acc)

private theorem mem_mergeTwoTablesFastAcc {lenA lenB : Nat} :
    ∀ (fuel : Nat) (xs ys : List (Nat × Nat)) (acc : List SpanItem) (s : SpanItem),
      s ∈ mergeTwoTablesFastAcc lenA lenB fuel xs ys acc ↔
        s ∈ acc ∨
        s ∈ (xs.map fun (ow, lo) => SpanItem.mk false ow lo (lo + lenA)) ∨
        s ∈ (ys.map fun (ow, lo) => SpanItem.mk true ow lo (lo + lenB))
  | _, [], ys, acc, s => by unfold mergeTwoTablesFastAcc; rw [mem_reverseAux]; simp only [List.map_nil, List.not_mem_nil]; tauto
  | _, x :: xs, [], acc, s => by unfold mergeTwoTablesFastAcc; rw [mem_reverseAux]; simp only [List.map_nil, List.not_mem_nil]; tauto
  | 0, x :: xs, y :: ys, acc, s => by unfold mergeTwoTablesFastAcc; rw [mem_reverseAux, List.mem_append]
  | fuel + 1, x :: xs, y :: ys, acc, s => by
    simp only [mergeTwoTablesFastAcc]
    split_ifs
    · rw [mem_mergeTwoTablesFastAcc fuel xs (y :: ys) _ s]
      simp only [List.mem_cons, List.map_cons]; tauto
    · rw [mem_mergeTwoTablesFastAcc fuel (x :: xs) ys _ s]
      simp only [List.mem_cons, List.map_cons]; tauto

def checkPreSortedDisjointFast (modW : Nat) (diffTid : Bool) (lenA lenB : Nat)
    (tableA tableB : List (Nat × Nat)) : Bool :=
  Nat.ble 1 lenA && Nat.ble 1 lenB &&
  scanSortedSpansFast modW diffTid 0 0 0 0 0 0 0
    (mergeTwoTablesFastAcc lenA lenB 16384 tableA tableB [])

theorem disjoint_of_coversFast {modW : Nat} {diffTid : Bool}
    {ntidA partsA lenA ntidB partsB lenB : Nat}
    {guardA : Nat → Nat → Bool} {addrA : Nat → Nat → Nat}
    {guardB : Nat → Nat → Bool} {addrB : Nat → Nat → Nat}
    {tableA tableB : List (Nat × Nat)}
    (hA : CoversSite ntidA partsA guardA addrA tableA)
    (hB : CoversSite ntidB partsB guardB addrB tableB)
    (hchk : checkPreSortedDisjointFast modW diffTid lenA lenB tableA tableB = true) :
    ∀ tA pA tB pB : Nat,
      tA < ntidA → pA < partsA → tB < ntidB → pB < partsB →
      guardA tA pA = true → guardB tB pB = true →
      (diffTid = false ∨ tA ≠ tB) →
      DisjointMod (modW : Int) (addrA tA pA : Int) (lenA : Int) (addrB tB pB : Int) (lenB : Int) := by
  unfold checkPreSortedDisjointFast at hchk
  simp only [Bool.and_eq_true, nat_ble_true_iff] at hchk
  obtain ⟨⟨_, _⟩, hscanF⟩ := hchk
  have hscan := scanSortedSpansFast_imp _ 0 0 0 0 0 0 0 hscanF
  set merged := mergeTwoTablesFastAcc lenA lenB 16384 tableA tableB []
  obtain ⟨hwf, hdisj⟩ := scanSortedSpans_spec merged 0 0 0 0 0 0 0 []
    (Nat.le_refl 0) (Nat.le_refl 0)
    (by simp) (by simp) (by simp) (by simp) hscan
  simp only [List.nil_append] at hwf hdisj
  intro tA pA tB pB htA hpA htB hpB hgA hgB hok
  have hpA_mem : (tA, addrA tA pA) ∈ tableA := hA tA pA htA hpA hgA
  have hpB_mem : (tB, addrB tB pB) ∈ tableB := hB tB pB htB hpB hgB
  let sA : SpanItem := ⟨false, tA, addrA tA pA, addrA tA pA + lenA⟩
  let sB : SpanItem := ⟨true, tB, addrB tB pB, addrB tB pB + lenB⟩
  have hsA : sA ∈ merged := (mem_mergeTwoTablesFastAcc 16384 tableA tableB [] sA).mpr
    (Or.inr (Or.inl (List.mem_map.mpr ⟨(tA, addrA tA pA), hpA_mem, rfl⟩)))
  have hsB : sB ∈ merged := (mem_mergeTwoTablesFastAcc 16384 tableA tableB [] sB).mpr
    (Or.inr (Or.inr (List.mem_map.mpr ⟨(tB, addrB tB pB), hpB_mem, rfl⟩)))
  obtain ⟨hltA, hhiMA⟩ := hwf sA hsA
  obtain ⟨hltB, hhiMB⟩ := hwf sB hsB
  have hsep := hdisj sA hsA sB hsB rfl rfl hok
  change addrA tA pA < addrA tA pA + lenA at hltA
  change addrA tA pA + lenA ≤ modW at hhiMA
  change addrB tB pB < addrB tB pB + lenB at hltB
  change addrB tB pB + lenB ≤ modW at hhiMB
  change addrA tA pA + lenA ≤ addrB tB pB ∨ addrB tB pB + lenB ≤ addrA tA pA at hsep
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-- Same-thread distinct-parts byte-span disjointness ("two copies of one batch in one thread"). -/
def buildSingleThreadPartPairs (tid parts : Nat)
    (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) : List (Nat × Nat) :=
  (List.range parts).filterMap fun part =>
    if guardFn tid part then some (part, addrFn tid part) else none

def checkSameThreadPartsFast (modW ntid partsA lenA partsB lenB : Nat)
    (guardA : Nat → Nat → Bool) (addrA : Nat → Nat → Nat)
    (guardB : Nat → Nat → Bool) (addrB : Nat → Nat → Nat) : Bool :=
  (List.range ntid).all fun tid =>
    let tblA := sortPairsFast (buildSingleThreadPartPairs tid partsA guardA addrA)
    let tblB := sortPairsFast (buildSingleThreadPartPairs tid partsB guardB addrB)
    checkPreSortedDisjointFast modW true lenA lenB tblA tblB

theorem disjoint_of_checkSameThreadPartsFast {modW ntid partsA lenA partsB lenB : Nat}
    {guardA : Nat → Nat → Bool} {addrA : Nat → Nat → Nat}
    {guardB : Nat → Nat → Bool} {addrB : Nat → Nat → Nat}
    (hchk : checkSameThreadPartsFast modW ntid partsA lenA partsB lenB
      guardA addrA guardB addrB = true) :
    ∀ t pA pB : Nat,
      t < ntid → pA < partsA → pB < partsB →
      guardA t pA = true → guardB t pB = true →
      pA ≠ pB →
      DisjointMod (modW : Int) (addrA t pA : Int) (lenA : Int) (addrB t pB : Int) (lenB : Int) := by
  unfold checkSameThreadPartsFast at hchk
  rw [List.all_eq_true] at hchk
  intro t pA pB ht hpA hpB hgA hgB hne
  have ht_chk := hchk t (List.mem_range.mpr ht)
  dsimp only at ht_chk
  let gA' : Nat → Nat → Bool := fun p _ => guardA t p
  let aA' : Nat → Nat → Nat := fun p _ => addrA t p
  let gB' : Nat → Nat → Bool := fun p _ => guardB t p
  let aB' : Nat → Nat → Nat := fun p _ => addrB t p
  have hcovA : CoversSite partsA 1 gA' aA' (sortPairsFast (buildSingleThreadPartPairs t partsA guardA addrA)) := by
    intro p u hp hu hg
    rw [mem_sortPairsFast]
    unfold buildSingleThreadPartPairs
    rw [List.mem_filterMap]
    exact ⟨p, List.mem_range.mpr hp, by simp [gA'] at hg; simp [hg, aA']⟩
  have hcovB : CoversSite partsB 1 gB' aB' (sortPairsFast (buildSingleThreadPartPairs t partsB guardB addrB)) := by
    intro p u hp hu hg
    rw [mem_sortPairsFast]
    unfold buildSingleThreadPartPairs
    rw [List.mem_filterMap]
    exact ⟨p, List.mem_range.mpr hp, by simp [gB'] at hg; simp [hg, aB']⟩
  exact disjoint_of_coversFast hcovA hcovB ht_chk pA 0 pB 0 hpA (Nat.zero_lt_one) hpB (Nat.zero_lt_one)
    hgA hgB (Or.inr hne)

/-- Zero-`OfNat` ground `(owner, lo)` sequence and direct C++ kernel `Eq.refl true` checker
(`0` extra axioms, `0` `Meta.whnf` overhead, bounded per-batch `type_checker` cache). -/
inductive PairSeq : Type
  | nil : PairSeq
  | cons (ow lo : Nat) (tl : PairSeq) : PairSeq

def PairSeq.toList : PairSeq → List (Nat × Nat)
  | .nil => []
  | .cons ow lo tl => (ow, lo) :: tl.toList

def PairSeq.eqFast : PairSeq → PairSeq → Bool
  | .nil, .nil => true
  | .cons o1 l1 r1, .cons o2 l2 r2 =>
    cond (Nat.beq o1 o2) (cond (Nat.beq l1 l2) (PairSeq.eqFast r1 r2) false) false
  | _, _ => false

private theorem PairSeq.eq_of_eqFast : ∀ s1 s2 : PairSeq, s1.eqFast s2 = true → s1 = s2
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _ _, h => by cases h
  | .cons _ _ _, .nil, h => by cases h
  | .cons o1 l1 r1, .cons o2 l2 r2, h => by
    unfold PairSeq.eqFast at h
    cases ho : Nat.beq o1 o2
    · rw [ho] at h; cases h
    · rw [ho] at h; dsimp [cond] at h
      cases hl : Nat.beq l1 l2
      · rw [hl] at h; cases h
      · rw [hl] at h; dsimp [cond] at h
        rw [Nat.beq_eq.mp ho, Nat.beq_eq.mp hl, PairSeq.eq_of_eqFast r1 r2 h]

elab "raw_pairs!" s:str : term => do
  let txt := s.getString
  if txt.isEmpty then
    return Lean.mkConst ``PairSeq.nil
  let items := txt.splitOn ","
  let nilE := Lean.mkConst ``PairSeq.nil
  let consE := Lean.mkConst ``PairSeq.cons
  return items.foldr (init := nilE) fun item acc =>
    match item.splitOn ":" with
    | [owS, loS] =>
      Lean.mkApp3 consE (Lean.mkRawNatLit owS.toNat!) (Lean.mkRawNatLit loS.toNat!) acc
    | _ => acc

elab "kernel_eq_true! " id:ident " : " lhs:term : command => do
  let lhsE ← Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm lhs (some (Lean.mkConst ``Bool))
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars e
  let ns ← Lean.MonadResolveName.getCurrNamespace
  let declName := ns ++ id.getId
  let boolTy := Lean.mkConst ``Bool
  let trueVal := Lean.mkConst ``Bool.true
  let eqTy := Lean.mkApp3 (Lean.mkConst ``Eq [1]) boolTy lhsE trueVal
  let reflPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) boolTy trueVal
  Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .thmDecl {
    name := declName
    levelParams := []
    type := eqTy
    value := reflPrf
  }

def PairSeq.revAux : PairSeq → PairSeq → PairSeq
  | .nil, acc => acc
  | .cons o l r, acc => PairSeq.revAux r (.cons o l acc)

private theorem mem_pairSeq_revAux : ∀ (xs acc : PairSeq) (p : Nat × Nat),
    p ∈ (xs.revAux acc).toList ↔ p ∈ xs.toList ∨ p ∈ acc.toList
  | .nil, acc, p => by simp [PairSeq.revAux, PairSeq.toList]
  | .cons o l r, acc, p => by
    unfold PairSeq.revAux
    rw [mem_pairSeq_revAux r (.cons o l acc) p]
    simp only [PairSeq.toList, List.mem_cons]
    tauto

def PairSeq.append : PairSeq → PairSeq → PairSeq
  | .nil, ys => ys
  | .cons o l r, ys => .cons o l (PairSeq.append r ys)

private theorem mem_pairSeq_append : ∀ (xs ys : PairSeq) (p : Nat × Nat),
    p ∈ (xs.append ys).toList ↔ p ∈ xs.toList ∨ p ∈ ys.toList
  | .nil, ys, p => by simp [PairSeq.append, PairSeq.toList]
  | .cons o l r, ys, p => by
    simp only [PairSeq.append, PairSeq.toList, List.mem_cons, mem_pairSeq_append r ys p]
    tauto

def splitPairSeqTR : PairSeq → PairSeq → PairSeq → PairSeq × PairSeq
  | .nil, a, b => (a.revAux .nil, b.revAux .nil)
  | .cons o1 l1 .nil, a, b => ((PairSeq.cons o1 l1 a).revAux .nil, b.revAux .nil)
  | .cons o1 l1 (.cons o2 l2 zs), a, b => splitPairSeqTR zs (.cons o1 l1 a) (.cons o2 l2 b)

private theorem mem_splitPairSeqTR : ∀ (zs a b : PairSeq) (p : Nat × Nat),
    (p ∈ (splitPairSeqTR zs a b).1.toList ∨ p ∈ (splitPairSeqTR zs a b).2.toList) ↔
      (p ∈ zs.toList ∨ p ∈ a.toList ∨ p ∈ b.toList)
  | .nil, a, b, p => by
    unfold splitPairSeqTR
    simp only [mem_pairSeq_revAux, PairSeq.toList, List.not_mem_nil, or_false, false_or]
  | .cons o1 l1 .nil, a, b, p => by
    unfold splitPairSeqTR
    simp only [mem_pairSeq_revAux, PairSeq.toList, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  | .cons o1 l1 (.cons o2 l2 zs), a, b, p => by
    unfold splitPairSeqTR
    rw [mem_splitPairSeqTR zs (.cons o1 l1 a) (.cons o2 l2 b) p]
    simp only [PairSeq.toList, List.mem_cons]
    tauto

def mergePairSeqTR : Nat → PairSeq → PairSeq → PairSeq → PairSeq
  | _, .nil, ys, acc => acc.revAux ys
  | _, xs, .nil, acc => acc.revAux xs
  | 0, xs, ys, acc => acc.revAux (xs.append ys)
  | fuel + 1, .cons o1 l1 xs, .cons o2 l2 ys, acc =>
    cond (Nat.ble l1 l2)
      (mergePairSeqTR fuel xs (.cons o2 l2 ys) (.cons o1 l1 acc))
      (mergePairSeqTR fuel (.cons o1 l1 xs) ys (.cons o2 l2 acc))

private theorem mem_mergePairSeqTR : ∀ (fuel : Nat) (xs ys acc : PairSeq) (p : Nat × Nat),
    p ∈ (mergePairSeqTR fuel xs ys acc).toList ↔
      p ∈ acc.toList ∨ p ∈ xs.toList ∨ p ∈ ys.toList
  | _, .nil, ys, acc, p => by
    unfold mergePairSeqTR; rw [mem_pairSeq_revAux]; simp only [PairSeq.toList, List.not_mem_nil]; tauto
  | _, .cons o1 l1 xs, .nil, acc, p => by
    unfold mergePairSeqTR; rw [mem_pairSeq_revAux]; simp only [PairSeq.toList, List.not_mem_nil]; tauto
  | 0, .cons o1 l1 xs, .cons o2 l2 ys, acc, p => by
    unfold mergePairSeqTR; rw [mem_pairSeq_revAux, mem_pairSeq_append]
  | fuel + 1, .cons o1 l1 xs, .cons o2 l2 ys, acc, p => by
    unfold mergePairSeqTR
    cases Nat.ble l1 l2 <;> dsimp [cond]
    · rw [mem_mergePairSeqTR fuel (.cons o1 l1 xs) ys (.cons o2 l2 acc) p]
      simp only [PairSeq.toList, List.mem_cons]; tauto
    · rw [mem_mergePairSeqTR fuel xs (.cons o2 l2 ys) (.cons o1 l1 acc) p]
      simp only [PairSeq.toList, List.mem_cons]; tauto

def sortPairSeqTR : Nat → PairSeq → PairSeq
  | 0, xs => xs
  | _ + 1, .nil => .nil
  | _ + 1, .cons o l .nil => .cons o l .nil
  | fuel + 1, xs =>
    match splitPairSeqTR xs .nil .nil with
    | (l1, l2) => mergePairSeqTR 16384 (sortPairSeqTR fuel l1) (sortPairSeqTR fuel l2) .nil

private theorem mem_sortPairSeqTR : ∀ (fuel : Nat) (xs : PairSeq) (p : Nat × Nat),
    p ∈ (sortPairSeqTR fuel xs).toList ↔ p ∈ xs.toList
  | 0, xs, p => Iff.rfl
  | _ + 1, .nil, p => Iff.rfl
  | _ + 1, .cons o l .nil, p => Iff.rfl
  | fuel + 1, .cons o1 l1 (.cons o2 l2 zs), p => by
    unfold sortPairSeqTR
    have hs := mem_splitPairSeqTR (.cons o1 l1 (.cons o2 l2 zs)) .nil .nil p
    rcases hsp : splitPairSeqTR (.cons o1 l1 (.cons o2 l2 zs)) .nil .nil with ⟨l1, l2⟩
    rw [hsp] at hs
    dsimp only at hs ⊢
    rw [mem_mergePairSeqTR, mem_sortPairSeqTR fuel, mem_sortPairSeqTR fuel]
    simp only [PairSeq.toList, List.not_mem_nil, false_or, or_false] at hs ⊢
    exact hs

def collectPartSeqTR (tid : Nat) (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) :
    Nat → PairSeq → PairSeq
  | 0, acc => acc
  | p + 1, acc =>
    collectPartSeqTR tid guardFn addrFn p
      (cond (guardFn tid p) (.cons tid (addrFn tid p) acc) acc)

private theorem mem_collectPartSeqTR (tid : Nat) (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) :
    ∀ (parts : Nat) (acc : PairSeq) (q : Nat × Nat),
      q ∈ (collectPartSeqTR tid guardFn addrFn parts acc).toList ↔
        q ∈ acc.toList ∨ (∃ p < parts, guardFn tid p = true ∧ q = (tid, addrFn tid p))
  | 0, acc, q => by simp [collectPartSeqTR]
  | p + 1, acc, q => by
    unfold collectPartSeqTR
    rw [mem_collectPartSeqTR tid guardFn addrFn p _ q]
    cases hg : guardFn tid p <;> dsimp [cond]
    · constructor
      · rintro (ha | ⟨p', hp', hg', hq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨p', by omega, hg', hq⟩
      · rintro (ha | ⟨p', hp', hg', hq⟩)
        · exact Or.inl ha
        · by_cases he : p' = p
          · subst he; rw [hg] at hg'; cases hg'
          · exact Or.inr ⟨p', by omega, hg', hq⟩
    · simp only [PairSeq.toList, List.mem_cons]
      constructor
      · rintro ((hq | ha) | ⟨p', hp', hg', hq⟩)
        · exact Or.inr ⟨p, by omega, hg, hq⟩
        · exact Or.inl ha
        · exact Or.inr ⟨p', by omega, hg', hq⟩
      · rintro (ha | ⟨p', hp', hg', hq⟩)
        · exact Or.inl (Or.inr ha)
        · by_cases he : p' = p
          · subst he; exact Or.inl (Or.inl hq)
          · exact Or.inr ⟨p', by omega, hg', hq⟩

def collectSiteSeqTR (parts : Nat) (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) :
    Nat → PairSeq → PairSeq
  | 0, acc => acc
  | t + 1, acc =>
    collectSiteSeqTR parts guardFn addrFn t (collectPartSeqTR t guardFn addrFn parts acc)

private theorem mem_collectSiteSeqTR (parts : Nat) (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) :
    ∀ (ntid : Nat) (acc : PairSeq) (q : Nat × Nat),
      q ∈ (collectSiteSeqTR parts guardFn addrFn ntid acc).toList ↔
        q ∈ acc.toList ∨ (∃ t < ntid, ∃ p < parts, guardFn t p = true ∧ q = (t, addrFn t p))
  | 0, acc, q => by simp [collectSiteSeqTR]
  | t + 1, acc, q => by
    unfold collectSiteSeqTR
    rw [mem_collectSiteSeqTR parts guardFn addrFn t _ q, mem_collectPartSeqTR]
    constructor
    · rintro ((ha | ⟨p, hp, hg, hq⟩) | ⟨t', ht', p, hp, hg, hq⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨t, by omega, p, hp, hg, hq⟩
      · exact Or.inr ⟨t', by omega, p, hp, hg, hq⟩
    · rintro (ha | ⟨t', ht', p, hp, hg, hq⟩)
      · exact Or.inl (Or.inl ha)
      · by_cases he : t' = t
        · subst he; exact Or.inl (Or.inr ⟨p, hp, hg, hq⟩)
        · exact Or.inr ⟨t', by omega, p, hp, hg, hq⟩

def foldSeqBBoxTR : PairSeq → Nat → Nat → SiteBBox
  | .nil, mn, mx => ⟨false, mn, mx⟩
  | .cons _ lo rest, mn, mx =>
    cond (Nat.ble lo mn)
      (cond (Nat.ble mx lo) (foldSeqBBoxTR rest lo lo) (foldSeqBBoxTR rest lo mx))
      (cond (Nat.ble mx lo) (foldSeqBBoxTR rest mn lo) (foldSeqBBoxTR rest mn mx))

private theorem foldSeqBBoxTR_eq : ∀ (s : PairSeq) (mn mx : Nat),
    foldSeqBBoxTR s mn mx = foldSiteBBox s.toList mn mx
  | .nil, _, _ => rfl
  | .cons _ lo rest, mn, mx => by
    unfold foldSeqBBoxTR PairSeq.toList foldSiteBBox
    have hmin : (cond (Nat.ble lo mn) lo mn) = min mn lo := by
      cases h : Nat.ble lo mn <;> dsimp [cond]
      · have hle : ¬ (lo ≤ mn) := fun h1 => by rw [(nat_ble_true_iff lo mn).mpr h1] at h; cases h
        omega
      · have hle : lo ≤ mn := (nat_ble_true_iff lo mn).mp h
        omega
    have hmax : (cond (Nat.ble mx lo) lo mx) = max mx lo := by
      cases h : Nat.ble mx lo <;> dsimp [cond]
      · have hle : ¬ (mx ≤ lo) := fun h1 => by rw [(nat_ble_true_iff mx lo).mpr h1] at h; cases h
        omega
      · have hle : mx ≤ lo := (nat_ble_true_iff mx lo).mp h
        omega
    rw [← hmin, ← hmax]
    cases Nat.ble lo mn <;> cases Nat.ble mx lo <;> dsimp [cond] <;> apply foldSeqBBoxTR_eq

structure GroundSiteData where
  ntid    : Nat
  parts   : Nat
  len     : Nat
  guardFn : Nat → Nat → Bool
  addrFn  : Nat → Nat → Nat
  empty   : Bool
  minLo   : Nat
  maxLo   : Nat
  seq     : PairSeq

def checkGroundCoverOne (d : GroundSiteData) : Bool :=
  match sortPairSeqTR 15 (collectSiteSeqTR d.parts d.guardFn d.addrFn d.ntid .nil) with
  | .nil => d.empty && Nat.beq d.minLo 0 && Nat.beq d.maxLo 0 && PairSeq.eqFast .nil d.seq
  | .cons o0 l0 rest =>
    match foldSeqBBoxTR rest l0 l0 with
    | ⟨emp, mn, mx⟩ =>
      (!d.empty) && (!emp) && Nat.beq mn d.minLo && Nat.beq mx d.maxLo &&
      PairSeq.eqFast (.cons o0 l0 rest) d.seq

def checkGroundCoversList : List GroundSiteData → Bool
  | [] => true
  | d :: ds => cond (checkGroundCoverOne d) (checkGroundCoversList ds) false

theorem checkGroundCoverOne_sound {d : GroundSiteData} (h : checkGroundCoverOne d = true) :
    CoversSite d.ntid d.parts d.guardFn d.addrFn d.seq.toList ∧
    CoversBBox d.ntid d.parts d.guardFn d.addrFn ⟨d.empty, d.minLo, d.maxLo⟩ := by
  have hcov_raw : CoversSite d.ntid d.parts d.guardFn d.addrFn
      (sortPairSeqTR 15 (collectSiteSeqTR d.parts d.guardFn d.addrFn d.ntid .nil)).toList := by
    intro t p ht hp hg
    rw [mem_sortPairSeqTR, mem_collectSiteSeqTR]
    exact Or.inr ⟨t, ht, p, hp, hg, rfl⟩
  unfold checkGroundCoverOne at h
  rcases hs : sortPairSeqTR 15 (collectSiteSeqTR d.parts d.guardFn d.addrFn d.ntid .nil) with _ | ⟨o0, l0, rest⟩
  · rw [hs] at h hcov_raw
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hd_emp, hmn⟩, hmx⟩, heq⟩ := h
    have hseq := PairSeq.eq_of_eqFast _ _ heq
    rw [← hseq]
    refine ⟨hcov_raw, ?_⟩
    have hbb : bboxOfTable PairSeq.nil.toList = ⟨d.empty, d.minLo, d.maxLo⟩ := by
      simp [PairSeq.toList, bboxOfTable, hd_emp, Nat.beq_eq.mp hmn, Nat.beq_eq.mp hmx]
    exact coversBBox_of_coversSite hcov_raw hbb
  · rw [hs] at h hcov_raw
    dsimp only at h
    have hf_eq := foldSeqBBoxTR_eq rest l0 l0
    rcases hfb : foldSeqBBoxTR rest l0 l0 with ⟨emp, mn, mx⟩
    rw [hfb] at h hf_eq
    dsimp only at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hd_emp, hemp⟩, hmn⟩, hmx⟩, heq⟩ := h
    have hseq := PairSeq.eq_of_eqFast _ _ heq
    rw [← hseq]
    refine ⟨hcov_raw, ?_⟩
    have hbb : bboxOfTable (PairSeq.cons o0 l0 rest).toList = ⟨d.empty, d.minLo, d.maxLo⟩ := by
      simp only [PairSeq.toList, bboxOfTable, ← hf_eq, hd_emp, hemp, Nat.beq_eq.mp hmn, Nat.beq_eq.mp hmx]
    exact coversBBox_of_coversSite hcov_raw hbb

private theorem cond_false {α : Type} (x y : α) : cond false x y = y := rfl
private theorem cond_true {α : Type} (x y : α) : cond true x y = x := rfl

theorem checkGroundCoversList_sound {ds : List GroundSiteData}
    (h : checkGroundCoversList ds = true) {d : GroundSiteData} (hd : d ∈ ds) :
    CoversSite d.ntid d.parts d.guardFn d.addrFn d.seq.toList ∧
    CoversBBox d.ntid d.parts d.guardFn d.addrFn ⟨d.empty, d.minLo, d.maxLo⟩ := by
  induction ds with
  | nil => cases hd
  | cons x xs ih =>
    unfold checkGroundCoversList at h
    cases hx : checkGroundCoverOne x
    · rw [hx, cond_false] at h; cases h
    · rw [hx, cond_true] at h
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact checkGroundCoverOne_sound hx
      · exact ih h hmem

structure LiteBBox where
  len   : Nat
  empty : Bool
  minLo : Nat
  maxLo : Nat

def scanLiteBBoxMask (modW maxHiA minA : Nat) : List LiteBBox → Nat → Bool
  | [], _ => true
  | bB :: rest, mask =>
    cond (Nat.beq mask 0) true
      (let ok := cond (Nat.beq (Nat.mod mask 2) 0) true
         (Nat.ble 1 bB.len &&
          cond bB.empty true
            (Nat.ble (Nat.add bB.maxLo bB.len) modW &&
             (Nat.ble maxHiA bB.minLo || Nat.ble (Nat.add bB.maxLo bB.len) minA)))
       cond ok (scanLiteBBoxMask modW maxHiA minA rest (Nat.div mask 2)) false)

def checkLiteBBoxRows (modW : Nat) (bbs : List LiteBBox) : List (Nat × Nat) → Bool
  | [] => true
  | (idxA, mask) :: rest =>
    match bbs[idxA]? with
    | none => false
    | some bA =>
      cond (Nat.ble 1 bA.len)
        (cond bA.empty
          (checkLiteBBoxRows modW bbs rest)
          (cond (Nat.ble (Nat.add bA.maxLo bA.len) modW &&
                 scanLiteBBoxMask modW (Nat.add bA.maxLo bA.len) bA.minLo bbs mask)
            (checkLiteBBoxRows modW bbs rest)
            false))
        false

private theorem scanLiteBBoxMask_at {modW maxHiA minA : Nat} :
    ∀ (bbs : List LiteBBox) (mask j : Nat) (bB : LiteBBox),
      scanLiteBBoxMask modW maxHiA minA bbs mask = true →
      bbs[j]? = some bB →
      maskBitFast mask j = true →
      1 ≤ bB.len ∧ (bB.empty = true ∨ (bB.maxLo + bB.len ≤ modW ∧ (maxHiA ≤ bB.minLo ∨ bB.maxLo + bB.len ≤ minA)))
  | [], _, _, _, _, hj, _ => by simp at hj
  | b :: bs, mask, 0, bB, hscan, hj, hm => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    unfold maskBitFast at hm
    have hm1 : mask % 2 = 1 := Nat.beq_eq.mp hm
    have hne0 : Nat.beq mask 0 = false := by
      cases h0 : Nat.beq mask 0
      · rfl
      · have hz := Nat.beq_eq.mp h0; omega
    have hbit0 : Nat.beq (Nat.mod mask 2) 0 = false := by change Nat.beq (mask % 2) 0 = false; rw [hm1]; rfl
    unfold scanLiteBBoxMask at hscan
    rw [hne0, cond_false] at hscan
    dsimp only at hscan
    rw [hbit0, cond_false] at hscan
    cases hok : (Nat.ble 1 b.len &&
      cond b.empty true
        (Nat.ble (Nat.add b.maxLo b.len) modW &&
         (Nat.ble maxHiA b.minLo || Nat.ble (Nat.add b.maxLo b.len) minA)))
    · rw [hok, cond_false] at hscan; cases hscan
    · simp only [Bool.and_eq_true] at hok
      obtain ⟨hok1, hok2⟩ := hok
      refine ⟨(nat_ble_true_iff 1 b.len).mp hok1, ?_⟩
      cases hbE : b.empty
      · right
        rw [hbE, cond_false] at hok2
        simp only [Bool.and_eq_true, Bool.or_eq_true, nat_ble_true_iff] at hok2
        exact ⟨hok2.1, hok2.2⟩
      · exact Or.inl rfl
  | b :: bs, mask, j + 1, bB, hscan, hj, hm => by
    simp only [List.getElem?_cons_succ] at hj
    unfold maskBitFast at hm
    cases h0 : Nat.beq mask 0
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hm
      unfold scanLiteBBoxMask at hscan
      rw [h0, cond_false] at hscan
      dsimp only at hscan
      cases hok : (cond (Nat.beq (Nat.mod mask 2) 0) true
        (Nat.ble 1 b.len &&
         cond b.empty true
           (Nat.ble (Nat.add b.maxLo b.len) modW &&
            (Nat.ble maxHiA b.minLo || Nat.ble (Nat.add b.maxLo b.len) minA))))
      · rw [hok, cond_false] at hscan; cases hscan
      · rw [hok, cond_true] at hscan
        exact scanLiteBBoxMask_at bs (mask / 2) j bB hscan hj hm
    · simp [h0] at hm

theorem checkLiteBBoxRows_sound {modW : Nat} {bbs : List LiteBBox} {rows : List (Nat × Nat)}
    (hRows : checkLiteBBoxRows modW bbs rows = true)
    {idxA mask j : Nat} (hr : (idxA, mask) ∈ rows)
    {bA bB : LiteBBox} (hbA_get : bbs[idxA]? = some bA) (hbB_get : bbs[j]? = some bB)
    (hm : maskBitFast mask j = true)
    {ntidA partsA ntidB partsB : Nat}
    {guardA : Nat → Nat → Bool} {addrA : Nat → Nat → Nat}
    {guardB : Nat → Nat → Bool} {addrB : Nat → Nat → Nat}
    (hcA : CoversBBox ntidA partsA guardA addrA ⟨bA.empty, bA.minLo, bA.maxLo⟩)
    (hcB : CoversBBox ntidB partsB guardB addrB ⟨bB.empty, bB.minLo, bB.maxLo⟩) :
    ∀ tA pA tB pB : Nat,
      tA < ntidA → pA < partsA → tB < ntidB → pB < partsB →
      guardA tA pA = true → guardB tB pB = true →
      DisjointMod (modW : Int) (addrA tA pA : Int) (bA.len : Int)
        (addrB tB pB : Int) (bB.len : Int) := by
  have hrow_ok : 1 ≤ bA.len ∧ (bA.empty = true ∨
      (bA.maxLo + bA.len ≤ modW ∧ scanLiteBBoxMask modW (bA.maxLo + bA.len) bA.minLo bbs mask = true)) := by
    induction rows with
    | nil => cases hr
    | cons hd tl ih =>
      rcases hd with ⟨ia, mk⟩
      unfold checkLiteBBoxRows at hRows
      rcases hget : bbs[ia]? with _ | bx
      · rw [hget] at hRows; cases hRows
      · rw [hget] at hRows; dsimp only at hRows
        cases hl1 : Nat.ble 1 bx.len
        · rw [hl1, cond_false] at hRows; cases hRows
        · rw [hl1, cond_true] at hRows
          rcases List.mem_cons.mp hr with hhead | hmem
          · cases hhead
            rw [hbA_get] at hget; injection hget with hbx; subst hbx
            refine ⟨(nat_ble_true_iff 1 bA.len).mp hl1, ?_⟩
            cases hE : bA.empty
            · rw [hE, cond_false] at hRows
              cases hchk : (Nat.ble (Nat.add bA.maxLo bA.len) modW &&
                  scanLiteBBoxMask modW (Nat.add bA.maxLo bA.len) bA.minLo bbs mask)
              · rw [hchk, cond_false] at hRows; cases hRows
              · simp only [Bool.and_eq_true] at hchk
                exact Or.inr ⟨(nat_ble_true_iff _ _).mp hchk.1, hchk.2⟩
            · exact Or.inl rfl
          · cases hE : bx.empty
            · rw [hE, cond_false] at hRows
              cases hchk : (Nat.ble (Nat.add bx.maxLo bx.len) modW &&
                  scanLiteBBoxMask modW (Nat.add bx.maxLo bx.len) bx.minLo bbs mk)
              · rw [hchk, cond_false] at hRows; cases hRows
              · rw [hchk, cond_true] at hRows; exact ih hRows hmem
            · rw [hE, cond_true] at hRows; exact ih hRows hmem
  intro tA pA tB pB htA hpA htB hpB hgA hgB
  obtain ⟨hlenA, hA_cases⟩ := hrow_ok
  rcases hA_cases with hAEmp | ⟨hAMod, hscan⟩
  · have hgf := hcA.1 hAEmp tA pA htA hpA; rw [hgf] at hgA; cases hgA
  · have hAnE : bA.empty = false := by
      cases he : bA.empty
      · rfl
      · have hgf := hcA.1 he tA pA htA hpA; rw [hgf] at hgA; cases hgA
    obtain ⟨hAMin, hAMax⟩ := hcA.2 hAnE tA pA htA hpA hgA
    obtain ⟨hlenB, hB_cases⟩ := scanLiteBBoxMask_at bbs mask j bB hscan hbB_get hm
    rcases hB_cases with hBEmp | ⟨hBMod, hsep⟩
    · have hgf := hcB.1 hBEmp tB pB htB hpB; rw [hgf] at hgB; cases hgB
    · have hBnE : bB.empty = false := by
        cases he : bB.empty
        · rfl
        · have hgf := hcB.1 he tB pB htB hpB; rw [hgf] at hgB; cases hgB
      obtain ⟨hBMin, hBMax⟩ := hcB.2 hBnE tB pB htB hpB hgB
      change bA.minLo ≤ addrA tA pA at hAMin
      change addrA tA pA ≤ bA.maxLo at hAMax
      change bB.minLo ≤ addrB tB pB at hBMin
      change addrB tB pB ≤ bB.maxLo at hBMax
      apply disjointMod_of_nonoverlap
      · exact Nat.cast_nonneg _
      · omega
      · omega
      · exact Nat.cast_nonneg _
      · omega
      · omega
      · rcases hsep with h1 | h2
        · left; omega
        · right; omega

def scanTwoPairSeqTR (modW : Nat) (diffOwner : Bool) (lenA lenB : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → PairSeq → PairSeq → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | _, _, _, _, _, _, _, _, .nil, .nil => true
  | fuel + 1, prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, .cons oA loA xs, .nil =>
    let hiA := Nat.add loA lenA
    cond (Nat.ble prevLo loA && Nat.ble (Nat.add loA 1) hiA && Nat.ble hiA modW)
      (let bnd := cond (diffOwner && Nat.beq oA tBOw) sBHi tBHi
       cond (Nat.ble bnd loA)
         (cond (Nat.beq oA tAOw)
           (cond (Nat.ble tAHi hiA)
             (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA tAOw hiA sAHi tBOw tBHi sBHi xs .nil)
             (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA tAOw tAHi sAHi tBOw tBHi sBHi xs .nil))
           (cond (Nat.ble tAHi hiA)
             (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA oA hiA tAHi tBOw tBHi sBHi xs .nil)
             (cond (Nat.ble sAHi hiA)
               (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA tAOw tAHi hiA tBOw tBHi sBHi xs .nil)
               (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA tAOw tAHi sAHi tBOw tBHi sBHi xs .nil))))
         false)
      false
  | fuel + 1, prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, .nil, .cons oB loB ys =>
    let hiB := Nat.add loB lenB
    cond (Nat.ble prevLo loB && Nat.ble (Nat.add loB 1) hiB && Nat.ble hiB modW)
      (let bnd := cond (diffOwner && Nat.beq oB tAOw) sAHi tAHi
       cond (Nat.ble bnd loB)
         (cond (Nat.beq oB tBOw)
           (cond (Nat.ble tBHi hiB)
             (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi tBOw hiB sBHi .nil ys)
             (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi tBOw tBHi sBHi .nil ys))
           (cond (Nat.ble tBHi hiB)
             (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi oB hiB tBHi .nil ys)
             (cond (Nat.ble sBHi hiB)
               (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi tBOw tBHi hiB .nil ys)
               (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi tBOw tBHi sBHi .nil ys))))
         false)
      false
  | fuel + 1, prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, .cons oA loA xs, .cons oB loB ys =>
    cond (Nat.ble loA loB)
      (let hiA := Nat.add loA lenA
       cond (Nat.ble prevLo loA && Nat.ble (Nat.add loA 1) hiA && Nat.ble hiA modW)
         (let bnd := cond (diffOwner && Nat.beq oA tBOw) sBHi tBHi
          cond (Nat.ble bnd loA)
            (cond (Nat.beq oA tAOw)
              (cond (Nat.ble tAHi hiA)
                (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA tAOw hiA sAHi tBOw tBHi sBHi xs (.cons oB loB ys))
                (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA tAOw tAHi sAHi tBOw tBHi sBHi xs (.cons oB loB ys)))
              (cond (Nat.ble tAHi hiA)
                (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA oA hiA tAHi tBOw tBHi sBHi xs (.cons oB loB ys))
                (cond (Nat.ble sAHi hiA)
                  (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA tAOw tAHi hiA tBOw tBHi sBHi xs (.cons oB loB ys))
                  (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA tAOw tAHi sAHi tBOw tBHi sBHi xs (.cons oB loB ys)))))
            false)
         false)
      (let hiB := Nat.add loB lenB
       cond (Nat.ble prevLo loB && Nat.ble (Nat.add loB 1) hiB && Nat.ble hiB modW)
         (let bnd := cond (diffOwner && Nat.beq oB tAOw) sAHi tAHi
          cond (Nat.ble bnd loB)
            (cond (Nat.beq oB tBOw)
              (cond (Nat.ble tBHi hiB)
                (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi tBOw hiB sBHi (.cons oA loA xs) ys)
                (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi tBOw tBHi sBHi (.cons oA loA xs) ys))
              (cond (Nat.ble tBHi hiB)
                (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi oB hiB tBHi (.cons oA loA xs) ys)
                (cond (Nat.ble sBHi hiB)
                  (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi tBOw tBHi hiB (.cons oA loA xs) ys)
                  (scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi tBOw tBHi sBHi (.cons oA loA xs) ys))))
            false)
         false)

private theorem cond_updateTop_eq (topOw topHi secHi ow hi : Nat) {α : Type} (f : Nat → Nat → Nat → α) :
    (cond (Nat.beq ow topOw)
      (cond (Nat.ble topHi hi) (f topOw hi secHi) (f topOw topHi secHi))
      (cond (Nat.ble topHi hi) (f ow hi topHi)
        (cond (Nat.ble secHi hi) (f topOw topHi hi) (f topOw topHi secHi)))) =
    f (updateTop topOw topHi secHi ow hi).1
      (updateTop topOw topHi secHi ow hi).2.1
      (updateTop topOw topHi secHi ow hi).2.2 := by
  unfold updateTop
  rw [← nat_beq_eq_beq]
  cases h1 : Nat.beq ow topOw
  · rw [cond_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : Nat.ble topHi hi
    · rw [cond_false]
      have hle2 : ¬ (topHi ≤ hi) := fun h => by rw [(nat_ble_true_iff topHi hi).mpr h] at h2; cases h2
      simp only [hle2, ↓reduceIte]
      cases h3 : Nat.ble secHi hi
      · rw [cond_false]
        have hle3 : ¬ (secHi ≤ hi) := fun h => by rw [(nat_ble_true_iff secHi hi).mpr h] at h3; cases h3
        have hm : max secHi hi = secHi := by omega
        rw [hm]
      · rw [cond_true]
        have hle3 : secHi ≤ hi := (nat_ble_true_iff secHi hi).mp h3
        have hm : max secHi hi = hi := by omega
        rw [hm]
    · rw [cond_true]
      have hle2 : topHi ≤ hi := (nat_ble_true_iff topHi hi).mp h2
      simp only [hle2, ↓reduceIte]
  · rw [cond_true]
    simp only [↓reduceIte]
    cases h2 : Nat.ble topHi hi
    · rw [cond_false]
      have hle2 : ¬ (topHi ≤ hi) := fun h => by rw [(nat_ble_true_iff topHi hi).mpr h] at h2; cases h2
      have hm : max topHi hi = topHi := by omega
      rw [hm]
    · rw [cond_true]
      have hle2 : topHi ≤ hi := (nat_ble_true_iff topHi hi).mp h2
      have hm : max topHi hi = hi := by omega
      rw [hm]

private theorem cond_boundFor_eq (diffOwner : Bool) (topOw topHi secHi ow : Nat) :
    cond (diffOwner && Nat.beq ow topOw) secHi topHi = boundFor diffOwner topOw topHi secHi ow := by
  unfold boundFor
  rw [← nat_beq_eq_beq]
  cases diffOwner && Nat.beq ow topOw <;> rfl

private theorem scanTwoPairSeqTR_spec {modW : Nat} {diffOwner : Bool} {lenA lenB : Nat} :
    ∀ (fuel prevLo tAOw tAHi sAHi tBOw tBHi sBHi : Nat) (xs ys : PairSeq),
      scanTwoPairSeqTR modW diffOwner lenA lenB fuel prevLo tAOw tAHi sAHi tBOw tBHi sBHi xs ys = true →
      ∃ L : List SpanItem,
        (∀ p ∈ xs.toList, SpanItem.mk false p.1 p.2 (p.2 + lenA) ∈ L) ∧
        (∀ q ∈ ys.toList, SpanItem.mk true q.1 q.2 (q.2 + lenB) ∈ L) ∧
        scanSortedSpans modW diffOwner prevLo tAOw tAHi sAHi tBOw tBHi sBHi L = true
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | _ + 1, _, _, _, _, _, _, _, .nil, .nil, _ =>
    ⟨[], by simp [PairSeq.toList], by simp [PairSeq.toList], rfl⟩
  | fuel + 1, prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, .cons oA loA xs, .nil, h => by
    unfold scanTwoPairSeqTR at h
    dsimp only at h
    rw [cond_boundFor_eq,
        cond_updateTop_eq tAOw tAHi sAHi oA (Nat.add loA lenA)
          (fun x y z => scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA x y z tBOw tBHi sBHi xs .nil)] at h
    cases hc : (Nat.ble prevLo loA && Nat.ble (Nat.add loA 1) (Nat.add loA lenA) && Nat.ble (Nat.add loA lenA) modW)
    · rw [hc, cond_false] at h; cases h
    · rw [hc, cond_true] at h
      cases hb : Nat.ble (boundFor diffOwner tBOw tBHi sBHi oA) loA
      · rw [hb, cond_false] at h; cases h
      · rw [hb, cond_true] at h
        obtain ⟨L, hmX, hmY, hscan⟩ := scanTwoPairSeqTR_spec fuel loA _ _ _ tBOw tBHi sBHi xs .nil h
        refine ⟨SpanItem.mk false oA loA (loA + lenA) :: L, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmX p hmem)
        · intro q hq; cases hq
        · unfold scanSortedSpans
          simp only [Bool.and_eq_true, nat_ble_true_iff] at hc hb
          have hc' : (prevLo ≤ loA && loA < loA + lenA && loA + lenA ≤ modW) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            change (prevLo ≤ loA ∧ loA + 1 ≤ loA + lenA) ∧ loA + lenA ≤ modW at hc; omega
          simp only [hc', ↓reduceIte, Bool.false_eq_true, hb]
          exact hscan
  | fuel + 1, prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, .nil, .cons oB loB ys, h => by
    unfold scanTwoPairSeqTR at h
    dsimp only at h
    rw [cond_boundFor_eq,
        cond_updateTop_eq tBOw tBHi sBHi oB (Nat.add loB lenB)
          (fun x y z => scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi x y z .nil ys)] at h
    cases hc : (Nat.ble prevLo loB && Nat.ble (Nat.add loB 1) (Nat.add loB lenB) && Nat.ble (Nat.add loB lenB) modW)
    · rw [hc, cond_false] at h; cases h
    · rw [hc, cond_true] at h
      cases hb : Nat.ble (boundFor diffOwner tAOw tAHi sAHi oB) loB
      · rw [hb, cond_false] at h; cases h
      · rw [hb, cond_true] at h
        obtain ⟨L, hmX, hmY, hscan⟩ := scanTwoPairSeqTR_spec fuel loB tAOw tAHi sAHi _ _ _ .nil ys h
        refine ⟨SpanItem.mk true oB loB (loB + lenB) :: L, ?_, ?_, ?_⟩
        · intro p hp; cases hp
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmY q hmem)
        · unfold scanSortedSpans
          simp only [Bool.and_eq_true, nat_ble_true_iff] at hc hb
          have hc' : (prevLo ≤ loB && loB < loB + lenB && loB + lenB ≤ modW) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            change (prevLo ≤ loB ∧ loB + 1 ≤ loB + lenB) ∧ loB + lenB ≤ modW at hc; omega
          simp only [hc', ↓reduceIte, hb]
          exact hscan
  | fuel + 1, prevLo, tAOw, tAHi, sAHi, tBOw, tBHi, sBHi, .cons oA loA xs, .cons oB loB ys, h => by
    unfold scanTwoPairSeqTR at h
    cases hcmp : Nat.ble loA loB
    · rw [hcmp, cond_false] at h
      dsimp only at h
      rw [cond_boundFor_eq,
          cond_updateTop_eq tBOw tBHi sBHi oB (Nat.add loB lenB)
            (fun x y z => scanTwoPairSeqTR modW diffOwner lenA lenB fuel loB tAOw tAHi sAHi x y z (.cons oA loA xs) ys)] at h
      cases hc : (Nat.ble prevLo loB && Nat.ble (Nat.add loB 1) (Nat.add loB lenB) && Nat.ble (Nat.add loB lenB) modW)
      · rw [hc, cond_false] at h; cases h
      · rw [hc, cond_true] at h
        cases hb : Nat.ble (boundFor diffOwner tAOw tAHi sAHi oB) loB
        · rw [hb, cond_false] at h; cases h
        · rw [hb, cond_true] at h
          obtain ⟨L, hmX, hmY, hscan⟩ := scanTwoPairSeqTR_spec fuel loB tAOw tAHi sAHi _ _ _ (.cons oA loA xs) ys h
          refine ⟨SpanItem.mk true oB loB (loB + lenB) :: L, ?_, ?_, ?_⟩
          · intro p hp; exact List.mem_cons_of_mem _ (hmX p hp)
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hmem
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hmY q hmem)
          · unfold scanSortedSpans
            simp only [Bool.and_eq_true, nat_ble_true_iff] at hc hb
            have hc' : (prevLo ≤ loB && loB < loB + lenB && loB + lenB ≤ modW) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              change (prevLo ≤ loB ∧ loB + 1 ≤ loB + lenB) ∧ loB + lenB ≤ modW at hc; omega
            simp only [hc', ↓reduceIte, hb]
            exact hscan
    · rw [hcmp, cond_true] at h
      dsimp only at h
      rw [cond_boundFor_eq,
          cond_updateTop_eq tAOw tAHi sAHi oA (Nat.add loA lenA)
            (fun x y z => scanTwoPairSeqTR modW diffOwner lenA lenB fuel loA x y z tBOw tBHi sBHi xs (.cons oB loB ys))] at h
      cases hc : (Nat.ble prevLo loA && Nat.ble (Nat.add loA 1) (Nat.add loA lenA) && Nat.ble (Nat.add loA lenA) modW)
      · rw [hc, cond_false] at h; cases h
      · rw [hc, cond_true] at h
        cases hb : Nat.ble (boundFor diffOwner tBOw tBHi sBHi oA) loA
        · rw [hb, cond_false] at h; cases h
        · rw [hb, cond_true] at h
          obtain ⟨L, hmX, hmY, hscan⟩ := scanTwoPairSeqTR_spec fuel loA _ _ _ tBOw tBHi sBHi xs (.cons oB loB ys) h
          refine ⟨SpanItem.mk false oA loA (loA + lenA) :: L, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hmX p hmem)
          · intro q hq; exact List.mem_cons_of_mem _ (hmY q hq)
          · unfold scanSortedSpans
            simp only [Bool.and_eq_true, nat_ble_true_iff] at hc hb
            have hc' : (prevLo ≤ loA && loA < loA + lenA && loA + lenA ≤ modW) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              change (prevLo ≤ loA ∧ loA + 1 ≤ loA + lenA) ∧ loA + lenA ≤ modW at hc; omega
            simp only [hc', ↓reduceIte, Bool.false_eq_true, hb]
            exact hscan

def checkSpanPairBatch (modW : Nat) : List (Bool × Nat × PairSeq × Nat × PairSeq) → Bool
  | [] => true
  | (dt, lA, sA, lB, sB) :: rest =>
    cond (Nat.ble 1 lA && Nat.ble 1 lB && scanTwoPairSeqTR modW dt lA lB 16384 0 0 0 0 0 0 0 sA sB)
      (checkSpanPairBatch modW rest)
      false

theorem checkSpanPairBatch_sound {modW : Nat}
    {batch : List (Bool × Nat × PairSeq × Nat × PairSeq)}
    (hBatch : checkSpanPairBatch modW batch = true)
    {diffTid : Bool} {lenA lenB : Nat} {sA sB : PairSeq}
    (hmem : (diffTid, lenA, sA, lenB, sB) ∈ batch)
    {ntidA partsA ntidB partsB : Nat}
    {guardA : Nat → Nat → Bool} {addrA : Nat → Nat → Nat}
    {guardB : Nat → Nat → Bool} {addrB : Nat → Nat → Nat}
    (hA : CoversSite ntidA partsA guardA addrA sA.toList)
    (hB : CoversSite ntidB partsB guardB addrB sB.toList) :
    ∀ tA pA tB pB : Nat,
      tA < ntidA → pA < partsA → tB < ntidB → pB < partsB →
      guardA tA pA = true → guardB tB pB = true →
      (diffTid = false ∨ tA ≠ tB) →
      DisjointMod (modW : Int) (addrA tA pA : Int) (lenA : Int)
        (addrB tB pB : Int) (lenB : Int) := by
  have hone : scanTwoPairSeqTR modW diffTid lenA lenB 16384 0 0 0 0 0 0 0 sA sB = true := by
    induction batch with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨dt, lA, xA, lB, xB⟩
      unfold checkSpanPairBatch at hBatch
      cases hok : (Nat.ble 1 lA && Nat.ble 1 lB && scanTwoPairSeqTR modW dt lA lB 16384 0 0 0 0 0 0 0 xA xB)
      · rw [hok, cond_false] at hBatch; cases hBatch
      · rw [hok, cond_true] at hBatch
        rcases List.mem_cons.mp hmem with hhead | htl
        · cases hhead
          simp only [Bool.and_eq_true] at hok
          exact hok.2
        · exact ih hBatch htl
  obtain ⟨L, hmX, hmY, hscan⟩ := scanTwoPairSeqTR_spec 16384 0 0 0 0 0 0 0 sA sB hone
  obtain ⟨hwf, hdisj⟩ := scanSortedSpans_spec L 0 0 0 0 0 0 0 []
    (Nat.le_refl 0) (Nat.le_refl 0)
    (by simp) (by simp) (by simp) (by simp) hscan
  simp only [List.nil_append] at hwf hdisj
  intro tA pA tB pB htA hpA htB hpB hgA hgB hok
  let itA : SpanItem := ⟨false, tA, addrA tA pA, addrA tA pA + lenA⟩
  let itB : SpanItem := ⟨true, tB, addrB tB pB, addrB tB pB + lenB⟩
  have hsA : itA ∈ L := hmX (tA, addrA tA pA) (hA tA pA htA hpA hgA)
  have hsB : itB ∈ L := hmY (tB, addrB tB pB) (hB tB pB htB hpB hgB)
  obtain ⟨hltA, hhiMA⟩ := hwf itA hsA
  obtain ⟨hltB, hhiMB⟩ := hwf itB hsB
  have hsep := hdisj itA hsA itB hsB rfl rfl hok
  change addrA tA pA < addrA tA pA + lenA at hltA
  change addrA tA pA + lenA ≤ modW at hhiMA
  change addrB tB pB < addrB tB pB + lenB at hltB
  change addrB tB pB + lenB ≤ modW at hhiMB
  change addrA tA pA + lenA ≤ addrB tB pB ∨ addrB tB pB + lenB ≤ addrA tA pA at hsep
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-! ### 4b. Permutation-Preserving Adjacent Disjointness, Constant Shifts, & Single-Pass Multi-Site Owner-Group Scans -/

private theorem perm_pairSeq_revAux : ∀ (xs acc : PairSeq),
    List.Perm (xs.revAux acc).toList (xs.toList ++ acc.toList)
  | .nil, _ => by simp [PairSeq.revAux, PairSeq.toList]
  | .cons o l r, acc => by
    unfold PairSeq.revAux
    exact (perm_pairSeq_revAux r (.cons o l acc)).trans (by
      simpa [PairSeq.toList] using (List.perm_middle (a := (o, l)) (l₁ := r.toList) (l₂ := acc.toList)))

private theorem toList_pairSeq_append : ∀ (xs ys : PairSeq),
    (xs.append ys).toList = xs.toList ++ ys.toList
  | .nil, _ => rfl
  | .cons o l r, ys => by simp [PairSeq.append, PairSeq.toList, toList_pairSeq_append r ys]

private theorem perm_splitPairSeqTR : ∀ (zs a b : PairSeq),
    List.Perm ((splitPairSeqTR zs a b).1.toList ++ (splitPairSeqTR zs a b).2.toList)
      (zs.toList ++ a.toList ++ b.toList)
  | .nil, a, b => by
    unfold splitPairSeqTR
    simpa [PairSeq.toList] using (perm_pairSeq_revAux a .nil).append (perm_pairSeq_revAux b .nil)
  | .cons o1 l1 .nil, a, b => by
    unfold splitPairSeqTR
    simpa [PairSeq.toList] using (perm_pairSeq_revAux (.cons o1 l1 a) .nil).append (perm_pairSeq_revAux b .nil)
  | .cons o1 l1 (.cons o2 l2 zs), a, b => by
    unfold splitPairSeqTR
    refine (perm_splitPairSeqTR zs (.cons o1 l1 a) (.cons o2 l2 b)).trans ?_
    simp only [PairSeq.toList, List.append_assoc]
    have h1 : List.Perm (zs.toList ++ ((o1, l1) :: (a.toList ++ ((o2, l2) :: b.toList))))
        ((o1, l1) :: (zs.toList ++ (a.toList ++ ((o2, l2) :: b.toList)))) := List.perm_middle
    have h2 : List.Perm ((zs.toList ++ a.toList) ++ ((o2, l2) :: b.toList))
        ((o2, l2) :: ((zs.toList ++ a.toList) ++ b.toList)) := List.perm_middle
    refine h1.trans (List.Perm.cons (o1, l1) ?_)
    simpa [List.append_assoc] using h2

private theorem perm_mergePairSeqTR : ∀ (fuel : Nat) (xs ys acc : PairSeq),
    List.Perm (mergePairSeqTR fuel xs ys acc).toList (acc.toList ++ xs.toList ++ ys.toList)
  | _, .nil, ys, acc => by
    unfold mergePairSeqTR
    simpa [PairSeq.toList] using perm_pairSeq_revAux acc ys
  | _, .cons o1 l1 xs, .nil, acc => by
    unfold mergePairSeqTR
    simpa [PairSeq.toList] using perm_pairSeq_revAux acc (.cons o1 l1 xs)
  | 0, .cons o1 l1 xs, .cons o2 l2 ys, acc => by
    unfold mergePairSeqTR
    simpa [toList_pairSeq_append, List.append_assoc] using
      perm_pairSeq_revAux acc ((PairSeq.cons o1 l1 xs).append (.cons o2 l2 ys))
  | fuel + 1, .cons o1 l1 xs, .cons o2 l2 ys, acc => by
    unfold mergePairSeqTR
    cases Nat.ble l1 l2 <;> dsimp [cond]
    · refine (perm_mergePairSeqTR fuel (.cons o1 l1 xs) ys (.cons o2 l2 acc)).trans ?_
      simp only [PairSeq.toList, List.cons_append, List.append_assoc]
      simpa [List.append_assoc] using
        (List.perm_middle (a := (o2, l2)) (l₁ := acc.toList ++ ((o1, l1) :: xs.toList)) (l₂ := ys.toList)).symm
    · refine (perm_mergePairSeqTR fuel xs (.cons o2 l2 ys) (.cons o1 l1 acc)).trans ?_
      simp only [PairSeq.toList, List.cons_append, List.append_assoc]
      simpa [List.append_assoc] using
        (List.perm_middle (a := (o1, l1)) (l₁ := acc.toList) (l₂ := xs.toList ++ ((o2, l2) :: ys.toList))).symm

theorem perm_sortPairSeqTR : ∀ (fuel : Nat) (xs : PairSeq),
    List.Perm (sortPairSeqTR fuel xs).toList xs.toList
  | 0, _ => List.Perm.refl _
  | _ + 1, .nil => List.Perm.refl _
  | _ + 1, .cons _ _ .nil => List.Perm.refl _
  | fuel + 1, .cons o1 l1 (.cons o2 l2 zs) => by
    unfold sortPairSeqTR
    have hsp := perm_splitPairSeqTR (.cons o1 l1 (.cons o2 l2 zs)) .nil .nil
    rcases h : splitPairSeqTR (.cons o1 l1 (.cons o2 l2 zs)) .nil .nil with ⟨s1, s2⟩
    rw [h] at hsp
    dsimp only at hsp ⊢
    refine (perm_mergePairSeqTR 16384 (sortPairSeqTR fuel s1) (sortPairSeqTR fuel s2) .nil).trans ?_
    simp only [PairSeq.toList, List.nil_append]
    exact ((perm_sortPairSeqTR fuel s1).append (perm_sortPairSeqTR fuel s2)).trans (by simpa [PairSeq.toList] using hsp)

/-- Shift all `lo` addresses in `PairSeq` by `+ off (mod modW)`. -/
def shiftPairSeq (off modW : Nat) : PairSeq → PairSeq
  | .nil => .nil
  | .cons ow lo rest => .cons ow (Nat.mod (Nat.add lo off) modW) (shiftPairSeq off modW rest)

theorem toList_shiftPairSeq (off modW : Nat) : ∀ (s : PairSeq),
    (shiftPairSeq off modW s).toList = s.toList.map (fun p => (p.1, (p.2 + off) % modW))
  | .nil => rfl
  | .cons ow lo rest => by
    simp only [shiftPairSeq, PairSeq.toList, List.map_cons, toList_shiftPairSeq off modW rest]
    rfl

/-- Single-pass `O(|seq|)` adjacent byte-span disjointness check on a sorted `PairSeq`. -/
def checkAdjDisjointPairSeq (modW bytes : Nat) : PairSeq → Bool
  | .nil => true
  | .cons _ l0 .nil => Nat.ble (Nat.add l0 bytes) modW
  | .cons _ l0 (.cons o1 l1 rest) =>
    cond (Nat.ble (Nat.add l0 bytes) l1)
      (checkAdjDisjointPairSeq modW bytes (.cons o1 l1 rest))
      false

private theorem checkAdjDisjointPairSeq_spec {modW bytes : Nat} :
    ∀ (s : PairSeq),
      checkAdjDisjointPairSeq modW bytes s = true →
      (∀ p ∈ s.toList, p.2 + bytes ≤ modW) ∧
      s.toList.Pairwise (fun a b => a.2 + bytes ≤ b.2)
  | .nil, _ => ⟨by simp [PairSeq.toList], .nil⟩
  | .cons o0 l0 .nil, h => by
    unfold checkAdjDisjointPairSeq at h
    have hle : l0 + bytes ≤ modW := (nat_ble_true_iff (Nat.add l0 bytes) modW).mp h
    refine ⟨fun p hp => ?_, List.pairwise_singleton _ _⟩
    simp only [PairSeq.toList, List.mem_singleton] at hp
    subst hp; exact hle
  | .cons o0 l0 (.cons o1 l1 rest), h => by
    unfold checkAdjDisjointPairSeq at h
    cases hc : Nat.ble (Nat.add l0 bytes) l1
    · rw [hc, cond_false] at h; cases h
    · rw [hc, cond_true] at h
      have hle01 : l0 + bytes ≤ l1 := (nat_ble_true_iff (Nat.add l0 bytes) l1).mp hc
      obtain ⟨hmod_tl, hpw_tl⟩ := checkAdjDisjointPairSeq_spec (.cons o1 l1 rest) h
      have h1_mod : l1 + bytes ≤ modW := hmod_tl (o1, l1) (by simp [PairSeq.toList])
      refine ⟨fun p hp => ?_, ?_⟩
      · simp only [PairSeq.toList, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · omega
        · exact hmod_tl p (by simpa [PairSeq.toList] using hmem)
      · simp only [PairSeq.toList] at hpw_tl ⊢
        refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hpw_tl⟩
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact hle01
        · have h1q := (List.pairwise_cons.mp hpw_tl).1 q hmem
          omega

private theorem collectPartSeqTR_eq_map (tid : Nat) (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) :
    ∀ (parts : Nat) (acc : PairSeq),
      ∃ ps : List (Nat × Nat),
        ps.Nodup ∧
        (∀ x ∈ ps, x.1 = tid ∧ x.2 < parts ∧ guardFn tid x.2 = true) ∧
        (∀ p < parts, guardFn tid p = true → (tid, p) ∈ ps) ∧
        (collectPartSeqTR tid guardFn addrFn parts acc).toList =
          ps.map (fun x => (x.1, addrFn x.1 x.2)) ++ acc.toList
  | 0, acc => ⟨[], .nil, by simp, by intro p hp; omega, rfl⟩
  | p + 1, acc => by
    cases hg : guardFn tid p
    · obtain ⟨ps, hnd, hmem, hcov, hto⟩ := collectPartSeqTR_eq_map tid guardFn addrFn p acc
      refine ⟨ps, hnd, fun x hx => ?_, fun p' hp' hg' => ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hmem x hx; exact ⟨h1, by omega, h3⟩
      · by_cases heq : p' = p
        · subst heq; rw [hg] at hg'; cases hg'
        · exact hcov p' (by omega) hg'
      · unfold collectPartSeqTR; rw [hg, cond_false]; exact hto
    · obtain ⟨ps, hnd, hmem, hcov, hto⟩ :=
        collectPartSeqTR_eq_map tid guardFn addrFn p (.cons tid (addrFn tid p) acc)
      have hnot_mem : (tid, p) ∉ ps := by
        intro hin; obtain ⟨_, hlt, _⟩ := hmem (tid, p) hin; omega
      refine ⟨ps ++ [(tid, p)], ?_, fun x hx => ?_, fun p' hp' hg' => ?_, ?_⟩
      · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => by
          rw [List.mem_singleton.mp hy] at hxy; subst hxy; exact hnot_mem hx⟩
      · rcases List.mem_append.mp hx with h1 | h2
        · obtain ⟨ha, hb, hc⟩ := hmem x h1; exact ⟨ha, by omega, hc⟩
        · rw [List.mem_singleton.mp h2]; exact ⟨rfl, by omega, hg⟩
      · by_cases heq : p' = p
        · subst heq; exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hcov p' (by omega) hg')
      · unfold collectPartSeqTR; rw [hg, cond_true, hto]
        simp [PairSeq.toList, List.append_assoc]

private theorem collectSiteSeqTR_eq_map (parts : Nat) (guardFn : Nat → Nat → Bool) (addrFn : Nat → Nat → Nat) :
    ∀ (ntid : Nat) (acc : PairSeq),
      ∃ ps : List (Nat × Nat),
        ps.Nodup ∧
        (∀ x ∈ ps, x.1 < ntid ∧ x.2 < parts ∧ guardFn x.1 x.2 = true) ∧
        (∀ t < ntid, ∀ p < parts, guardFn t p = true → (t, p) ∈ ps) ∧
        (collectSiteSeqTR parts guardFn addrFn ntid acc).toList =
          ps.map (fun x => (x.1, addrFn x.1 x.2)) ++ acc.toList
  | 0, acc => ⟨[], .nil, by simp, by intro t ht; omega, rfl⟩
  | t + 1, acc => by
    obtain ⟨ps_t, hnd_t, hmem_t, hcov_t, hto_t⟩ := collectPartSeqTR_eq_map t guardFn addrFn parts acc
    obtain ⟨ps_r, hnd_r, hmem_r, hcov_r, hto_r⟩ :=
      collectSiteSeqTR_eq_map parts guardFn addrFn t (collectPartSeqTR t guardFn addrFn parts acc)
    refine ⟨ps_r ++ ps_t, ?_, fun x hx => ?_, fun t' ht' p' hp' hg' => ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨hnd_r, hnd_t, fun x hxr y hyt hxy => by
        subst hxy
        have hlt := (hmem_r x hxr).1
        have heq := (hmem_t x hyt).1
        omega⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨ha, hb, hc⟩ := hmem_r x h1; exact ⟨by omega, hb, hc⟩
      · obtain ⟨ha, hb, hc⟩ := hmem_t x h2; exact ⟨by omega, hb, ha ▸ hc⟩
    · by_cases heq : t' = t
      · subst heq; exact List.mem_append_right _ (hcov_t p' hp' hg')
      · exact List.mem_append_left _ (hcov_r t' (by omega) p' hp' hg')
    · unfold collectSiteSeqTR
      rw [hto_r, hto_t, List.map_append, List.append_assoc]

/-- Master soundness of `checkAdjDisjointPairSeq`: when `seq` is the sorted `PairSeq` (possibly shifted
by `+ off (mod modW)`) of `collectSiteSeqTR`, `checkAdjDisjointPairSeq` proves byte-span disjointness
for **every** distinct active `(t₁, p₁) ≠ (t₂, p₂)` — covering both `t₁ ≠ t₂` AND `t₁ = t₂ ∧ p₁ ≠ p₂`! -/
theorem disjoint_all_of_checkAdjDisjointPairSeq {modW bytes ntid parts : Nat}
    {guardFn : Nat → Nat → Bool} {addrFn : Nat → Nat → Nat} {seq : PairSeq}
    (hlen : Nat.ble 1 bytes = true)
    (hadj : checkAdjDisjointPairSeq modW bytes seq = true)
    (hperm : List.Perm seq.toList (collectSiteSeqTR parts guardFn addrFn ntid .nil).toList) :
    ∀ t₁ p₁ t₂ p₂ : Nat,
      t₁ < ntid → p₁ < parts → t₂ < ntid → p₂ < parts →
      guardFn t₁ p₁ = true → guardFn t₂ p₂ = true →
      (t₁, p₁) ≠ (t₂, p₂) →
      DisjointMod (modW : Int) (addrFn t₁ p₁ : Int) (bytes : Int) (addrFn t₂ p₂ : Int) (bytes : Int) := by
  have hb1 : 1 ≤ bytes := (nat_ble_true_iff 1 bytes).mp hlen
  obtain ⟨hmod, hpw⟩ := checkAdjDisjointPairSeq_spec seq hadj
  obtain ⟨ps, hnd, _, hcov, hto⟩ := collectSiteSeqTR_eq_map parts guardFn addrFn ntid .nil
  simp only [PairSeq.toList, List.append_nil] at hto
  rw [hto] at hperm
  have hpw_sym : (ps.map (fun x => (x.1, addrFn x.1 x.2))).Pairwise
      (fun a b => a.2 + bytes ≤ b.2 ∨ b.2 + bytes ≤ a.2) := by
    have h1 : seq.toList.Pairwise (fun a b => a.2 + bytes ≤ b.2 ∨ b.2 + bytes ≤ a.2) :=
      hpw.imp (fun h => Or.inl h)
    exact (List.Perm.pairwise_iff (fun {_ _} h => h.symm) hperm).mp h1
  intro t₁ p₁ t₂ p₂ ht₁ hp₁ ht₂ hp₂ hg₁ hg₂ hne
  have hm₁ : (t₁, p₁) ∈ ps := hcov t₁ ht₁ p₁ hp₁ hg₁
  have hm₂ : (t₂, p₂) ∈ ps := hcov t₂ ht₂ p₂ hp₂ hg₂
  have hperm1 : List.Perm ps ((t₁, p₁) :: ps.erase (t₁, p₁)) := (List.perm_cons_erase hm₁).symm.symm
  have hm₂' : (t₂, p₂) ∈ ps.erase (t₁, p₁) := (List.mem_erase_of_ne hne.symm).mpr hm₂
  have hperm2 : List.Perm (ps.erase (t₁, p₁)) ((t₂, p₂) :: (ps.erase (t₁, p₁)).erase (t₂, p₂)) :=
    List.perm_cons_erase hm₂'
  have hperm12 : List.Perm ps ((t₁, p₁) :: (t₂, p₂) :: (ps.erase (t₁, p₁)).erase (t₂, p₂)) :=
    hperm1.trans (List.Perm.cons _ hperm2)
  have hpw12 := (List.Perm.pairwise_iff (fun {_ _} h => h.symm) (hperm12.map (fun x => (x.1, addrFn x.1 x.2)))).mp hpw_sym
  have hsep : addrFn t₁ p₁ + bytes ≤ addrFn t₂ p₂ ∨ addrFn t₂ p₂ + bytes ≤ addrFn t₁ p₁ :=
    (List.pairwise_cons.mp hpw12).1 (t₂, addrFn t₂ p₂) List.mem_cons_self
  have hmem_s1 : (t₁, addrFn t₁ p₁) ∈ seq.toList :=
    hperm.mem_iff.mpr (List.mem_map.mpr ⟨(t₁, p₁), hm₁, rfl⟩)
  have hmem_s2 : (t₂, addrFn t₂ p₂) ∈ seq.toList :=
    hperm.mem_iff.mpr (List.mem_map.mpr ⟨(t₂, p₂), hm₂, rfl⟩)
  have hmod1 : addrFn t₁ p₁ + bytes ≤ modW := hmod _ hmem_s1
  have hmod2 : addrFn t₂ p₂ + bytes ≤ modW := hmod _ hmem_s2
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-- Distinct-thread disjointness from `checkAdjDisjointPairSeq` on ANY `CoversSite` (no permutation needed!). -/
theorem disjoint_diffTid_of_checkAdjDisjointPairSeq {modW bytes ntid parts : Nat}
    {guardFn : Nat → Nat → Bool} {addrFn : Nat → Nat → Nat} {seq : PairSeq}
    (hlen : Nat.ble 1 bytes = true)
    (hadj : checkAdjDisjointPairSeq modW bytes seq = true)
    (hcov : CoversSite ntid parts guardFn addrFn seq.toList) :
    ∀ t₁ p₁ t₂ p₂ : Nat,
      t₁ < ntid → p₁ < parts → t₂ < ntid → p₂ < parts →
      guardFn t₁ p₁ = true → guardFn t₂ p₂ = true →
      t₁ ≠ t₂ →
      DisjointMod (modW : Int) (addrFn t₁ p₁ : Int) (bytes : Int) (addrFn t₂ p₂ : Int) (bytes : Int) := by
  have hb1 : 1 ≤ bytes := (nat_ble_true_iff 1 bytes).mp hlen
  obtain ⟨hmod, hpw⟩ := checkAdjDisjointPairSeq_spec seq hadj
  have hpw_sym : seq.toList.Pairwise (fun a b => a.2 + bytes ≤ b.2 ∨ b.2 + bytes ≤ a.2) :=
    hpw.imp (fun h => Or.inl h)
  intro t₁ p₁ t₂ p₂ ht₁ hp₁ ht₂ hp₂ hg₁ hg₂ hne
  have hm₁ : (t₁, addrFn t₁ p₁) ∈ seq.toList := hcov t₁ p₁ ht₁ hp₁ hg₁
  have hm₂ : (t₂, addrFn t₂ p₂) ∈ seq.toList := hcov t₂ p₂ ht₂ hp₂ hg₂
  have hp_ne : (t₁, addrFn t₁ p₁) ≠ (t₂, addrFn t₂ p₂) := fun h => hne (congrArg Prod.fst h)
  have hperm1 : List.Perm seq.toList ((t₁, addrFn t₁ p₁) :: seq.toList.erase (t₁, addrFn t₁ p₁)) :=
    List.perm_cons_erase hm₁
  have hm₂' : (t₂, addrFn t₂ p₂) ∈ seq.toList.erase (t₁, addrFn t₁ p₁) :=
    (List.mem_erase_of_ne hp_ne.symm).mpr hm₂
  have hperm2 : List.Perm (seq.toList.erase (t₁, addrFn t₁ p₁))
      ((t₂, addrFn t₂ p₂) :: (seq.toList.erase (t₁, addrFn t₁ p₁)).erase (t₂, addrFn t₂ p₂)) :=
    List.perm_cons_erase hm₂'
  have hpw12 := (List.Perm.pairwise_iff (fun {_ _} h => h.symm) (hperm1.trans (List.Perm.cons _ hperm2))).mp hpw_sym
  have hsep : addrFn t₁ p₁ + bytes ≤ addrFn t₂ p₂ ∨ addrFn t₂ p₂ + bytes ≤ addrFn t₁ p₁ :=
    (List.pairwise_cons.mp hpw12).1 (t₂, addrFn t₂ p₂) List.mem_cons_self
  have hmod1 : addrFn t₁ p₁ + bytes ≤ modW := hmod _ hm₁
  have hmod2 : addrFn t₂ p₂ + bytes ≤ modW := hmod _ hm₂
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-- Pre-sorted multi-site tagged byte-span stream for single-pass `O(K · N)` ownership disjointness. -/
inductive TaggedSpanSeq : Type
  | nil : TaggedSpanSeq
  | cons (sid ow lo hi : Nat) (tl : TaggedSpanSeq) : TaggedSpanSeq
  deriving Repr

elab "raw_tspans!" s:str : term => do
  let txt := s.getString
  if txt.isEmpty then
    return Lean.mkConst ``TaggedSpanSeq.nil
  let items := txt.splitOn ","
  let nilE := Lean.mkConst ``TaggedSpanSeq.nil
  let consE := Lean.mkConst ``TaggedSpanSeq.cons
  return items.foldr (init := nilE) fun item acc =>
    match item.splitOn ":" with
    | [sS, oS, lS, hS] =>
      Lean.mkApp5 consE (Lean.mkRawNatLit sS.toNat!) (Lean.mkRawNatLit oS.toNat!)
        (Lean.mkRawNatLit lS.toNat!) (Lean.mkRawNatLit hS.toNat!) acc
    | _ => acc

/-- Binary trie mapping local site ID `sid < 2^10` to `(bytes, remaining PairSeq)`. -/
inductive SeqTree : Type
  | empty : SeqTree
  | node  : Nat → PairSeq → SeqTree → SeqTree → SeqTree

def seqTreeGet : Nat → SeqTree → Nat → Nat × PairSeq
  | _, .empty, _ => (0, .nil)
  | 0, .node len sq _ _, _ => (len, sq)
  | fuel + 1, .node len sq l r, k =>
    cond (Nat.beq k 0) (len, sq)
      (cond (Nat.beq (Nat.mod k 2) 0)
        (seqTreeGet fuel l (Nat.div k 2))
        (seqTreeGet fuel r (Nat.div k 2)))

def seqTreeSet : Nat → SeqTree → Nat → Nat → PairSeq → SeqTree
  | 0, .empty, _, len, sq => .node len sq .empty .empty
  | 0, .node _ _ l r, _, len, sq => .node len sq l r
  | fuel + 1, .empty, k, len, sq =>
    cond (Nat.beq k 0) (.node len sq .empty .empty)
      (cond (Nat.beq (Nat.mod k 2) 0)
        (.node 0 .nil (seqTreeSet fuel .empty (Nat.div k 2) len sq) .empty)
        (.node 0 .nil .empty (seqTreeSet fuel .empty (Nat.div k 2) len sq)))
  | fuel + 1, .node ul us l r, k, len, sq =>
    cond (Nat.beq k 0) (.node len sq l r)
      (cond (Nat.beq (Nat.mod k 2) 0)
        (.node ul us (seqTreeSet fuel l (Nat.div k 2) len sq) r)
        (.node ul us l (seqTreeSet fuel r (Nat.div k 2) len sq)))

def seqTreePop : Nat → SeqTree → Nat → Nat → Nat → Nat → Option SeqTree
  | _, .empty, _, _, _, _ => none
  | 0, .node len sq l r, _, ow, lo, hi =>
    match sq with
    | .cons o0 l0 rest =>
      cond (Nat.beq o0 ow && Nat.beq l0 lo && Nat.beq (Nat.add lo len) hi)
        (some (.node len rest l r)) none
    | .nil => none
  | fuel + 1, .node len sq l r, k, ow, lo, hi =>
    cond (Nat.beq k 0)
      (match sq with
       | .cons o0 l0 rest =>
         cond (Nat.beq o0 ow && Nat.beq l0 lo && Nat.beq (Nat.add lo len) hi)
           (some (.node len rest l r)) none
       | .nil => none)
      (cond (Nat.beq (Nat.mod k 2) 0)
        (match seqTreePop fuel l (Nat.div k 2) ow lo hi with
         | some l' => some (.node len sq l' r)
         | none => none)
        (match seqTreePop fuel r (Nat.div k 2) ow lo hi with
         | some r' => some (.node len sq l r')
         | none => none))

def seqTreeAllNil : SeqTree → Bool
  | .empty => true
  | .node _ .nil l r => seqTreeAllNil l && seqTreeAllNil r
  | .node _ (.cons _ _ _) _ _ => false

private theorem seqTreeGet_empty (fuel k : Nat) : seqTreeGet fuel .empty k = (0, .nil) := by
  cases fuel <;> rfl

theorem seqTreeGet_seqTreeSet : ∀ (fuel : Nat) (tr : SeqTree) (k len : Nat) (sq : PairSeq) (a : Nat),
    k < 2 ^ fuel → a < 2 ^ fuel →
    seqTreeGet fuel (seqTreeSet fuel tr k len sq) a = if a = k then (len, sq) else seqTreeGet fuel tr a
  | 0, tr, k, len, sq, a, hk, ha => by
    have hk0 : k = 0 := by simp at hk; omega
    have ha0 : a = 0 := by simp at ha; omega
    subst hk0 ha0
    cases tr <;> rfl
  | fuel + 1, tr, k, len, sq, a, hk, ha => by
    have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
    have hk2 : Nat.div k 2 < 2 ^ fuel := by change k / 2 < 2 ^ fuel; omega
    have ha2 : Nat.div a 2 < 2 ^ fuel := by change a / 2 < 2 ^ fuel; omega
    cases tr with
    | empty =>
      unfold seqTreeSet
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.beq_refl, cond_true, seqTreeGet, seqTreeGet_empty]
        by_cases ha0 : a = 0
        · subst ha0; simp [Nat.beq_refl]
        · have hba : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; exact absurd (Nat.beq_eq.mp h) ha0
          rw [hba, cond_false]; simp only [ha0, ↓reduceIte]
          cases Nat.beq (Nat.mod a 2) 0 <;> simp [cond, seqTreeGet_empty]
      · have hbk : Nat.beq k 0 = false := by cases h : Nat.beq k 0; rfl; exact absurd (Nat.beq_eq.mp h) hk0
        rw [hbk, cond_false]
        cases hkm : Nat.beq (Nat.mod k 2) 0
        · rw [cond_false]
          unfold seqTreeGet
          by_cases ha0 : a = 0
          · subst ha0; simp [Nat.beq_refl, seqTreeGet_empty, Ne.symm hk0]
          · have hba : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; exact absurd (Nat.beq_eq.mp h) ha0
            rw [hba, cond_false]
            cases ham : Nat.beq (Nat.mod a 2) 0
            · rw [cond_false, seqTreeGet_seqTreeSet fuel .empty (Nat.div k 2) len sq (Nat.div a 2) hk2 ha2, seqTreeGet_empty]
              have hk1 : k % 2 = 1 := by
                have hne : k % 2 ≠ 0 := fun hz => by rw [show Nat.mod k 2 = 0 from hz] at hkm; cases hkm
                omega
              have ha1 : a % 2 = 1 := by
                have hne : a % 2 ≠ 0 := fun hz => by rw [show Nat.mod a 2 = 0 from hz] at ham; cases ham
                omega
              have hiff : Nat.div a 2 = Nat.div k 2 ↔ a = k := by change a / 2 = k / 2 ↔ a = k; omega
              simp [hiff]
            · rw [cond_true, seqTreeGet_empty]
              have ha0m : a % 2 = 0 := Nat.beq_eq.mp ham
              have hk1m : k % 2 ≠ 0 := fun hz => by rw [show Nat.mod k 2 = 0 from hz] at hkm; cases hkm
              have hne : a ≠ k := fun h => hk1m (h ▸ ha0m)
              simp [hne]
        · rw [cond_true]
          unfold seqTreeGet
          by_cases ha0 : a = 0
          · subst ha0; simp [Nat.beq_refl, seqTreeGet_empty, Ne.symm hk0]
          · have hba : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; exact absurd (Nat.beq_eq.mp h) ha0
            rw [hba, cond_false]
            cases ham : Nat.beq (Nat.mod a 2) 0
            · rw [cond_false, seqTreeGet_empty]
              have hk0m : k % 2 = 0 := Nat.beq_eq.mp hkm
              have ha1m : a % 2 ≠ 0 := fun hz => by rw [show Nat.mod a 2 = 0 from hz] at ham; cases ham
              have hne : a ≠ k := fun h => ha1m (h ▸ hk0m)
              simp [hne]
            · rw [cond_true, seqTreeGet_seqTreeSet fuel .empty (Nat.div k 2) len sq (Nat.div a 2) hk2 ha2, seqTreeGet_empty]
              have hk0m : k % 2 = 0 := Nat.beq_eq.mp hkm
              have ha0m : a % 2 = 0 := Nat.beq_eq.mp ham
              have hiff : Nat.div a 2 = Nat.div k 2 ↔ a = k := by change a / 2 = k / 2 ↔ a = k; omega
              simp [hiff]
    | node ul us l r =>
      unfold seqTreeSet
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.beq_refl, cond_true, seqTreeGet]
        by_cases ha0 : a = 0
        · subst ha0; simp [Nat.beq_refl]
        · have hba : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; exact absurd (Nat.beq_eq.mp h) ha0
          rw [hba, cond_false]; simp [ha0]
      · have hbk : Nat.beq k 0 = false := by cases h : Nat.beq k 0; rfl; exact absurd (Nat.beq_eq.mp h) hk0
        rw [hbk, cond_false]
        cases hkm : Nat.beq (Nat.mod k 2) 0
        · rw [cond_false]
          unfold seqTreeGet
          by_cases ha0 : a = 0
          · subst ha0; simp [Nat.beq_refl, Ne.symm hk0]
          · have hba : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; exact absurd (Nat.beq_eq.mp h) ha0
            rw [hba, cond_false]
            cases ham : Nat.beq (Nat.mod a 2) 0
            · rw [cond_false, seqTreeGet_seqTreeSet fuel r (Nat.div k 2) len sq (Nat.div a 2) hk2 ha2]
              have hk1 : k % 2 = 1 := by
                have hne : k % 2 ≠ 0 := fun hz => by rw [show Nat.mod k 2 = 0 from hz] at hkm; cases hkm
                omega
              have ha1 : a % 2 = 1 := by
                have hne : a % 2 ≠ 0 := fun hz => by rw [show Nat.mod a 2 = 0 from hz] at ham; cases ham
                omega
              have hiff : Nat.div a 2 = Nat.div k 2 ↔ a = k := by change a / 2 = k / 2 ↔ a = k; omega
              simp [hiff]
            · rw [cond_true]
              have ha0m : a % 2 = 0 := Nat.beq_eq.mp ham
              have hk1m : k % 2 ≠ 0 := fun hz => by rw [show Nat.mod k 2 = 0 from hz] at hkm; cases hkm
              have hne : a ≠ k := fun h => hk1m (h ▸ ha0m)
              simp [hne]
        · rw [cond_true]
          unfold seqTreeGet
          by_cases ha0 : a = 0
          · subst ha0; simp [Nat.beq_refl, Ne.symm hk0]
          · have hba : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; exact absurd (Nat.beq_eq.mp h) ha0
            rw [hba, cond_false]
            cases ham : Nat.beq (Nat.mod a 2) 0
            · rw [cond_false]
              have hk0m : k % 2 = 0 := Nat.beq_eq.mp hkm
              have ha1m : a % 2 ≠ 0 := fun hz => by rw [show Nat.mod a 2 = 0 from hz] at ham; cases ham
              have hne : a ≠ k := fun h => ha1m (h ▸ hk0m)
              simp [hne]
            · rw [cond_true, seqTreeGet_seqTreeSet fuel l (Nat.div k 2) len sq (Nat.div a 2) hk2 ha2]
              have hk0m : k % 2 = 0 := Nat.beq_eq.mp hkm
              have ha0m : a % 2 = 0 := Nat.beq_eq.mp ham
              have hiff : Nat.div a 2 = Nat.div k 2 ↔ a = k := by change a / 2 = k / 2 ↔ a = k; omega
              simp [hiff]

private theorem seqTreeAllNil_get : ∀ (fuel : Nat) (tr : SeqTree) (k : Nat),
    seqTreeAllNil tr = true → (seqTreeGet fuel tr k).2 = .nil
  | fuel, .empty, k, _ => by rw [seqTreeGet_empty]
  | 0, .node len sq l r, k, hall => by
    cases sq with
    | nil => rfl
    | cons _ _ _ => simp [seqTreeAllNil] at hall
  | fuel + 1, .node len sq l r, k, hall => by
    cases sq with
    | cons _ _ _ => simp [seqTreeAllNil] at hall
    | nil =>
      simp only [seqTreeAllNil, Bool.and_eq_true] at hall
      unfold seqTreeGet
      cases Nat.beq k 0
      · rw [cond_false]
        cases Nat.beq (Nat.mod k 2) 0
        · rw [cond_false]; exact seqTreeAllNil_get fuel r (Nat.div k 2) hall.2
        · rw [cond_true]; exact seqTreeAllNil_get fuel l (Nat.div k 2) hall.1
      · rfl

private theorem seqTreePop_spec : ∀ (fuel : Nat) (tr tr' : SeqTree) (sid ow lo hi : Nat),
    seqTreePop fuel tr sid ow lo hi = some tr' →
    ∀ k : Nat,
      (seqTreeGet fuel tr' k).1 = (seqTreeGet fuel tr k).1 ∧
      ∀ p ∈ (seqTreeGet fuel tr k).2.toList,
        p ∈ (seqTreeGet fuel tr' k).2.toList ∨
        (p = (ow, lo) ∧ lo + (seqTreeGet fuel tr k).1 = hi)
  | fuel, .empty, _, _, _, _, _, h, _ => by cases fuel <;> cases h
  | 0, .node len sq l r, tr', sid, ow, lo, hi, h, k => by
    cases sq with
    | nil => simp [seqTreePop] at h
    | cons o0 l0 rest =>
      unfold seqTreePop at h
      dsimp only at h
      cases hc : (Nat.beq o0 ow && Nat.beq l0 lo && Nat.beq (Nat.add lo len) hi)
      · rw [hc, cond_false] at h; cases h
      · rw [hc, cond_true, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Nat.beq_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, hhi⟩ := hc
        refine ⟨rfl, fun p hp => ?_⟩
        simp only [seqTreeGet, PairSeq.toList, List.mem_cons] at hp ⊢
        rcases hp with rfl | hmem
        · exact Or.inr ⟨rfl, hhi⟩
        · exact Or.inl hmem
  | fuel + 1, .node len sq l r, tr', sid, ow, lo, hi, h, k => by
    unfold seqTreePop at h
    cases hs0 : Nat.beq sid 0
    · rw [hs0, cond_false] at h
      cases hsm : Nat.beq (Nat.mod sid 2) 0
      · rw [hsm, cond_false] at h
        cases hr : seqTreePop fuel r (Nat.div sid 2) ow lo hi with
        | none => rw [hr] at h; cases h
        | some r' =>
          rw [hr, Option.some.injEq] at h; subst h
          unfold seqTreeGet
          cases Nat.beq k 0
          · rw [cond_false]
            cases Nat.beq (Nat.mod k 2) 0
            · rw [cond_false]; exact seqTreePop_spec fuel r r' (Nat.div sid 2) ow lo hi hr (Nat.div k 2)
            · rw [cond_true]; exact ⟨rfl, fun p hp => Or.inl hp⟩
          · exact ⟨rfl, fun p hp => Or.inl hp⟩
      · rw [hsm, cond_true] at h
        cases hl : seqTreePop fuel l (Nat.div sid 2) ow lo hi with
        | none => rw [hl] at h; cases h
        | some l' =>
          rw [hl, Option.some.injEq] at h; subst h
          unfold seqTreeGet
          cases Nat.beq k 0
          · rw [cond_false]
            cases Nat.beq (Nat.mod k 2) 0
            · rw [cond_false]; exact ⟨rfl, fun p hp => Or.inl hp⟩
            · rw [cond_true]; exact seqTreePop_spec fuel l l' (Nat.div sid 2) ow lo hi hl (Nat.div k 2)
          · exact ⟨rfl, fun p hp => Or.inl hp⟩
    · rw [hs0, cond_true] at h
      cases sq with
      | nil => cases h
      | cons o0 l0 rest =>
        dsimp only at h
        cases hc : (Nat.beq o0 ow && Nat.beq l0 lo && Nat.beq (Nat.add lo len) hi)
        · rw [hc, cond_false] at h; cases h
        · rw [hc, cond_true, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, Nat.beq_eq] at hc
          obtain ⟨⟨rfl, rfl⟩, hhi⟩ := hc
          unfold seqTreeGet
          cases Nat.beq k 0
          · rw [cond_false]
            cases Nat.beq (Nat.mod k 2) 0
            · rw [cond_false]; exact ⟨rfl, fun p hp => Or.inl hp⟩
            · rw [cond_true]; exact ⟨rfl, fun p hp => Or.inl hp⟩
          · refine ⟨rfl, fun p hp => ?_⟩
            simp only [cond_true, PairSeq.toList, List.mem_cons] at hp ⊢
            rcases hp with rfl | hmem
            · exact Or.inr ⟨rfl, hhi⟩
            · exact Or.inl hmem

/-- Single-pass `O(K · N)` multi-site ownership-disjointness checker over a sorted `TaggedSpanSeq`. -/
def scanTaggedOwnerDisjoint (modW : Nat) (diffOwner : Bool) :
    Nat → Nat → Nat → Nat → SeqTree → TaggedSpanSeq → Bool
  | _, _, _, _, tr, .nil => seqTreeAllNil tr
  | prevLo, topOw, topHi, secHi, tr, .cons sid ow lo hi rest =>
    cond (Nat.ble prevLo lo && Nat.ble (Nat.add lo 1) hi && Nat.ble hi modW)
      (let bnd := cond (diffOwner && Nat.beq ow topOw) secHi topHi
       cond (Nat.ble bnd lo)
         (match seqTreePop 10 tr sid ow lo hi with
          | none => false
          | some tr' =>
            cond (Nat.beq ow topOw)
              (cond (Nat.ble topHi hi)
                (scanTaggedOwnerDisjoint modW diffOwner lo topOw hi secHi tr' rest)
                (scanTaggedOwnerDisjoint modW diffOwner lo topOw topHi secHi tr' rest))
              (cond (Nat.ble topHi hi)
                (scanTaggedOwnerDisjoint modW diffOwner lo ow hi topHi tr' rest)
                (cond (Nat.ble secHi hi)
                  (scanTaggedOwnerDisjoint modW diffOwner lo topOw topHi hi tr' rest)
                  (scanTaggedOwnerDisjoint modW diffOwner lo topOw topHi secHi tr' rest))))
         false)
      false

private theorem scanTaggedOwnerDisjoint_spec {modW : Nat} :
    ∀ (merged : TaggedSpanSeq) (prevLo topOw topHi secHi : Nat)
      (seen : List (Nat × Nat × Nat)) (tr : SeqTree),
      secHi ≤ topHi →
      (∀ s ∈ seen, s.2.1 ≤ prevLo) →
      (∀ s ∈ seen, s.2.2 ≤ topHi) →
      (∀ s ∈ seen, s.1 ≠ topOw → s.2.2 ≤ secHi) →
      (∀ s ∈ seen, s.2.1 < s.2.2 ∧ s.2.2 ≤ modW) →
      (∀ s₁ ∈ seen, ∀ s₂ ∈ seen, s₁.1 ≠ s₂.1 → s₁.2.2 ≤ s₂.2.1 ∨ s₂.2.2 ≤ s₁.2.1) →
      scanTaggedOwnerDisjoint modW true prevLo topOw topHi secHi tr merged = true →
      ∃ allSpans : List (Nat × Nat × Nat),
        (∀ s ∈ seen, s ∈ allSpans) ∧
        (∀ k p, p ∈ (seqTreeGet 10 tr k).2.toList → (p.1, p.2, p.2 + (seqTreeGet 10 tr k).1) ∈ allSpans) ∧
        (∀ s ∈ allSpans, s.2.1 < s.2.2 ∧ s.2.2 ≤ modW) ∧
        (∀ s₁ ∈ allSpans, ∀ s₂ ∈ allSpans, s₁.1 ≠ s₂.1 → s₁.2.2 ≤ s₂.2.1 ∨ s₂.2.2 ≤ s₁.2.1)
  | .nil, _, _, _, _, seen, tr, _, _, _, _, hwf_s, hdisj_s, hchk => by
    unfold scanTaggedOwnerDisjoint at hchk
    refine ⟨seen, fun _ h => h, fun k p hp => ?_, hwf_s, hdisj_s⟩
    rw [seqTreeAllNil_get 10 tr k hchk] at hp; cases hp
  | .cons sid ow lo hi rest, prevLo, topOw, topHi, secHi, seen, tr,
      hsec, hlo_s, htop_s, hsec_s, hwf_s, hdisj_s, hchk => by
    unfold scanTaggedOwnerDisjoint at hchk
    cases hc : (Nat.ble prevLo lo && Nat.ble (Nat.add lo 1) hi && Nat.ble hi modW)
    · rw [hc, cond_false] at hchk; cases hchk
    · rw [hc, cond_true] at hchk
      dsimp only at hchk
      rw [cond_boundFor_eq] at hchk
      cases hb : Nat.ble (boundFor true topOw topHi secHi ow) lo
      · rw [hb, cond_false] at hchk; cases hchk
      · rw [hb, cond_true] at hchk
        cases hpop : seqTreePop 10 tr sid ow lo hi with
        | none => rw [hpop] at hchk; cases hchk
        | some tr' =>
          rw [hpop] at hchk
          dsimp only at hchk
          rw [cond_updateTop_eq topOw topHi secHi ow hi
            (fun x y z => scanTaggedOwnerDisjoint modW true lo x y z tr' rest)] at hchk
          simp only [Bool.and_eq_true, nat_ble_true_iff] at hc hb
          have hprev_lo : prevLo ≤ lo := hc.1.1
          have hlo_hi : lo < hi := by have h12 := hc.1.2; change lo + 1 ≤ hi at h12; omega
          have hhi_mod : hi ≤ modW := hc.2
          have hdisj_cur : ∀ s ∈ seen, s.1 ≠ ow → s.2.2 ≤ lo := by
            intro s hs hne
            have hle_b : s.2.2 ≤ boundFor true topOw topHi secHi ow := by
              unfold boundFor
              split_ifs with hif
              · simp only [Bool.true_and, beq_iff_eq] at hif
                exact hsec_s s hs (hif ▸ hne)
              · exact htop_s s hs
            omega
          let u := updateTop topOw topHi secHi ow hi
          have hu_sec : u.2.2 ≤ u.2.1 := by
            dsimp only [u, updateTop]; split_ifs <;> dsimp only <;> omega
          have hu_top : ∀ s ∈ (ow, lo, hi) :: seen, s.2.2 ≤ u.2.1 := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hmem
            · dsimp only [u, updateTop]; split_ifs <;> dsimp only <;> omega
            · have := htop_s s hmem; dsimp only [u, updateTop]; split_ifs <;> dsimp only <;> omega
          have hu_sec_s : ∀ s ∈ (ow, lo, hi) :: seen, s.1 ≠ u.1 → s.2.2 ≤ u.2.2 := by
            intro s hs hne
            rcases List.mem_cons.mp hs with rfl | hmem
            · dsimp only [u, updateTop] at hne ⊢
              split_ifs at hne ⊢ with h1 h2
              · rw [beq_iff_eq] at h1; exact absurd h1 hne
              · exact absurd rfl hne
              · dsimp only; omega
            · have ht := htop_s s hmem
              dsimp only [u, updateTop] at hne ⊢
              split_ifs at hne ⊢ with h1 h2
              · exact hsec_s s hmem hne
              · exact ht
              · have := hsec_s s hmem hne; dsimp only; omega
          have hlo_next : ∀ s ∈ (ow, lo, hi) :: seen, s.2.1 ≤ lo := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hmem
            · exact le_rfl
            · exact le_trans (hlo_s s hmem) hprev_lo
          have hwf_next : ∀ s ∈ (ow, lo, hi) :: seen, s.2.1 < s.2.2 ∧ s.2.2 ≤ modW := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hmem
            · exact ⟨hlo_hi, hhi_mod⟩
            · exact hwf_s s hmem
          have hdisj_next : ∀ s₁ ∈ (ow, lo, hi) :: seen, ∀ s₂ ∈ (ow, lo, hi) :: seen,
              s₁.1 ≠ s₂.1 → s₁.2.2 ≤ s₂.2.1 ∨ s₂.2.2 ≤ s₁.2.1 := by
            intro s₁ hs₁ s₂ hs₂ hne
            rcases List.mem_cons.mp hs₁ with rfl | hm₁ <;> rcases List.mem_cons.mp hs₂ with rfl | hm₂
            · exact absurd rfl hne
            · exact Or.inr (hdisj_cur s₂ hm₂ (Ne.symm hne))
            · exact Or.inl (hdisj_cur s₁ hm₁ hne)
            · exact hdisj_s s₁ hm₁ s₂ hm₂ hne
          obtain ⟨allSpans, hseen', hcov', hwf', hdisj'⟩ :=
            scanTaggedOwnerDisjoint_spec rest lo u.1 u.2.1 u.2.2 ((ow, lo, hi) :: seen) tr'
              hu_sec hlo_next hu_top hu_sec_s hwf_next hdisj_next hchk
          refine ⟨allSpans, fun s hs => hseen' s (List.mem_cons_of_mem _ hs), fun k p hp => ?_, hwf', hdisj'⟩
          obtain ⟨hlen_eq, hpop_mem⟩ := seqTreePop_spec 10 tr tr' sid ow lo hi hpop k
          rcases hpop_mem p hp with hin | ⟨rfl, hhi_eq⟩
          · rw [← hlen_eq]; exact hcov' k p hin
          · rw [hhi_eq]; exact hseen' (ow, lo, hi) List.mem_cons_self

/-- Master soundness of `scanTaggedOwnerDisjoint`: a single `O(K · N)` pass proves distinct-thread
disjointness simultaneously for **all** pairs `(k₁, k₂)` of sites registered in `tr`! -/
theorem disjoint_of_scanTaggedOwnerDisjoint {modW : Nat} {tr : SeqTree} {merged : TaggedSpanSeq}
    (hchk : scanTaggedOwnerDisjoint modW true 0 0 0 0 tr merged = true) :
    ∀ k₁ k₂ ow₁ lo₁ ow₂ lo₂ : Nat,
      (ow₁, lo₁) ∈ (seqTreeGet 10 tr k₁).2.toList →
      (ow₂, lo₂) ∈ (seqTreeGet 10 tr k₂).2.toList →
      ow₁ ≠ ow₂ →
      DisjointMod (modW : Int) (lo₁ : Int) ((seqTreeGet 10 tr k₁).1 : Int)
        (lo₂ : Int) ((seqTreeGet 10 tr k₂).1 : Int) := by
  obtain ⟨allSpans, _, hcov, hwf, hdisj⟩ :=
    scanTaggedOwnerDisjoint_spec merged 0 0 0 0 [] tr le_rfl
      (by simp) (by simp) (by simp) (by simp) (by simp) hchk
  intro k₁ k₂ ow₁ lo₁ ow₂ lo₂ hm₁ hm₂ hne
  have hs₁ := hcov k₁ (ow₁, lo₁) hm₁
  have hs₂ := hcov k₂ (ow₂, lo₂) hm₂
  obtain ⟨hlt₁, hmod₁⟩ := hwf _ hs₁
  obtain ⟨hlt₂, hmod₂⟩ := hwf _ hs₂
  have hsep := hdisj _ hs₁ _ hs₂ hne
  dsimp only at hlt₁ hmod₁ hlt₂ hmod₂ hsep
  apply disjointMod_of_nonoverlap
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · exact Nat.cast_nonneg _
  · omega
  · omega
  · rcases hsep with h1 | h2
    · left; omega
    · right; omega

/-! ## 5. Double-Buffered `cp.async` + `wait_group 0` + `bar.sync 0` Loop Pipeline Ordering -/

/-- Structural specification of a single-entry CTA loop `[loopStart .. loopEnd]` synchronized by
two unguarded `cp.async.wait_group 0; bar.sync 0` barriers `(wait0, bar0)` and `(wait1, bar1)`,
with post-dominating `cp.async.commit_group` fences `proCommit` (prologue), `commit1` (stage 1),
and `commit2` (stage 2). -/
structure AsyncPipelineLoopSpec where
  proCommit : Nat
  loopStart : Nat
  wait0     : Nat
  bar0      : Nat
  commit1   : Nat
  wait1     : Nat
  bar1      : Nat
  commit2   : Nat
  loopEnd   : Nat
  deriving DecidableEq, Repr

def AsyncPipelineLoopSpec.wf (s : AsyncPipelineLoopSpec) : Bool :=
  Nat.ble (s.proCommit + 1) s.loopStart &&
  Nat.ble s.loopStart s.wait0 &&
  Nat.ble (s.wait0 + 1) s.bar0 &&
  Nat.ble (s.bar0 + 1) s.commit1 &&
  Nat.ble (s.commit1 + 1) s.wait1 &&
  Nat.ble (s.wait1 + 1) s.bar1 &&
  Nat.ble (s.bar1 + 1) s.commit2 &&
  Nat.ble s.commit2 s.loopEnd

def checkAsyncPipelinePairDir (s : AsyncPipelineLoopSpec) (siteW siteR : Nat) : Bool :=
  (Nat.ble (siteW + 1) s.proCommit && Nat.ble (s.bar0 + 1) siteR && Nat.ble siteR s.loopEnd) ||
  (Nat.ble (s.bar0 + 1) siteW && Nat.ble (siteW + 1) s.commit1 &&
   Nat.ble (s.bar1 + 1) siteR && Nat.ble siteR s.loopEnd) ||
  (Nat.ble (s.bar1 + 1) siteW && Nat.ble (siteW + 1) s.commit2 &&
   Nat.ble (s.bar0 + 1) siteR && Nat.ble (siteR + 1) s.wait1)

def checkAsyncPipelinePair (s : AsyncPipelineLoopSpec)
    (siteA : Nat) (isAsyncWriteA isGenReadA : Bool)
    (siteB : Nat) (isAsyncWriteB isGenReadB : Bool) : Bool :=
  s.wf &&
  ((isAsyncWriteA && isGenReadB && checkAsyncPipelinePairDir s siteA siteB) ||
   (isAsyncWriteB && isGenReadA && checkAsyncPipelinePairDir s siteB siteA))

def checkAsyncPipelineBatch (s : AsyncPipelineLoopSpec)
    (pairs : List (Nat × Bool × Bool × Nat × Bool × Bool)) : Bool :=
  pairs.all fun p =>
    checkAsyncPipelinePair s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

/-- Countdown loop guard equivalence (`setp.eq.s32 %r_cnt, B` vs `k + 1 < N`) when `B ≤ r₀`. -/
theorem countdown_ne_iff_lt {r0 B k N : Int}
    (hr0 : B ≤ r0)
    (hN : N = (if r0 - B ≤ 0 then 0 else r0 - B) + 1)
    (_hk0 : 0 ≤ k) (hkN : k < N) :
    (r0 - k ≠ B ↔ k + 1 < N) := by
  split_ifs at hN <;> omega

/-- PTX execution witness for a CTA loop satisfying `AsyncPipelineLoopSpec` on `PTXGraph G`
with `numIters` dynamic loop iterations. -/
structure AsyncLoopExecution {Ev Val : Type} (G : PTXGraph Ev Val)
    (s : AsyncPipelineLoopSpec) (numIters : Nat) where
  bar0Ev           : Nat → Ev
  bar1Ev           : Nat → Ev
  bar0_to_bar1     : ∀ k, k < numIters → G.baseCausality (bar0Ev k) (bar1Ev k)
  bar1_to_next_bar0 : ∀ k, k + 1 < numIters → G.baseCausality (bar1Ev k) (bar0Ev (k + 1))

namespace AsyncLoopExecution
variable {Ev Val : Type} {G : PTXGraph Ev Val} {s : AsyncPipelineLoopSpec} {numIters : Nat}

theorem bar0_le_bar0 (H : AsyncLoopExecution G s numIters) {k1 k2 : Nat}
    (hle : k1 ≤ k2) (hk2 : k2 < numIters) :
    bar0Ev H k1 = bar0Ev H k2 ∨ G.baseCausality (H.bar0Ev k1) (H.bar0Ev k2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih =>
    right
    have hstep1 := H.bar0_to_bar1 (k1 + d) (by omega)
    have hstep2 := H.bar1_to_next_bar0 (k1 + d) (by omega)
    have hstep := G.baseCausality_trans hstep1 hstep2
    rcases ih (by omega) with heq | hprev
    · rw [heq]; exact hstep
    · exact G.baseCausality_trans hprev hstep

theorem bar1_le_bar1 (H : AsyncLoopExecution G s numIters) {k1 k2 : Nat}
    (hle : k1 ≤ k2) (hk2 : k2 < numIters) :
    H.bar1Ev k1 = H.bar1Ev k2 ∨ G.baseCausality (H.bar1Ev k1) (H.bar1Ev k2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih =>
    right
    have hstep1 := H.bar1_to_next_bar0 (k1 + d) (by omega)
    have hstep2 := H.bar0_to_bar1 (k1 + d + 1) (by omega)
    have hstep := G.baseCausality_trans hstep1 hstep2
    rcases ih (by omega) with heq | hprev
    · rw [heq]; exact hstep
    · exact G.baseCausality_trans hprev hstep

/-- Event-occurrence predicate for an executed shared-memory instruction at `site` in `AsyncLoopExecution`. -/
def MemEventAt (H : AsyncLoopExecution G s numIters)
    (e : Ev) (site : Nat) (isAsyncWrite isGenRead : Bool) (k : Nat) : Prop :=
  (isAsyncWrite = true →
    G.isWrite e ∧
    (site < s.proCommit → 0 < numIters →
      ∃ f, G.fenceCovers f e ∧ G.baseCausality e f ∧ G.baseCausality f (H.bar0Ev 0)) ∧
    (s.bar0 < site ∧ site < s.commit1 →
      k < numIters ∧ G.baseCausality (H.bar0Ev k) e ∧
      ∃ f, G.fenceCovers f e ∧ G.baseCausality e f ∧ G.baseCausality f (H.bar1Ev k)) ∧
    (s.bar1 < site ∧ site < s.commit2 →
      k < numIters ∧ G.baseCausality (H.bar1Ev k) e ∧
      (k + 1 < numIters →
        ∃ f, G.fenceCovers f e ∧ G.baseCausality e f ∧ G.baseCausality f (H.bar0Ev (k + 1))))) ∧
  (isGenRead = true →
    G.isRead e ∧ ¬ G.isWrite e ∧
    (s.bar0 < site ∧ site ≤ s.loopEnd →
      k < numIters ∧ G.baseCausality (H.bar0Ev k) e ∧
      (k + 1 < numIters → G.baseCausality e (H.bar0Ev (k + 1)))) ∧
    (s.bar0 < site ∧ site < s.wait1 → G.baseCausality e (H.bar1Ev k)) ∧
    (s.bar1 < site ∧ site ≤ s.loopEnd → G.baseCausality (H.bar1Ev k) e))

private theorem dir_ppBaseCausality (H : AsyncLoopExecution G s numIters)
    (hs_wf : s.wf = true)
    {siteW siteR : Nat} {gW wR : Bool}
    (hdir : checkAsyncPipelinePairDir s siteW siteR = true)
    {eW eR : Ev} {kW kR : Nat}
    (hW : H.MemEventAt eW siteW true gW kW)
    (hR : H.MemEventAt eR siteR wR true kR) :
    G.ppBaseCausality eW eR ∨ G.ppBaseCausality eR eW := by
  unfold AsyncPipelineLoopSpec.wf at hs_wf
  simp only [Bool.and_eq_true, nat_ble_true_iff] at hs_wf
  obtain ⟨⟨⟨⟨⟨⟨⟨h_pl, h_lw0⟩, h_w0b0⟩, h_b0c1⟩, h_c1w1⟩, h_w1b1⟩, h_b1c2⟩, h_c2le⟩ := hs_wf
  obtain ⟨hw_is, hproW, hs1W, hs2W⟩ := hW.1 rfl
  obtain ⟨hr_is, hr_nw, hloopR, hs1R, hs2R⟩ := hR.2 rfl
  unfold checkAsyncPipelinePairDir at hdir
  simp only [Bool.or_eq_true, Bool.and_eq_true, nat_ble_true_iff] at hdir
  rcases hdir with (⟨⟨hw1, hr1⟩, hr2⟩ | ⟨⟨⟨hw1, hw2⟩, hr1⟩, hr2⟩) | ⟨⟨⟨hw1, hw2⟩, hr1⟩, hr2⟩
  · -- Case 1: Prologue cp.async write vs Loop shared read
    obtain ⟨hkR, hbar0_eR, _⟩ := hloopR ⟨by omega, hr2⟩
    obtain ⟨f, hfc, heW_f, hf_b0⟩ := hproW (by omega) (by omega)
    have hf_bR : G.baseCausality f (H.bar0Ev kR) := by
      rcases H.bar0_le_bar0 (Nat.zero_le kR) hkR with heq | hlt
      · rw [← heq]; exact hf_b0
      · exact G.baseCausality_trans hf_b0 hlt
    have hf_eR : G.baseCausality f eR := G.baseCausality_trans hf_bR hbar0_eR
    exact Or.inl ⟨G.baseCausality_trans heW_f hf_eR, Or.inr (Or.inr (Or.inl ⟨f, hfc, heW_f, hf_eR⟩))⟩
  · -- Case 2: Stage-1 cp.async write vs Stage-2 shared read
    obtain ⟨hkW, hb0_eW, f, hfc, heW_f, hf_b1W⟩ := hs1W ⟨by omega, by omega⟩
    obtain ⟨hkR, _, heR_next_b0⟩ := hloopR ⟨by omega, hr2⟩
    have hb1_eR := hs2R ⟨by omega, hr2⟩
    by_cases hle : kW ≤ kR
    · have hf_b1R : G.baseCausality f (H.bar1Ev kR) := by
        rcases H.bar1_le_bar1 hle hkR with heq | hlt
        · rw [← heq]; exact hf_b1W
        · exact G.baseCausality_trans hf_b1W hlt
      have hf_eR : G.baseCausality f eR := G.baseCausality_trans hf_b1R hb1_eR
      exact Or.inl ⟨G.baseCausality_trans heW_f hf_eR, Or.inr (Or.inr (Or.inl ⟨f, hfc, heW_f, hf_eR⟩))⟩
    · have heR_b0next : G.baseCausality eR (H.bar0Ev (kR + 1)) := heR_next_b0 (by omega)
      have heR_b0W : G.baseCausality eR (H.bar0Ev kW) := by
        rcases H.bar0_le_bar0 (by omega : kR + 1 ≤ kW) hkW with heq | hlt
        · rw [← heq]; exact heR_b0next
        · exact G.baseCausality_trans heR_b0next hlt
      exact Or.inr ⟨G.baseCausality_trans heR_b0W hb0_eW, Or.inr (Or.inr (Or.inr ⟨hr_is, hr_nw, hw_is⟩))⟩
  · -- Case 3: Stage-2 cp.async write vs Stage-1 shared read
    obtain ⟨hkW, hb1_eW, heW_next⟩ := hs2W ⟨by omega, by omega⟩
    obtain ⟨hkR, hb0_eR, _⟩ := hloopR ⟨by omega, by omega⟩
    have heR_b1R := hs1R ⟨by omega, by omega⟩
    by_cases hle : kR ≤ kW
    · have heR_b1W : G.baseCausality eR (H.bar1Ev kW) := by
        rcases H.bar1_le_bar1 hle hkW with heq | hlt
        · rw [← heq]; exact heR_b1R
        · exact G.baseCausality_trans heR_b1R hlt
      exact Or.inr ⟨G.baseCausality_trans heR_b1W hb1_eW, Or.inr (Or.inr (Or.inr ⟨hr_is, hr_nw, hw_is⟩))⟩
    · obtain ⟨f, hfc, heW_f, hf_b0next⟩ := heW_next (by omega)
      have hf_b0R : G.baseCausality f (H.bar0Ev kR) := by
        rcases H.bar0_le_bar0 (by omega : kW + 1 ≤ kR) hkR with heq | hlt
        · rw [← heq]; exact hf_b0next
        · exact G.baseCausality_trans hf_b0next hlt
      have hf_eR : G.baseCausality f eR := G.baseCausality_trans hf_b0R hb0_eR
      exact Or.inl ⟨G.baseCausality_trans heW_f hf_eR, Or.inr (Or.inr (Or.inl ⟨f, hfc, heW_f, hf_eR⟩))⟩

end AsyncLoopExecution

theorem asyncPipelinePair_ppBaseCausality {Ev Val : Type} {G : PTXGraph Ev Val}
    {s : AsyncPipelineLoopSpec} {numIters : Nat}
    (H : AsyncLoopExecution G s numIters)
    {siteA : Nat} {isAsyncWriteA isGenReadA : Bool}
    {siteB : Nat} {isAsyncWriteB isGenReadB : Bool}
    (hchk : checkAsyncPipelinePair s siteA isAsyncWriteA isGenReadA siteB isAsyncWriteB isGenReadB = true)
    {eA eB : Ev} {kA kB : Nat}
    (heA : H.MemEventAt eA siteA isAsyncWriteA isGenReadA kA)
    (heB : H.MemEventAt eB siteB isAsyncWriteB isGenReadB kB) :
    G.ppBaseCausality eA eB ∨ G.ppBaseCausality eB eA := by
  unfold checkAsyncPipelinePair at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨hs_wf, hcases⟩ := hchk
  rcases hcases with ⟨⟨hwA, hrB⟩, hdirAB⟩ | ⟨⟨hwB, hrA⟩, hdirBA⟩
  · subst hwA hrB
    exact H.dir_ppBaseCausality hs_wf hdirAB heA heB
  · subst hwB hrA
    exact (H.dir_ppBaseCausality hs_wf hdirBA heB heA).symm

theorem asyncPipelineBatch_ppBaseCausality {Ev Val : Type} {G : PTXGraph Ev Val}
    {s : AsyncPipelineLoopSpec} {numIters : Nat}
    (H : AsyncLoopExecution G s numIters)
    {pairs : List (Nat × Bool × Bool × Nat × Bool × Bool)}
    (hBatch : checkAsyncPipelineBatch s pairs = true)
    {p : Nat × Bool × Bool × Nat × Bool × Bool} (hp : p ∈ pairs)
    {eA eB : Ev} {kA kB : Nat}
    (heA : H.MemEventAt eA p.1 p.2.1 p.2.2.1 kA)
    (heB : H.MemEventAt eB p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 kB) :
    G.ppBaseCausality eA eB ∨ G.ppBaseCausality eB eA := by
  unfold checkAsyncPipelineBatch at hBatch
  rw [List.all_eq_true] at hBatch
  exact asyncPipelinePair_ppBaseCausality H (hBatch p hp) heA heB

-- General forward-chaining `∧`/`→`/`¬` + `omega` tactic for Tseitin-expanded DLF/DRF obligations
-- without exponential `grind` case-splitting.
open Lean Elab Tactic Meta in
elab "dlf_peel_omega" : tactic => do
  let mut freshIdx : Nat := 0
  for _ in [:24] do
    if (← getUnsolvedGoals).isEmpty then return
    let mut unpacked := true
    while unpacked do
      unpacked := false
      let g ← getMainGoal
      let lctx ← g.withContext getLCtx
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty ← g.withContext <| instantiateMVars decl.type
        if ty.isAppOfArity ``And 2 then
          let n1 := Name.mkSimple s!"_dpl_{freshIdx}"
          let n2 := Name.mkSimple s!"_dpr_{freshIdx}"
          freshIdx := freshIdx + 1
          let g' ← g.withContext do
            let e := mkFVar decl.fvarId
            let p1 ← mkAppM ``And.left #[e]
            let p2 ← mkAppM ``And.right #[e]
            let g1 ← g.assert n1 (ty.appFn!.appArg!) p1
            let (_, g1) ← g1.intro1
            let g2 ← g1.assert n2 (ty.appArg!) p2
            let (_, g2) ← g2.intro1
            g2.clear decl.fvarId
          replaceMainGoal [g']
          unpacked := true
          break
    try evalTactic (← `(tactic| first | assumption | omega)); return
    catch _ => pure ()
    let mut progress := false
    let g ← getMainGoal
    let lctx ← g.withContext getLCtx
    let boolEqs : Array (TSyntax `term) ← g.withContext do
      let mut arr : Array (TSyntax `term) := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let dt ← instantiateMVars d.type
        if dt.isAppOfArity ``Eq 3 && dt.appArg!.isConstOf ``Bool.true then
          arr := arr.push (mkIdent d.userName)
      return arr
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← g.withContext <| instantiateMVars decl.type
      if ty.isArrow || ty.isAppOfArity ``Not 1 then
        let (dom, cod) :=
          if ty.isArrow then (ty.bindingDomain!, ty.bindingBody!)
          else (ty.appArg!, mkConst ``False)
        let isBareNegBool := cod.isConstOf ``False && dom.isAppOfArity ``Eq 3 &&
          (dom.appArg!.isConstOf ``Bool.true)
        if isBareNegBool then continue
        let saved ← saveState
        try
          let mvar ← g.withContext <| mkFreshExprMVar dom
          let subGoal := mvar.mvarId!
          let (subGoals, _) ← runTactic subGoal (← `(tactic|
            first | assumption | omega
                  | (constructor <;> first | assumption | omega)
                  | (simp (config := { decide := false, failIfUnchanged := false }) only
                      [$[$boolEqs:term],*, ite_true, ite_false, eq_self,
                       true_and, and_true, false_and, and_false, or_false, false_or,
                       not_true_eq_false, not_false_eq_true]; omega)))
          if subGoals.isEmpty then
            let nm := Name.mkSimple s!"_dpm_{freshIdx}"
            freshIdx := freshIdx + 1
            let pf ← g.withContext <| instantiateMVars mvar
            let res := mkApp (mkFVar decl.fvarId) pf
            let g1 ← g.assert nm cod res
            let (_, g1) ← g1.intro1
            let g2 ← g1.clear decl.fvarId
            replaceMainGoal [g2]
            progress := true
            break
          else
            restoreState saved
        catch _ =>
          restoreState saved
    if !progress then break
  if !(← getUnsolvedGoals).isEmpty then
    let gRem ← getMainGoal
    let lctxSize ← gRem.withContext do return (← getLCtx).size
    if lctxSize <= 40 then
      evalTactic (← `(tactic| first | assumption | omega | grind))
    else
      evalTactic (← `(tactic| first | assumption | omega))

-- Linear-time DAG Tseitin unit propagation + LIA (`omega`) decision procedure.
-- Preserves shared subformulas (no exponential `simp` DAG-to-tree unfolding).
section DlfDagOmega
open Lean Elab Tactic Meta

private partial def collectConjuncts (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then
    collectConjuncts e.appFn!.appArg! ++ collectConjuncts e.appArg!
  else
    #[e]

private partial def collectDisjuncts (e : Expr) : Array Expr :=
  if e.isAppOfArity ``Or 2 then
    collectDisjuncts e.appFn!.appArg! ++ collectDisjuncts e.appArg!
  else
    #[e]

private partial def buildAndProof (e : Expr) (lookup : Expr → Option Expr) : Option Expr :=
  if e.isAppOfArity ``And 2 then do
    let p1 ← buildAndProof e.appFn!.appArg! lookup
    let p2 ← buildAndProof e.appArg! lookup
    return mkApp4 (mkConst ``And.intro) e.appFn!.appArg! e.appArg! p1 p2
  else
    lookup e

private partial def buildNotAndOfNotElem (e : Expr) (negLookup : Expr → Option Expr) : Option Expr :=
  if e.isAppOfArity ``And 2 then
    let l := e.appFn!.appArg!
    let r := e.appArg!
    match buildNotAndOfNotElem l negLookup with
    | some nl =>
      some <| Expr.lam `h e (mkApp nl (mkApp3 (mkConst ``And.left) l r (mkBVar 0))) .default
    | none =>
      match buildNotAndOfNotElem r negLookup with
      | some nr =>
        some <| Expr.lam `h e (mkApp nr (mkApp3 (mkConst ``And.right) l r (mkBVar 0))) .default
      | none => none
  else
    negLookup e

private partial def buildOrProof (e : Expr) (lookup : Expr → Option Expr) : Option Expr :=
  if e.isAppOfArity ``Or 2 then
    let l := e.appFn!.appArg!
    let r := e.appArg!
    match buildOrProof l lookup with
    | some pl => some <| mkApp3 (mkConst ``Or.inl) l r pl
    | none =>
      match buildOrProof r lookup with
      | some pr => some <| mkApp3 (mkConst ``Or.inr) l r pr
      | none => none
  else
    lookup e

private partial def buildNotOrProof (e : Expr) (negLookup : Expr → Option Expr) : Option Expr :=
  if e.isAppOfArity ``Or 2 then do
    let l := e.appFn!.appArg!
    let r := e.appArg!
    let nl ← buildNotOrProof l negLookup
    let nr ← buildNotOrProof r negLookup
    return Expr.lam `h e
      (mkApp6 (mkConst ``Or.elim) l r (mkConst ``False) (mkBVar 0) nl nr) .default
  else
    negLookup e

/-- Given `h : ¬ e` where `e` is a tree of `And`, if every conjunct except one is in `lookup`,
return `(missingConjunct, proof of ¬ missingConjunct)`. -/
private partial def peelNotAnd (e : Expr) (h : Expr) (lookup : Expr → Option Expr) :
    Option (Expr × Expr) :=
  if e.isAppOfArity ``And 2 then
    let l := e.appFn!.appArg!
    let r := e.appArg!
    match buildAndProof l lookup with
    | some pl =>
      let hr := Expr.lam `hr r (mkApp h (mkApp4 (mkConst ``And.intro) l r pl (mkBVar 0))) .default
      peelNotAnd r hr lookup
    | none =>
      match buildAndProof r lookup with
      | some pr =>
        let hl := Expr.lam `hl l (mkApp h (mkApp4 (mkConst ``And.intro) l r (mkBVar 0) pr)) .default
        peelNotAnd l hl lookup
      | none => none
  else
    some (e, h)

/-- Given `h : e` where `e` is a tree of `Or`, if every disjunct except one is refuted in `negLookup`,
return `(remainingDisjunct, proof of remainingDisjunct)`. -/
private partial def peelOr (e : Expr) (h : Expr) (negLookup : Expr → Option Expr) :
    Option (Expr × Expr) :=
  if e.isAppOfArity ``Or 2 then
    let l := e.appFn!.appArg!
    let r := e.appArg!
    match buildNotOrProof l negLookup with
    | some nl =>
      let hr := mkApp6 (mkConst ``Or.elim) l r r h
        (Expr.lam `hl l (mkApp2 (mkConst ``False.elim [Level.zero]) r (mkApp nl (mkBVar 0))) .default)
        (Expr.lam `hr r (mkBVar 0) .default)
      peelOr r hr negLookup
    | none =>
      match buildNotOrProof r negLookup with
      | some nr =>
        let hl := mkApp6 (mkConst ``Or.elim) l r l h
          (Expr.lam `hl l (mkBVar 0) .default)
          (Expr.lam `hr r (mkApp2 (mkConst ``False.elim [Level.zero]) l (mkApp nr (mkBVar 0))) .default)
        peelOr l hl negLookup
      | none => none
  else
    some (e, h)

private def isBoolTrueEq (ty : Expr) : Bool :=
  ty.isAppOfArity ``Eq 3 && ty.appArg!.isConstOf ``Bool.true

private def isNotOf (ty : Expr) : Option Expr :=
  if ty.isAppOfArity ``Not 1 then some ty.appArg!
  else if ty.isArrow && ty.bindingBody!.isConstOf ``False then some ty.bindingDomain!
  else none

private def parseIntLit? (e : Expr) : Option Int :=
  match e.nat? with
  | some n => some (Int.ofNat n)
  | none =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg!.rawNatLit? with
      | some n => some (Int.ofNat n)
      | none => none
    else if e.isAppOfArity ``Neg.neg 3 then
      match e.appArg!.nat? with
      | some n => some (- Int.ofNat n)
      | none =>
        if e.appArg!.isAppOfArity ``OfNat.ofNat 3 then
          match e.appArg!.appFn!.appArg!.rawNatLit? with
          | some n => some (- Int.ofNat n)
          | none => none
        else none
    else none

/-- Recognize an exact 1-variable affine `Int` expression `a * v + c` (or constant `c` when `v = none`),
reducing exact `HDiv`/`HMod` by positive constant `d` whenever `d ∣ a` (since `(a * v + c) / d = (a / d) * v + c / d`
and `(a * v + c) % d = c % d` for all `v : Int`). -/
private partial def parseAffine? (e : Expr) : Option (Option FVarId × Int × Int) :=
  match parseIntLit? e with
  | some c => some (none, 0, c)
  | none =>
    match e.fvarId? with
    | some fv => some (some fv, 1, 0)
    | none =>
      if e.isAppOfArity ``Neg.neg 3 then
        match parseAffine? e.appArg! with
        | some (v, a, c) => some (v, -a, -c)
        | none => none
      else if e.isAppOfArity ``HAdd.hAdd 6 then
        match parseAffine? e.appFn!.appArg!, parseAffine? e.appArg! with
        | some (v1, a1, c1), some (v2, a2, c2) =>
          match v1, v2 with
          | none, _ => some (v2, a2, c1 + c2)
          | _, none => some (v1, a1, c1 + c2)
          | some x1, some x2 =>
            if x1 == x2 then
              let a := a1 + a2
              some (if a == 0 then none else some x1, a, c1 + c2)
            else none
        | _, _ => none
      else if e.isAppOfArity ``HSub.hSub 6 then
        match parseAffine? e.appFn!.appArg!, parseAffine? e.appArg! with
        | some (v1, a1, c1), some (v2, a2, c2) =>
          match v1, v2 with
          | none, _ => some (v2, -a2, c1 - c2)
          | _, none => some (v1, a1, c1 - c2)
          | some x1, some x2 =>
            if x1 == x2 then
              let a := a1 - a2
              some (if a == 0 then none else some x1, a, c1 - c2)
            else none
        | _, _ => none
      else if e.isAppOfArity ``HMul.hMul 6 then
        match parseAffine? e.appFn!.appArg!, parseAffine? e.appArg! with
        | some (none, _, k), some (v, a, c) =>
          let a' := k * a
          some (if a' == 0 then none else v, a', k * c)
        | some (v, a, c), some (none, _, k) =>
          let a' := k * a
          some (if a' == 0 then none else v, a', k * c)
        | _, _ => none
      else if e.isAppOfArity ``HDiv.hDiv 6 then
        match parseAffine? e.appFn!.appArg!, parseIntLit? e.appArg! with
        | some (v, a, c), some d =>
          if d > 0 && a % d == 0 then
            let a' := a / d
            some (if a' == 0 then none else v, a', c / d)
          else none
        | _, _ => none
      else if e.isAppOfArity ``HMod.hMod 6 then
        match parseAffine? e.appFn!.appArg!, parseIntLit? e.appArg! with
        | some (_, a, c), some d =>
          if d > 0 && a % d == 0 then
            some (none, 0, c % d)
          else none
        | _, _ => none
      else none

private def mkIntLitTerm (n : Int) : MetaM (TSyntax `term) := do
  if n >= 0 then
    let lit := Syntax.mkNumLit (toString n.toNat)
    `(term| ($lit : Int))
  else
    let lit := Syntax.mkNumLit (toString (-n).toNat)
    `(term| (- ($lit : Int)))

private def mkAffineTerm (v? : Option FVarId) (a c : Int) : MetaM (TSyntax `term) := do
  match v? with
  | none => mkIntLitTerm c
  | some fv =>
    if a == 0 then mkIntLitTerm c
    else
      let vId := mkIdent (← fv.getUserName)
      let lin ←
        if a == 1 then `(term| $vId)
        else
          let aT ← mkIntLitTerm a
          `(term| ($aT * $vId))
      if c == 0 then return lin
      else
        let cT ← mkIntLitTerm c
        `(term| ($lin + $cT))

private def collectExprFVars (e : Expr) : Std.HashSet FVarId :=
  (Lean.collectFVars {} e).fvarIds.foldl (fun s v => s.insert v) {}

/-- Check whether `e` contains only simple `max(0, x)`-style `ite`s: no `Bool.true`, no `HDiv`/`HMod`,
no large wrap constants (`|k| ≥ 65536`), and all `ite` conditions identical of the form `0 ≤ v`. -/
private def isSimpleMaxZeroIte (e : Expr) : Bool :=
  if (e.find? (fun t => t.isConstOf ``Bool.true || t.isAppOfArity ``HDiv.hDiv 6 || t.isAppOfArity ``HMod.hMod 6)).isSome then
    false
  else if (e.find? (fun t => match parseIntLit? t with | some n => n >= 65536 || n <= -65536 | none => false)).isSome then
    false
  else
    let rec go (t : Expr) (seen : Option Expr) : Option (Option Expr) :=
      match t with
      | .app (.app (.app (.app (.app (.const ``ite _) _) c) _) th) el =>
        let isZeroLe := c.isAppOfArity ``LE.le 4 && parseIntLit? c.appFn!.appArg! == some 0
        if !isZeroLe then none
        else match seen with
          | none =>
            match go th (some c) with
            | some s1 => go el s1
            | none => none
          | some c0 =>
            if c == c0 then
              match go th seen with
              | some s1 => go el s1
              | none => none
            else none
      | .app f a =>
        match go f seen with
        | some s1 => go a s1
        | none => none
      | _ => some seen
    match go e none with
    | some (some _) => true
    | _ => false

/-- Cone-of-influence slice for an LIA `omega` subgoal: drops all `Iff`/`Or`/`Not-And`
hypotheses and any `x = rhs` definitions not transitively reachable from `seed` and
relevant constraints, preventing `omega` from splitting unrelated `ite` chains. -/
private def sliceForOmega (g : MVarId) (target? : Option Expr) (dropIteDefs : Bool := false) : MetaM MVarId :=
  g.withContext do
    let lctx ← getLCtx
    let mut defs : Array (FVarId × FVarId × Std.HashSet FVarId × Bool) := #[] -- (hypFv, lhsVar, rhsVars, hasDivMod)
    let mut constraints : Array (FVarId × Std.HashSet FVarId) := #[]
    let mut dropFVars : Array FVarId := #[]
    let mut unresVars : Std.HashSet FVarId := {}
    for d in lctx do
      if d.isImplementationDetail || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Iff 2 || ty.isAppOfArity ``Or 2 || isBoolTrueEq ty then
        dropFVars := dropFVars.push d.fvarId
        continue
      if let some inner := isNotOf ty then
        if inner.isAppOfArity ``And 2 || isBoolTrueEq inner then
          dropFVars := dropFVars.push d.fvarId
          continue
      -- Skip non-Prop declarations (variables like x_0 : Int, f_0 : Int → Int)
      if !(← isProp ty) then continue
      -- Check if `ty` is a variable definition `x = rhs` (with `x` an Int FVar not in `rhs`)
      let isDef : Option (FVarId × Std.HashSet FVarId × Bool × Bool × Bool) :=
        if ty.isAppOfArity ``Eq 3 then
          let lhs := ty.appFn!.appArg!
          let rhs := ty.appArg!
          match lhs.fvarId? with
          | some lv =>
            let rvs := collectExprFVars rhs
            let hasUnresolvedBool := (rhs.find? (fun e => e.isConstOf ``Bool.true)).isSome
            let hasIte := (rhs.find? (fun e => e.isConstOf ``ite)).isSome
            let hasDivMod := (rhs.find? (fun e => e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6)).isSome
            let hasMagicDiv := (rhs.find? (fun e =>
              if e.isAppOfArity ``HDiv.hDiv 6 then
                match parseIntLit? e.appArg! with
                | some n => n >= 2147483648
                | none => false
              else false)).isSome
            let targetMentionsLv :=
              match target? with
              | some t => (collectExprFVars t).contains lv
              | none => false
            let skipDef := (hasIte && !isSimpleMaxZeroIte rhs) || hasUnresolvedBool || (hasMagicDiv && !targetMentionsLv)
            if !rvs.contains lv then some (lv, rvs, skipDef, hasUnresolvedBool, hasDivMod) else none
          | none => none
        else none
      match isDef with
      | some (lv, rvs, skipDef, isUnres, hasDivMod) =>
        if dropIteDefs && skipDef then
          if isUnres then unresVars := unresVars.insert lv
          dropFVars := dropFVars.push d.fvarId
        else
          defs := defs.push (d.fvarId, lv, rvs, hasDivMod)
      | none =>
        let hasUnresBool := (ty.find? (fun e => e.isConstOf ``Bool.true)).isSome
        let hasIte := (ty.find? (fun e => e.isConstOf ``ite)).isSome
        if dropIteDefs && ((hasIte && !isSimpleMaxZeroIte ty) || (hasUnresBool && target?.isSome)) then
          dropFVars := dropFVars.push d.fvarId
        else
          constraints := constraints.push (d.fvarId, collectExprFVars ty)
    -- Order-independent fixpoint: propagate `unresVars` through div/mod definitions
    -- (needed because `simp at h` reorders modified hypotheses to the end of `lctx`).
    if dropIteDefs && !unresVars.isEmpty then
      let mut uChanged := true
      while uChanged do
        uChanged := false
        let mut nextDefs : Array (FVarId × FVarId × Std.HashSet FVarId × Bool) := #[]
        for (hfv, lv, rvs, hasDivMod) in defs do
          if hasDivMod && rvs.any (fun v => unresVars.contains v) then
            unresVars := unresVars.insert lv
            dropFVars := dropFVars.push hfv
            uChanged := true
          else
            nextDefs := nextDefs.push (hfv, lv, rvs, hasDivMod)
        defs := nextDefs
    let mut live : Std.HashSet FVarId := {}
    match target? with
    | some t => live := collectExprFVars t
    | none =>
      for (_, cvs) in constraints do
        for v in cvs do live := live.insert v
    let mut keepHyps : Std.HashSet FVarId := {}
    let mut changed := true
    while changed do
      changed := false
      for (hfv, lv, rvs, _) in defs do
        if keepHyps.contains hfv then continue
        if live.contains lv then
          keepHyps := keepHyps.insert hfv
          for v in rvs do
            if !live.contains v then
              live := live.insert v
              changed := true
      for (hfv, cvs) in constraints do
        if keepHyps.contains hfv then continue
        -- For leaf probes (`target?.isSome`), only include constraints whose vars are
        -- already in `live` (or simple 1-2 var bounds touching `live`), never transitively
        -- dragging in unrelated equations from large derived constraints!
        let touches :=
          match target? with
          | none => true
          | some _ =>
            (cvs.size <= 2 && cvs.any (fun v => live.contains v)) ||
            (!cvs.isEmpty && cvs.all (fun v => live.contains v))
        if touches then
          keepHyps := keepHyps.insert hfv
          if target?.isNone || cvs.size <= 2 then
            for v in cvs do
              if !live.contains v then
                live := live.insert v
                changed := true
    for (hfv, _, _, _) in defs do
      if !keepHyps.contains hfv then dropFVars := dropFVars.push hfv
    for (hfv, _) in constraints do
      if !keepHyps.contains hfv then dropFVars := dropFVars.push hfv
    g.tryClearMany dropFVars

/-- Extract `(fv, div, innerOff, outerOff)` from `fv`, `fv + c`, `(fv + c0) / d + c1`, or `(fv - c0) / d + c1` (`1 ≤ d ≤ 16`) for finite-domain upper-bound detection. -/
private def parseVarDivPlusLit? (e : Expr) : Option (FVarId × Int × Int × Int) :=
  let parseVarPlus (x : Expr) : Option (FVarId × Int) :=
    match x.fvarId? with
    | some fv => some (fv, 0)
    | none =>
      if x.isAppOfArity ``HAdd.hAdd 6 then
        let a := x.appFn!.appArg!
        let b := x.appArg!
        match a.fvarId?, parseIntLit? b with
        | some fv, some c => some (fv, c)
        | _, _ =>
          match b.fvarId?, parseIntLit? a with
          | some fv, some c => some (fv, c)
          | _, _ => none
      else if x.isAppOfArity ``HSub.hSub 6 then
        match x.appFn!.appArg!.fvarId?, parseIntLit? x.appArg! with
        | some fv, some c => some (fv, -c)
        | _, _ => none
      else none
  let parseDiv (x : Expr) : Option (FVarId × Int × Int) :=
    match x.fvarId? with
    | some fv => some (fv, 1, 0)
    | none =>
      if x.isAppOfArity ``HDiv.hDiv 6 then
        match parseVarPlus x.appFn!.appArg!, parseIntLit? x.appArg! with
        | some (fv, c0), some d => if d >= 1 && d <= 16 then some (fv, d, c0) else none
        | _, _ => none
      else none
  match parseDiv e with
  | some (fv, d, c0) => some (fv, d, c0, 0)
  | none =>
    if e.isAppOfArity ``HAdd.hAdd 6 then
      let a := e.appFn!.appArg!
      let b := e.appArg!
      match parseDiv a, parseIntLit? b with
      | some (fv, d, c0), some c1 => some (fv, d, c0, c1)
      | _, _ =>
        match parseDiv b, parseIntLit? a with
        | some (fv, d, c0), some c1 => some (fv, d, c0, c1)
        | _, _ => none
    else if e.isAppOfArity ``HSub.hSub 6 then
      match parseDiv e.appFn!.appArg!, parseIntLit? e.appArg! with
      | some (fv, d, c0), some c1 => some (fv, d, c0, -c1)
      | _, _ => none
    else none

/-- Unconditional distributivity of Euclidean `mod`/`div` over `ite` so `omega` splits `ite`
instead of abstracting `(if c then a else b) / m` as an opaque variable. -/
theorem ite_emod {c : Prop} [Decidable c] (a b m : Int) :
    (if c then a else b) % m = if c then a % m else b % m := by
  split <;> rfl

theorem ite_ediv {c : Prop} [Decidable c] (a b m : Int) :
    (if c then a else b) / m = if c then a / m else b / m := by
  split <;> rfl

/-- Unconditional modular invariance: adding a multiple of `m` vanishes modulo `m`. -/
theorem add_emod_of_dvd (e K m : Int) (h : K % m = 0) :
    (e + K) % m = e % m := by
  rw [Int.add_emod, h, add_zero, Int.emod_emod]

/-- Unconditional modular invariance across unsigned wrap: `(if c then e + K else e) % m = e % m`
whenever `K % m = 0` (strictly shrinking: never duplicates `ite` branches). -/
theorem ite_add_emod_of_dvd {c : Prop} [Decidable c] (e K m : Int) (h : K % m = 0) :
    (if c then e + K else e) % m = e % m := by
  split
  · exact add_emod_of_dvd e K m h
  · rfl

/-- Unconditional Euclidean remainder reduction (`0 < d ≤ m`):
`(x - ((x % m) / d) * d) % m = (x % m) % d`. -/
theorem sub_emod_ediv_mul_emod (x m d : Int) (hd : 0 < d) (hdm : d ≤ m) :
    (x - ((x % m) / d) * d) % m = (x % m) % d := by
  have h1 : x = m * (x / m) + x % m := (Int.mul_ediv_add_emod x m).symm
  have h2 : x % m = d * ((x % m) / d) + (x % m) % d := (Int.mul_ediv_add_emod (x % m) d).symm
  have h3 : 0 ≤ (x % m) % d := Int.emod_nonneg _ (by omega)
  have h4 : (x % m) % d < d := Int.emod_lt_of_pos _ hd
  have h5 : x - ((x % m) / d) * d = (x % m) % d + m * (x / m) := by linarith
  rw [h5, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 (by omega)]

theorem eq_ite_true {x a b : Int} {c : Prop} {inst : Decidable c}
    (h : x = @ite Int c inst a b) (hc : c) : x = a := by
  cases inst with
  | isTrue _ => exact h
  | isFalse hnc => exact absurd hc hnc

theorem eq_ite_false {x a b : Int} {c : Prop} {inst : Decidable c}
    (h : x = @ite Int c inst a b) (hc : ¬ c) : x = b := by
  cases inst with
  | isTrue hcc => exact absurd hcc hc
  | isFalse _ => exact h

/-- Pure order-theory lower-bound projections for `Int` `max` encoded as `if a ≤ b then b else a`. -/
theorem ite_max_le_left {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : c = @ite Int (a ≤ b) inst b a) : a ≤ c := by
  subst h; cases inst <;> (dsimp only [ite]; omega)

theorem ite_max_le_right {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : c = @ite Int (a ≤ b) inst b a) : b ≤ c := by
  subst h; cases inst <;> (dsimp only [ite]; omega)

theorem ite_max_le_trans_left {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : @ite Int (a ≤ b) inst b a ≤ c) : a ≤ c := by
  cases inst <;> (dsimp only [ite] at h; omega)

theorem ite_max_le_trans_right {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : @ite Int (a ≤ b) inst b a ≤ c) : b ≤ c := by
  cases inst <;> (dsimp only [ite] at h; omega)

theorem not_le_ite_max_left {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : ¬ c ≤ @ite Int (a ≤ b) inst b a) : a < c := by
  cases inst <;> (dsimp only [ite] at h; omega)

theorem not_le_ite_max_right {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : ¬ c ≤ @ite Int (a ≤ b) inst b a) : b < c := by
  cases inst <;> (dsimp only [ite] at h; omega)

theorem not_lt_ite_max_left {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : ¬ c < @ite Int (a ≤ b) inst b a) : a ≤ c := by
  cases inst <;> (dsimp only [ite] at h; omega)

theorem not_lt_ite_max_right {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : ¬ c < @ite Int (a ≤ b) inst b a) : b ≤ c := by
  cases inst <;> (dsimp only [ite] at h; omega)

theorem lt_ite_max_trans_left {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : @ite Int (a ≤ b) inst b a < c) : a < c := by
  cases inst <;> (dsimp only [ite] at h; omega)

theorem lt_ite_max_trans_right {a b c : Int} {inst : Decidable (a ≤ b)}
    (h : @ite Int (a ≤ b) inst b a < c) : b < c := by
  cases inst <;> (dsimp only [ite] at h; omega)

/-- Match `@ite Int (a ≤ b) inst b a` (`max a b`) and return `(a, b, inst)`. -/
private def matchIntMaxIte? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    if args[0]!.isConstOf ``Int && args[1]!.isAppOfArity ``LE.le 4 then
      let leArgs := args[1]!.getAppArgs
      if leArgs[0]!.isConstOf ``Int && args[3]! == leArgs[3]! && args[4]! == leArgs[2]! then
        some (leArgs[2]!, leArgs[3]!, args[2]!)
      else none
    else none
  else none

/-- Count occurrences of `ite` in `e` up to a small cap. -/
private partial def countIteCapped (e : Expr) (cap : Nat) : Nat :=
  if cap == 0 then 0
  else
    let self := if e.isConstOf ``ite then 1 else 0
    if self >= cap then cap
    else match e with
      | .app f a =>
        let c1 := self + countIteCapped f (cap - self)
        if c1 >= cap then cap else c1 + countIteCapped a (cap - c1)
      | .lam _ _ b _ | .forallE _ _ b _ => self + countIteCapped b (cap - self)
      | .letE _ _ v b _ =>
        let c1 := self + countIteCapped v (cap - self)
        if c1 >= cap then cap else c1 + countIteCapped b (cap - c1)
      | .mdata _ b => self + countIteCapped b (cap - self)
      | .proj _ _ b => self + countIteCapped b (cap - self)
      | _ => self

/-- Recursively collect lower-bound inequalities `leaf ≤ rhs` from `pf : e ≤ rhs` where `e` is a tree of `max` `ite`s. -/
private partial def collectMaxLeBounds (e rhs pf : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  match matchIntMaxIte? e with
  | some (a, b, inst) =>
    let pfL := mkAppN (mkConst ``ite_max_le_trans_left) #[a, b, rhs, inst, pf]
    let pfR := mkAppN (mkConst ``ite_max_le_trans_right) #[a, b, rhs, inst, pf]
    let acc := collectMaxLeBounds a rhs pfL acc
    collectMaxLeBounds b rhs pfR acc
  | none =>
    if countIteCapped e 3 <= 2 then
      let leTy := mkAppN (mkConst ``LE.le [Level.zero]) #[mkConst ``Int, mkConst ``Int.instLEInt, e, rhs]
      acc.push (leTy, pf)
    else acc

/-- Recursively collect strict inequalities `leaf < rhs` from `pf : e < rhs` where `e` is a tree of `max` `ite`s. -/
private partial def collectMaxLtBounds (e rhs pf : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  match matchIntMaxIte? e with
  | some (a, b, inst) =>
    let pfL := mkAppN (mkConst ``lt_ite_max_trans_left) #[a, b, rhs, inst, pf]
    let pfR := mkAppN (mkConst ``lt_ite_max_trans_right) #[a, b, rhs, inst, pf]
    let acc := collectMaxLtBounds a rhs pfL acc
    collectMaxLtBounds b rhs pfR acc
  | none =>
    if countIteCapped e 3 <= 2 then
      let ltTy := mkAppN (mkConst ``LT.lt [Level.zero]) #[mkConst ``Int, mkConst ``Int.instLTInt, e, rhs]
      acc.push (ltTy, pf)
    else acc

/-- Find an `Int` FVar `v` with known finite bounds `lo ≤ v < hi` (`1 ≤ hi - lo ≤ 32`),
preferring the smallest span `hi - lo`, or fall back to `(v, 0, 0)` for `0 ≤ v` not yet split on
`v = 0` vs `1 ≤ v`. -/
private def findFiniteSplit? (g : MVarId) (alreadySplit : Std.HashSet FVarId) :
    MetaM (Option (FVarId × Int × Int)) :=
  g.withContext do
    let mut lower : Std.HashMap FVarId Int := {}
    let mut upper : Std.HashMap FVarId Int := {}
    let mut pos : Std.HashSet FVarId := {}
    let recordLower (m : Std.HashMap FVarId Int) (fv : FVarId) (lo : Int) : Std.HashMap FVarId Int :=
      match m.get? fv with
      | some prev => if lo > prev then m.insert fv lo else m
      | none => m.insert fv lo
    let recordUpper (m : Std.HashMap FVarId Int) (fv : FVarId) (hi : Int) : Std.HashMap FVarId Int :=
      match m.get? fv with
      | some prev => if hi < prev then m.insert fv hi else m
      | none => m.insert fv hi
    let parseConst? (e : Expr) : Option Int :=
      match parseAffine? e with
      | some (none, _, c) => some c
      | _ => none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      -- `c ≤ (v + c0) / d + off` or `(v + c0) / d + off ≤ hi`, and affine `c ≤ a*v + b` / `a*v + b ≤ hi`
      if ty.isAppOfArity ``LE.le 4 then
        let a := ty.appFn!.appArg!
        let b := ty.appArg!
        if let some c := parseConst? a then
          if let some (fv, d, c0, off) := parseVarDivPlusLit? b then
            let lo := d * (c - off) - c0
            lower := recordLower lower fv lo
            if lo >= 1 then pos := pos.insert fv
          else if let some (some fv, coeff, off) := parseAffine? b then
            if coeff > 0 then
              let lo := (c - off + coeff - 1) / coeff
              lower := recordLower lower fv lo
              if lo >= 1 then pos := pos.insert fv
        if let some hi := parseConst? b then
          if let some (fv, d, c0, off) := parseVarDivPlusLit? a then
            upper := recordUpper upper fv (d * (hi - off + 1) - c0)
          else if let some (some fv, coeff, off) := parseAffine? a then
            if coeff > 0 then
              upper := recordUpper upper fv ((hi - off) / coeff + 1)
      -- `c < (v + c0) / d + off` or `(v + c0) / d + off < hi`, and affine `c < a*v + b` / `a*v + b < hi`
      if ty.isAppOfArity ``LT.lt 4 then
        let a := ty.appFn!.appArg!
        let b := ty.appArg!
        if let some c := parseConst? a then
          if let some (fv, d, c0, off) := parseVarDivPlusLit? b then
            let lo := d * (c + 1 - off) - c0
            lower := recordLower lower fv lo
            if lo >= 1 then pos := pos.insert fv
          else if let some (some fv, coeff, off) := parseAffine? b then
            if coeff > 0 then
              let lo := (c - off + coeff) / coeff
              lower := recordLower lower fv lo
              if lo >= 1 then pos := pos.insert fv
        if let some hi := parseConst? b then
          if let some (fv, d, c0, off) := parseVarDivPlusLit? a then
            upper := recordUpper upper fv (d * (hi - off) - c0)
          else if let some (some fv, coeff, off) := parseAffine? a then
            if coeff > 0 then
              upper := recordUpper upper fv ((hi - 1 - off) / coeff + 1)
      -- `(v + c0) / d + off = k` (`d ≥ 2`) → exact finite interval `[d*(k - off) - c0, d*(k - off + 1) - c0)`
      if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Int then
        let a := ty.appFn!.appArg!
        let b := ty.appArg!
        if let some (fv, d, c0, off) := parseVarDivPlusLit? a then
          if let some k := parseConst? b then
            if d >= 2 then
              let lo := d * (k - off) - c0
              lower := recordLower lower fv lo
              if lo >= 1 then pos := pos.insert fv
              upper := recordUpper upper fv (d * (k - off + 1) - c0)
        else if let some (fv, d, c0, off) := parseVarDivPlusLit? b then
          if let some k := parseConst? a then
            if d >= 2 then
              let lo := d * (k - off) - c0
              lower := recordLower lower fv lo
              if lo >= 1 then pos := pos.insert fv
              upper := recordUpper upper fv (d * (k - off + 1) - c0)
    -- Prefer smallest finite bounded `lo ≤ v < hi` (`1 ≤ hi - lo ≤ 32`);
    -- tie-break equal spans deterministically by highest occurrence count in local constraints/defs
    -- so variables that collapse the most `Int` defs are split first.
    let mut refCnt : Std.HashMap FVarId Nat := {}
    for d in ← getLCtx do
      if d.isImplementationDetail || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
      let ty ← instantiateMVars d.type
      for fv in collectExprFVars ty do
        refCnt := refCnt.insert fv (refCnt.getD fv 0 + 1)
    let mut best : Option (FVarId × Int × Int × Nat) := none
    for d in ← getLCtx do
      if d.isImplementationDetail || !d.type.isConstOf ``Int then continue
      let fv := d.fvarId
      if alreadySplit.contains fv then continue
      if let some hi := upper.get? fv then
        if let some lo := lower.get? fv then
          let span := hi - lo
          if span >= 1 && span <= 32 then
            let rc := refCnt.getD fv 0
            match best with
            | some (_, bLo, bHi, bRc) =>
              if span < bHi - bLo || (span == bHi - bLo && rc > bRc) then
                best := some (fv, lo, hi, rc)
            | none => best := some (fv, lo, hi, rc)
    if let some (fv, lo, hi, _) := best then return some (fv, lo, hi)
    -- Fallback: split `v = 0 ∨ 1 ≤ v` for a nonneg `v` not yet known `≥ 1`
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if lower.get? d.fvarId == some 0 && !pos.contains d.fvarId && !alreadySplit.contains d.fvarId then
        return some (d.fvarId, 0, 0)
    return none

private partial def collectAndProofs (e : Expr) (h : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  if e.isAppOfArity ``And 2 then
    let l := e.appFn!.appArg!
    let r := e.appArg!
    let acc := collectAndProofs l (mkApp3 (mkConst ``And.left) l r h) acc
    collectAndProofs r (mkApp3 (mkConst ``And.right) l r h) acc
  else
    acc.push (e, h)

/-- Recursively collect `(¬ d, proof of ¬ d)` from `h : ¬ e` in one flat pass, skipping
dead `Bool` atoms `x = true` whose variable appears in no other `Prop` hypothesis (`refCount ≤ 1`). -/
private partial def collectNotOrProofs (e : Expr) (h : Expr) (wrap : Expr → Expr)
    (refCount : Std.HashMap FVarId Nat) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  if e.isAppOfArity ``Or 2 then
    let l := e.appFn!.appArg!
    let r := e.appArg!
    let acc := collectNotOrProofs l h (fun x => wrap (mkApp3 (mkConst ``Or.inl) l r x)) refCount acc
    collectNotOrProofs r h (fun x => wrap (mkApp3 (mkConst ``Or.inr) l r x)) refCount acc
  else
    let isDeadBool : Bool :=
      if isBoolTrueEq e then
        match e.appFn!.appArg!.fvarId? with
        | some fv => refCount.getD fv 0 <= 1
        | none => false
      else false
    if isDeadBool then acc
    else
      let pf := Expr.lam `h e (mkApp h (wrap (mkBVar 0))) .default
      acc.push (mkApp (mkConst ``Not) e, pf)

private partial def dlfDagCore (splitBudget : Nat) (tag : String) (alreadySplit : Std.HashSet FVarId) : TacticM Unit := do
  if tag == "" then
    let g0 ← getMainGoal
    let iteDivModHyps0 : Array Ident ← g0.withContext do
      let mut out : Array Ident := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || d.userName.hasMacroScopes then continue
        let ty ← instantiateMVars d.type
        if (ty.find? (fun e => e.isConstOf ``ite)).isSome &&
           (ty.find? (fun e => e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6)).isSome then
          out := out.push (mkIdent d.userName)
      return out
    if !iteDivModHyps0.isEmpty then
      try evalTactic (← `(tactic|
        simp (config := { decide := false }) (discharger := decide) only
          [ite_add_emod_of_dvd, sub_emod_ediv_mul_emod] at $[$iteDivModHyps0:ident]*)) catch _ => pure ()
  let mut freshIdx : Nat := 0
  let mkName (pfx : String) (idx : Nat) : Name :=
    Name.mkSimple s!"_{pfx}{tag}_{idx}"
  let mut triedOmega : Std.HashSet Expr := {}
  let mut relaxedMax : Std.HashSet FVarId := {}
  let mut stateVer : Nat := 1
  let mut lastOmegaVer : Nat := 0
  for _ in [:200] do
    if (← getUnsolvedGoals).isEmpty then return
    let g ← getMainGoal
    -- Phase 1: Batched syntactic $O(N)$ DAG unit propagation (zero `break`-per-hyp overhead!)
    let (posMap, negMap, refCount) ← g.withContext do
      let mut pm : Std.HashMap Expr Expr := {}
      let mut nm : Std.HashMap Expr Expr := {}
      let mut rc : Std.HashMap FVarId Nat := {}
      for d in ← getLCtx do
        if d.isImplementationDetail || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
        let ty ← instantiateMVars d.type
        if !(← isProp ty) then continue
        pm := pm.insert ty (mkFVar d.fvarId)
        if let some inner := isNotOf ty then
          nm := nm.insert inner (mkFVar d.fvarId)
        for fv in collectExprFVars ty do
          rc := rc.insert fv (rc.getD fv 0 + 1)
      return (pm, nm, rc)

    let lookup (e : Expr) : Option Expr :=
      if e.isConstOf ``True then some (mkConst ``True.intro)
      else if e.isAppOfArity ``Eq 3 && e.appFn!.appArg! == e.appArg! then
        some (mkApp2 (mkConst ``Eq.refl e.getAppFn.constLevels!) e.appFn!.appFn!.appArg! e.appArg!)
      else posMap.get? e
    let negLookup (e : Expr) : Option Expr :=
      if e.isConstOf ``False then some (Expr.lam `hf e (mkBVar 0) .default)
      else if e.isAppOfArity ``Eq 3 && e.appFn!.appArg!.isConstOf ``Bool.false && e.appArg!.isConstOf ``Bool.true then
        some (mkConst ``Bool.false_ne_true)
      else negMap.get? e

    -- Direct contradiction check: `False` in context, or `P` and `¬ P` both present
    if let some hFalse := posMap.get? (mkConst ``False) then
      g.assign hFalse
      replaceMainGoal []
      return
    for (p, hp) in posMap.toList do
      if let some hn := negMap.get? p then
        g.assign (mkApp hn hp)
        replaceMainGoal []
        return

    let lctx ← g.withContext getLCtx
    let mut gCur := g
    let mut toClear : Array FVarId := #[]
    let mut synProgress := false
    for decl in lctx do
      if decl.isImplementationDetail || decl.type.isConstOf ``Bool || decl.type.isConstOf ``Int then continue
      let ty ← gCur.withContext <| instantiateMVars decl.type
      -- 1. Unpack nested `A ∧ B ∧ ...` in one flat pass
      if ty.isAppOfArity ``And 2 then
        let items := collectAndProofs ty (mkFVar decl.fvarId) #[]
        for (cTy, cPf) in items do
          let n1 := mkName "dg" freshIdx
          freshIdx := freshIdx + 1
          gCur ← gCur.withContext do
            let g1 ← gCur.assert n1 cTy cPf
            let (_, g1) ← g1.intro n1
            return g1
        toClear := toClear.push decl.fvarId
        synProgress := true
        continue
      -- 2. Unpack nested `¬ (A ∨ B ∨ ...)` in one flat pass (skipping dead Bool disjuncts),
      --    `¬ ¬ A`, and unit-peel `¬ (A ∧ B)`
      if let some inner := isNotOf ty then
        if inner.isAppOfArity ``Or 2 then
          let items := collectNotOrProofs inner (mkFVar decl.fvarId) id refCount #[]
          for (dTy, dPf) in items do
            let n1 := mkName "dn" freshIdx
            freshIdx := freshIdx + 1
            gCur ← gCur.withContext do
              let g1 ← gCur.assert n1 dTy dPf
              let (_, g1) ← g1.intro n1
              return g1
          toClear := toClear.push decl.fvarId
          synProgress := true
          continue
        if let some inner2 := isNotOf inner then
          let n1 := mkName "dnn" freshIdx
          freshIdx := freshIdx + 1
          gCur ← gCur.withContext do
            let pf := mkApp2 (mkConst ``Classical.byContradiction) inner2 (mkFVar decl.fvarId)
            let g1 ← gCur.assert n1 inner2 pf
            let (_, g1) ← g1.intro n1
            return g1
          toClear := toClear.push decl.fvarId
          synProgress := true
          continue
        if inner.isAppOfArity ``And 2 then
          if let some pfAll := buildAndProof inner lookup then
            gCur.assign (mkApp (mkFVar decl.fvarId) pfAll)
            replaceMainGoal []
            return
          if let some (rem, pfRem) := peelNotAnd inner (mkFVar decl.fvarId) lookup then
            if rem != inner then
              let n1 := mkName "dna" freshIdx
              freshIdx := freshIdx + 1
              gCur ← gCur.withContext do
                let g1 ← gCur.assert n1 (mkApp (mkConst ``Not) rem) pfRem
                let (_, g1) ← g1.intro n1
                return g1
              toClear := toClear.push decl.fvarId
              synProgress := true
              continue
      -- 3. Unit-peel `A ∨ B`
      if ty.isAppOfArity ``Or 2 then
        if let some pfNone := buildNotOrProof ty negLookup then
          gCur.assign (mkApp pfNone (mkFVar decl.fvarId))
          replaceMainGoal []
          return
        if let some (rem, pfRem) := peelOr ty (mkFVar decl.fvarId) negLookup then
          if rem != ty then
            let n1 := mkName "dor" freshIdx
            freshIdx := freshIdx + 1
            gCur ← gCur.withContext do
              let g1 ← gCur.assert n1 rem pfRem
              let (_, g1) ← g1.intro n1
              return g1
            toClear := toClear.push decl.fvarId
            synProgress := true
            continue
      -- 4. Tseitin `↔` propagation (both forward and backward!)
      if ty.isAppOfArity ``Iff 2 then
        let lhs := ty.appFn!.appArg!
        let rhs := ty.appArg!
        let e := mkFVar decl.fvarId
        if let some hl := posMap.get? lhs then
          let n1 := mkName "dif" freshIdx
          freshIdx := freshIdx + 1
          gCur ← gCur.withContext do
            let pf := mkApp (mkApp3 (mkConst ``Iff.mp) lhs rhs e) hl
            let g1 ← gCur.assert n1 rhs pf
            let (_, g1) ← g1.intro n1
            return g1
          toClear := toClear.push decl.fvarId
          synProgress := true
          continue
        if let some hnl := negMap.get? lhs then
          let n1 := mkName "din" freshIdx
          freshIdx := freshIdx + 1
          gCur ← gCur.withContext do
            let pf := Expr.lam `hr rhs (mkApp hnl (mkApp (mkApp3 (mkConst ``Iff.mpr) lhs rhs e) (mkBVar 0))) .default
            let g1 ← gCur.assert n1 (mkApp (mkConst ``Not) rhs) pf
            let (_, g1) ← g1.intro n1
            return g1
          toClear := toClear.push decl.fvarId
          synProgress := true
          continue
        let pr? : Option Expr :=
          if rhs.isConstOf ``True then some (mkConst ``True.intro)
          else if rhs.isAppOfArity ``Eq 3 && rhs.appFn!.appArg! == rhs.appArg! then
            some (mkApp2 (mkConst ``Eq.refl rhs.getAppFn.constLevels!) rhs.appFn!.appFn!.appArg! rhs.appArg!)
          else if rhs.isAppOfArity ``And 2 then buildAndProof rhs lookup
          else if rhs.isAppOfArity ``Or 2 then buildOrProof rhs lookup
          else lookup rhs
        if let some pr := pr? then
          let n1 := mkName "dib" freshIdx
          freshIdx := freshIdx + 1
          gCur ← gCur.withContext do
            let pf := mkApp (mkApp3 (mkConst ``Iff.mpr) lhs rhs e) pr
            let g1 ← gCur.assert n1 lhs pf
            let (_, g1) ← g1.intro n1
            return g1
          toClear := toClear.push decl.fvarId
          synProgress := true
          continue
        let pnr? : Option Expr :=
          if rhs.isConstOf ``False then some (Expr.lam `hf rhs (mkBVar 0) .default)
          else if rhs.isAppOfArity ``And 2 then buildNotAndOfNotElem rhs negLookup
          else if rhs.isAppOfArity ``Or 2 then buildNotOrProof rhs negLookup
          else match isNotOf rhs with
            | some inner =>
              match posMap.get? inner with
              | some hp => some (Expr.lam `hn rhs (mkApp (mkBVar 0) hp) .default)
              | none => negLookup rhs
            | none => negLookup rhs
        if let some pnr := pnr? then
          let n1 := mkName "dir" freshIdx
          freshIdx := freshIdx + 1
          gCur ← gCur.withContext do
            let pf := Expr.lam `hl lhs (mkApp pnr (mkApp (mkApp3 (mkConst ``Iff.mp) lhs rhs e) (mkBVar 0))) .default
            let g1 ← gCur.assert n1 (mkApp (mkConst ``Not) lhs) pf
            let (_, g1) ← g1.intro n1
            return g1
          toClear := toClear.push decl.fvarId
          synProgress := true
          continue
    if synProgress then
      let gCleared ← gCur.tryClearMany toClear
      replaceMainGoal [gCleared]
      stateVer := stateVer + 1
      continue

    -- Phase 2: Rewrite known `b = true` and `¬ (b = true)` inside `if (b = true)` in remaining hyps (incl. Iff RHSs)
    let (bsArgs, stArgs) ← g.withContext do
      let mut bs : Array (TSyntax `term) := #[]
      let mut kb : Std.HashSet FVarId := {}
      for d in ← getLCtx do
        if d.isImplementationDetail || d.userName.hasMacroScopes || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
        let ty ← instantiateMVars d.type
        if isBoolTrueEq ty then
          if let some fv := ty.appFn!.appArg!.fvarId? then
            kb := kb.insert fv
            bs := bs.push (mkIdent d.userName)
        else if let some inner := isNotOf ty then
          if isBoolTrueEq inner then
            if let some fv := inner.appFn!.appArg!.fvarId? then
              kb := kb.insert fv
              bs := bs.push (← `(term| eq_false $(mkIdent d.userName)))
      let mut st : Array Ident := #[]
      if !kb.isEmpty then
        for d in ← getLCtx do
          if d.isImplementationDetail || d.userName.hasMacroScopes then continue
          let ty ← instantiateMVars d.type
          if isBoolTrueEq ty then continue
          if let some inner := isNotOf ty then
            if isBoolTrueEq inner then continue
          let scanExpr := if ty.isAppOfArity ``Iff 2 then ty.appArg! else ty
          if scanExpr.find? (fun e => e.isConstOf ``ite) |>.isSome then
            if scanExpr.find? (fun e => match e.fvarId? with | some fv => kb.contains fv | none => false) |>.isSome then
              st := st.push (mkIdent d.userName)
      return (bs, st)
    if !stArgs.isEmpty && !bsArgs.isEmpty then
      let saved ← saveState
      try
        evalTactic (← `(tactic|
          simp (config := { decide := false }) only
            [$[$bsArgs:term],*, ite_true, ite_false, eq_self,
             true_and, and_true, false_and, and_false, or_false, false_or,
             not_true_eq_false, not_false_eq_true] at $[$stArgs:ident]*))
        stateVer := stateVer + 1
        continue
      catch _ =>
        restoreState saved

    -- Phase 2b: Ground `Int` constant folding (via built-in `Int.reduce*`, zero `omega`!).
    -- Evaluates any ground `Int` `x = expr` def and ground `Iff` RHS / constraint, and substitutes
    -- `x = lit` so downstream defs become ground too. Never substitutes `Bool` vars.
    let (groundDefHyps, groundDefVars, groundOtherTargets) ← g.withContext do
      let mut gdHyps : Array Ident := #[]
      let mut gdVars : Array Ident := #[]
      let mut goTgt : Array Ident := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || d.userName.hasMacroScopes || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Int then
          let lhs := ty.appFn!.appArg!
          let rhs := ty.appArg!
          if let some lv := lhs.fvarId? then
            if (collectExprFVars rhs).isEmpty then
              -- If already a bare Int literal, just mark var for `subst`; otherwise fold rhs first
              if parseIntLit? rhs |>.isSome then
                gdVars := gdVars.push (mkIdent (← lv.getUserName))
              else
                gdHyps := gdHyps.push (mkIdent d.userName)
                gdVars := gdVars.push (mkIdent (← lv.getUserName))
        else if ty.isAppOfArity ``Iff 2 then
          let rhs := ty.appArg!
          if !rhs.isConstOf ``True && !rhs.isConstOf ``False &&
             !rhs.isAppOfArity ``And 2 && !rhs.isAppOfArity ``Or 2 &&
             (collectExprFVars rhs).isEmpty then
            goTgt := goTgt.push (mkIdent d.userName)
        else if (← isProp ty) && !isBoolTrueEq ty then
          if let some inner := isNotOf ty then
            if !isBoolTrueEq inner && (collectExprFVars inner).isEmpty &&
               !inner.isConstOf ``True && !inner.isConstOf ``False then
              goTgt := goTgt.push (mkIdent d.userName)
          else if (collectExprFVars ty).isEmpty &&
                  !ty.isConstOf ``True && !ty.isConstOf ``False then
            goTgt := goTgt.push (mkIdent d.userName)
      return (gdHyps, gdVars, goTgt)
    if !groundDefHyps.isEmpty || !groundOtherTargets.isEmpty then
      let allFold := groundDefHyps ++ groundOtherTargets
      let savedF ← saveState
      try
        evalTactic (← `(tactic|
          simp (config := { decide := false }) only
            [Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceNeg,
             Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq,
             ite_true, ite_false, eq_self, not_true_eq_false, not_false_eq_true] at $[$allFold:ident]*))
        for gv in groundDefVars do
          try evalTactic (← `(tactic| subst $gv:ident)) catch _ => pure ()
        stateVer := stateVer + 1
        continue
      catch _ =>
        restoreState savedF
    if !groundDefVars.isEmpty then
      let mut didSubst := false
      for gv in groundDefVars do
        try
          evalTactic (← `(tactic| subst $gv:ident))
          didSubst := true
        catch _ => pure ()
      if didSubst then
        stateVer := stateVer + 1
        continue

    -- Phase 2c: Topological 1-variable affine-div collapse (`x = rhs` where `rhs` has no `ite`
    -- and evaluates to exact `a * v + c` via `d ∣ a` divisibility on `HDiv`/`HMod`).
    -- Eliminates chained parity/mod-2 definitions (`x_55..x_75`) in O(N) instead of O(2^N).
    let affineCand? : Option (Ident × Ident × TSyntax `term) ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail || d.userName.hasMacroScopes || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Int then
          let lhs := ty.appFn!.appArg!
          let rhs := ty.appArg!
          if let some lv := lhs.fvarId? then
            let rvs := collectExprFVars rhs
            if !rvs.contains lv && (rhs.find? (fun e => e.isConstOf ``ite || e.isConstOf ``Bool.true)).isNone then
              if let some (v?, a, c) := parseAffine? rhs then
                -- Skip bare `lv = v` unless it reduces div/mod or combines multiple ops;
                -- actually substituting any `lv = a * v + c` strictly removes `lv` from the context!
                let rhsHasOp := (rhs.find? (fun e =>
                  e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6 ||
                  e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 ||
                  e.isAppOfArity ``HMul.hMul 6)).isSome
                if rhsHasOp || v?.isNone then
                  let affTerm ← mkAffineTerm v? a c
                  return some (mkIdent d.userName, mkIdent (← lv.getUserName), affTerm)
      return none
    if let some (hDefId, lvId, affTerm) := affineCand? then
      let hSimpId := mkIdent (mkName "aff" freshIdx)
      freshIdx := freshIdx + 1
      let savedA ← saveState
      try
        evalTactic (← `(tactic| have $hSimpId:ident : $lvId:ident = $affTerm := by clear * - $hDefId:ident; omega))
        evalTactic (← `(tactic| clear $hDefId:ident))
        evalTactic (← `(tactic| subst $lvId:ident))
        stateVer := stateVer + 1
        continue
      catch _ =>
        restoreState savedA

    -- Phase 2d: Pure order-theory `max` (`if a ≤ b then b else a`) lower-bound relaxation.
    -- Projects `c = max a b` → `a ≤ c, b ≤ c` and `¬(c ≤ max a b)` → `a < c, b < c` in O(1)
    -- without case-splitting `ite`s, enabling Phase 3 (`dropIteDefs := true`) to close deep `max` chains in O(N).
    let (maxBounds, maxDone) ← g.withContext do
      let mut out : Array (Expr × Expr) := #[]
      let mut done : Array FVarId := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || relaxedMax.contains d.fvarId ||
           d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Int then
          let lhs := ty.appFn!.appArg!
          let rhs := ty.appArg!
          if let some (a, b, inst) := matchIntMaxIte? rhs then
            let pfL := mkAppN (mkConst ``ite_max_le_left) #[a, b, lhs, inst, mkFVar d.fvarId]
            let pfR := mkAppN (mkConst ``ite_max_le_right) #[a, b, lhs, inst, mkFVar d.fvarId]
            out := collectMaxLeBounds a lhs pfL out
            out := collectMaxLeBounds b lhs pfR out
            done := done.push d.fvarId
        else if let some inner := isNotOf ty then
          if inner.isAppOfArity ``LE.le 4 && inner.getAppArgs[0]!.isConstOf ``Int then
            let leArgs := inner.getAppArgs
            let lhs := leArgs[2]!
            let rhs := leArgs[3]!
            if let some (a, b, inst) := matchIntMaxIte? rhs then
              let pfL := mkAppN (mkConst ``not_le_ite_max_left) #[a, b, lhs, inst, mkFVar d.fvarId]
              let pfR := mkAppN (mkConst ``not_le_ite_max_right) #[a, b, lhs, inst, mkFVar d.fvarId]
              out := collectMaxLtBounds a lhs pfL out
              out := collectMaxLtBounds b lhs pfR out
              done := done.push d.fvarId
          else if inner.isAppOfArity ``LT.lt 4 && inner.getAppArgs[0]!.isConstOf ``Int then
            let ltArgs := inner.getAppArgs
            let lhs := ltArgs[2]!
            let rhs := ltArgs[3]!
            if let some (a, b, inst) := matchIntMaxIte? rhs then
              let pfL := mkAppN (mkConst ``not_lt_ite_max_left) #[a, b, lhs, inst, mkFVar d.fvarId]
              let pfR := mkAppN (mkConst ``not_lt_ite_max_right) #[a, b, lhs, inst, mkFVar d.fvarId]
              out := collectMaxLeBounds a lhs pfL out
              out := collectMaxLeBounds b lhs pfR out
              done := done.push d.fvarId
      return (out, done)
    if !maxDone.isEmpty then
      for fv in maxDone do
        relaxedMax := relaxedMax.insert fv
      if !maxBounds.isEmpty then
        let mut gCurMax := g
        for (bTy, bPf) in maxBounds do
          if !posMap.contains bTy then
            let n1 := mkName "dmx" freshIdx
            freshIdx := freshIdx + 1
            gCurMax ← gCurMax.withContext do
              let g1 ← gCurMax.assert n1 bTy bPf
              let (_, g1) ← g1.intro n1
              return g1
        replaceMainGoal [gCurMax]
        stateVer := stateVer + 1
        continue

    -- Phase 3: Try closing directly with `omega` on the cone-of-influence LIA slice (ite-free first)
    if stateVer != lastOmegaVer then
      let saved0 ← saveState
      try
        let gClean ← sliceForOmega g none (dropIteDefs := true)
        replaceMainGoal [gClean]
        evalTactic (← `(tactic| omega))
        return
      catch _ =>
        restoreState saved0

    -- Early small finite-domain Int split: when the context still has `div`/`mod`/`ite` definitions
    -- and an unsplit finite-domain `Int` variable `lo ≤ v < hi` (`1 ≤ hi - lo ≤ 16`), jump straight
    -- to Phase 5 finite splitting BEFORE running symbolic `omega` in Phase 2e/Phase 4 so modulo/div
    -- definitions fold as ground integer literals instead of generating large `omega` mod proof terms.
    if splitBudget > 0 then
      let hasComplexDefs ← g.withContext do
        let mut c : Nat := 0
        for d in ← getLCtx do
          if d.isImplementationDetail || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``Iff 2 then continue
          if (ty.find? (fun e => e.isConstOf ``ite || e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6)).isSome then
            c := c + 1
            if c >= 2 then return true
        return false
      if hasComplexDefs then
        if let some (_, lo, hi) ← findFiniteSplit? g alreadySplit then
          if hi - lo >= 1 && hi - lo <= 16 then
            break

    -- Phase 2e: Collapse decidable-guard `ite` in `Int` defs `x = if c then t else e`
    -- (eliminates redundant unsigned-wrap `if e < 0 then e + 2^32 else e` once `0 ≤ e` is known).
    let mut iteCollapseProgress := false
    let mut gCurIte := g
    let mut clearIte : Array FVarId := #[]
    let lctxIte ← g.withContext getLCtx
    for decl in lctxIte do
      if decl.isImplementationDetail || decl.type.isConstOf ``Bool || decl.type.isConstOf ``Int then continue
      let ty ← gCurIte.withContext <| instantiateMVars decl.type
      if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Int then
        let lhs := ty.appFn!.appArg!
        let rhs := ty.appArg!
        if rhs.isAppOfArity ``ite 5 then
          let args := rhs.getAppArgs
          let cond := args[1]!
          let inst := args[2]!
          let tBr := args[3]!
          let eBr := args[4]!
          if !triedOmega.contains cond &&
             (cond.find? (fun e => e.isConstOf ``Bool.true || e.isConstOf ``ite)).isNone then
            triedOmega := triedOmega.insert cond
            let savedI ← saveState
            let mut res? : Option (Bool × Expr) := none
            try
              let gCopy ← gCurIte.withContext <| mkFreshExprMVar (mkConst ``False)
              let gSub ← sliceForOmega gCopy.mvarId! (some cond) (dropIteDefs := true)
              let mvar ← gSub.withContext <| mkFreshExprMVar cond
              let (rem, _) ← runTactic mvar.mvarId! (← `(tactic| omega))
              if rem.isEmpty then
                res? := some (true, ← gSub.withContext <| instantiateMVars mvar)
            catch _ => pure ()
            if res?.isNone then
              restoreState savedI
              let savedI2 ← saveState
              try
                let gCopy2 ← gCurIte.withContext <| mkFreshExprMVar (mkConst ``False)
                let gSub2 ← sliceForOmega gCopy2.mvarId! (some cond) (dropIteDefs := true)
                let mvar ← gSub2.withContext <| mkFreshExprMVar (mkApp (mkConst ``Not) cond)
                let (rem, _) ← runTactic mvar.mvarId! (← `(tactic| omega))
                if rem.isEmpty then
                  res? := some (false, ← gSub2.withContext <| instantiateMVars mvar)
              catch _ => pure ()
              if res?.isNone then
                restoreState savedI2
            if let some (isPos, pfCond) := res? then
              let n1 := mkName "dite" freshIdx
              freshIdx := freshIdx + 1
              let newTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Int) lhs (if isPos then tBr else eBr)
              let lemmaNm := if isPos then ``eq_ite_true else ``eq_ite_false
              let pf := mkAppN (mkConst lemmaNm) #[lhs, tBr, eBr, cond, inst, mkFVar decl.fvarId, pfCond]
              gCurIte ← gCurIte.withContext do
                let g1 ← gCurIte.assert n1 newTy pf
                let (_, g1) ← g1.intro n1
                return g1
              clearIte := clearIte.push decl.fvarId
              iteCollapseProgress := true
              if clearIte.size >= 8 then break
    if iteCollapseProgress then
      let gClearedIte ← gCurIte.tryClearMany clearIte
      replaceMainGoal [gClearedIte]
      stateVer := stateVer + 1
      continue

    -- Phase 4: Decide leaf `Iff` RHSs via `omega` in declaration (topological) order (batched per sweep!)
    let mut omegaProgress := false
    let lctx2 ← g.withContext getLCtx
    for pass in [:2] do
      if pass == 1 then
        if stateVer == lastOmegaVer then break
        triedOmega := {}
        lastOmegaVer := stateVer
      let mut gCur4 := g
      let mut clear4 : Array FVarId := #[]
      for decl in lctx2 do
        if decl.isImplementationDetail || decl.type.isConstOf ``Bool || decl.type.isConstOf ``Int then continue
        let ty ← gCur4.withContext <| instantiateMVars decl.type
        if ty.isAppOfArity ``Iff 2 then
          let lhs := ty.appFn!.appArg!
          let rhs := ty.appArg!
          if rhs.isAppOfArity ``And 2 || rhs.isAppOfArity ``Or 2 then continue
          if triedOmega.contains rhs then continue
          -- Allow pure-LIA RHSs or RHSs with at most 3 distinct `ite` conditions and no `HMod`
          -- (e.g., `max a b` or repeated `(if 0 ≤ x then x else 0)` terms), which bounds `omega`
          -- case-splitting to ≤ 2^3 = 8 branches without exploding on irrelevant inner `Bool` guards.
          let rec collectIteConds (e : Expr) (acc : Array Expr × Nat) : Array Expr × Nat :=
            if acc.1.size > 3 then acc
            else match e with
              | .app (.app (.app (.app (.app (.const ``ite _) _) c) _) t) f =>
                let acc' := (if acc.1.contains c then acc.1 else acc.1.push c, acc.2 + 1)
                collectIteConds f (collectIteConds t (collectIteConds c acc'))
              | .app f a => collectIteConds a (collectIteConds f acc)
              | _ => acc
          let (conds, totalItes) := collectIteConds rhs (#[], 0)
          let nIte := conds.size
          if nIte > 3 then continue
          if (rhs.find? (fun e => e.isConstOf ``Bool.true)).isSome then continue
          if nIte > 0 && (rhs.find? (fun e => e.isAppOfArity ``HMod.hMod 6)).isSome then continue
          if nIte > 0 && conds.any (fun c => (c.find? (fun e => e.isConstOf ``ite)).isSome) then continue
          let isSingleMax := nIte == 1 && totalItes == 1 && isSimpleMaxZeroIte rhs
          let isRepeatedIte := nIte > 0 && totalItes >= 8
          if nIte > 0 && !isSingleMax && !isRepeatedIte then continue
          let saved ← saveState
          let mut solved : Option (Bool × Expr) := none
          triedOmega := triedOmega.insert rhs
          if nIte == 0 || isSingleMax then
            try
              let gCopy ← gCur4.withContext <| mkFreshExprMVar (mkConst ``False)
              let gSub ← sliceForOmega gCopy.mvarId! (some rhs) (dropIteDefs := true)
              let mvar ← gSub.withContext <| mkFreshExprMVar rhs
              let (rem, _) ← runTactic mvar.mvarId! (← `(tactic| omega))
              if rem.isEmpty then
                solved := some (true, ← gSub.withContext <| instantiateMVars mvar)
            catch _ => pure ()
            if solved.isNone then
              restoreState saved
              let saved2 ← saveState
              try
                let gCopy2 ← gCur4.withContext <| mkFreshExprMVar (mkConst ``False)
                let gSub2 ← sliceForOmega gCopy2.mvarId! (some rhs) (dropIteDefs := true)
                let notRhs := mkApp (mkConst ``Not) rhs
                let mvar ← gSub2.withContext <| mkFreshExprMVar notRhs
                let (rem, _) ← runTactic mvar.mvarId! (← `(tactic| omega))
                if rem.isEmpty then
                  solved := some (false, ← gSub2.withContext <| instantiateMVars mvar)
              catch _ => pure ()
              if solved.isNone then
                restoreState saved2
          else
            -- Repeated `ite`s (`totalItes ≥ 8`, `1 ≤ nIte ≤ 3`): decide each distinct condition
            -- once on `gSub`, collapse all syntactic copies via `simp only`, then run `omega`.
            try
              let gCopy ← gCur4.withContext <| mkFreshExprMVar (mkConst ``False)
              let gSub ← sliceForOmega gCopy.mvarId! (some rhs) (dropIteDefs := true)
              let mut decs : Array (Expr × Expr) := #[]
              let mut allDec := true
              for c in conds do
                let mut dec? : Option (Expr × Expr) := none
                let sC ← saveState
                try
                  let mvC ← gSub.withContext <| mkFreshExprMVar c
                  let (remC, _) ← runTactic mvC.mvarId! (← `(tactic| omega))
                  if remC.isEmpty then
                    dec? := some (c, ← gSub.withContext <| instantiateMVars mvC)
                  else
                    restoreState sC
                catch _ => restoreState sC
                if dec?.isNone then
                  let sN ← saveState
                  try
                    let notC := mkApp (mkConst ``Not) c
                    let mvN ← gSub.withContext <| mkFreshExprMVar notC
                    let (remN, _) ← runTactic mvN.mvarId! (← `(tactic| omega))
                    if remN.isEmpty then
                      dec? := some (notC, ← gSub.withContext <| instantiateMVars mvN)
                    else
                      restoreState sN
                  catch _ => restoreState sN
                if let some d := dec? then
                  decs := decs.push d
                else
                  allDec := false
                  break
              if allDec then
                let tryCollapsed (goalTy : Expr) : TacticM (Option Expr) := do
                  let sG ← saveState
                  try
                    let mvar ← gSub.withContext <| mkFreshExprMVar goalTy
                    let mut gM := mvar.mvarId!
                    let mut decIds : Array (TSyntax `ident) := #[]
                    let mut dIdx : Nat := 0
                    for (dTy, dPf) in decs do
                      let nm := Name.mkSimple s!"_p4dc_{dIdx}"
                      dIdx := dIdx + 1
                      let gA ← gM.assert nm dTy dPf
                      let (fv, gI) ← gA.intro nm
                      gM := gI
                      decIds := decIds.push (mkIdent (← gM.withContext do fv.getUserName))
                    let (rem, _) ← runTactic gM (← `(tactic| ((try simp only [$[$decIds:ident],*, ite_true, ite_false]); first | done | omega)))
                    if rem.isEmpty then
                      return some (← gSub.withContext <| instantiateMVars mvar)
                    restoreState sG; return none
                  catch _ => restoreState sG; return none
                if let some pf ← tryCollapsed rhs then
                  solved := some (true, pf)
                else if let some pf ← tryCollapsed (mkApp (mkConst ``Not) rhs) then
                  solved := some (false, pf)
            catch _ => pure ()
            if solved.isNone then
              restoreState saved
          if let some (isPos, pfRhs) := solved then
            let e := mkFVar decl.fvarId
            let n1 := mkName "dom" freshIdx
            let n2 := mkName "domr" freshIdx
            freshIdx := freshIdx + 1
            gCur4 ← gCur4.withContext do
              if isPos then
                let pfLhs := mkApp (mkApp3 (mkConst ``Iff.mpr) lhs rhs e) pfRhs
                let g1 ← gCur4.assert n1 lhs pfLhs
                let (_, g1) ← g1.intro n1
                let g2 ← g1.assert n2 rhs pfRhs
                let (_, g2) ← g2.intro n2
                return g2
              else
                let pfNotLhs := Expr.lam `hl lhs (mkApp pfRhs (mkApp (mkApp3 (mkConst ``Iff.mp) lhs rhs e) (mkBVar 0))) .default
                let g1 ← gCur4.assert n1 (mkApp (mkConst ``Not) lhs) pfNotLhs
                let (_, g1) ← g1.intro n1
                let g2 ← g1.assert n2 (mkApp (mkConst ``Not) rhs) pfRhs
                let (_, g2) ← g2.intro n2
                return g2
            clear4 := clear4.push decl.fvarId
            omegaProgress := true
            if clear4.size >= 16 then break
      if omegaProgress then
        let gCleared4 ← gCur4.tryClearMany clear4
        replaceMainGoal [gCleared4]
        stateVer := stateVer + 1
        break
    if !omegaProgress then break

  if (← getUnsolvedGoals).isEmpty then return
  -- Count chained div/mod and `ite` definitions; if deep (> 6), or if a finite-bounded variable
  -- `0 ≤ v < hi` can be split immediately to collapse `div`/`mod`/`ite` chains to ground integers,
  -- go directly to Phase 5 DPLL splitting instead of blowing up `omega` on unsplit `ite` DAGs.
  let gLeaf ← getMainGoal
  let (divDefCount, iteDefCount) ← gLeaf.withContext do
    let mut dCnt : Nat := 0
    let mut iCnt : Nat := 0
    for d in ← getLCtx do
      if d.isImplementationDetail || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Iff 2 then continue
      if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Int then
        if (ty.appArg!.find? (fun e => e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6)).isSome then
          dCnt := dCnt + 1
      if (ty.find? (fun e => e.isConstOf ``ite)).isSome then
        iCnt := iCnt + 1
    return (dCnt, iCnt)
  let hasFiniteIntSplit : Bool ←
    if splitBudget == 0 then pure false
    else do
      match ← findFiniteSplit? gLeaf alreadySplit with
      | some (_, lo, hi) => pure (decide (hi - lo >= 1))
      | none => pure false
  if splitBudget == 0 || (divDefCount <= 6 && iteDefCount <= 6 && !(hasFiniteIntSplit && divDefCount + iteDefCount >= 2)) then
    -- Inline pure-LIA leaf `Iff`s `(b = true) ↔ P` into `if (b = true)` inside known non-`Iff`
    -- constraints/defs (1-step leaf substitution, zero DAG blowup, enables `omega` on e.g. parity `ite`s).
    let (leafArgs, leafTargets) ← gLeaf.withContext do
      let mut la : Array (TSyntax `term) := #[]
      let mut lb : Std.HashSet FVarId := {}
      for d in ← getLCtx do
        if d.isImplementationDetail || d.userName.hasMacroScopes then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOfArity ``Iff 2 then
          let lhs := ty.appFn!.appArg!
          let rhs := ty.appArg!
          if isBoolTrueEq lhs && !rhs.isAppOfArity ``And 2 && !rhs.isAppOfArity ``Or 2 &&
             (rhs.find? (fun e => e.isConstOf ``Bool.true || e.isConstOf ``ite)).isNone then
            if let some fv := lhs.appFn!.appArg!.fvarId? then
              lb := lb.insert fv
              la := la.push (mkIdent d.userName)
      let mut lt : Array Ident := #[]
      if !lb.isEmpty then
        for d in ← getLCtx do
          if d.isImplementationDetail || d.userName.hasMacroScopes || d.type.isConstOf ``Bool || d.type.isConstOf ``Int then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``Iff 2 || isBoolTrueEq ty then continue
          if let some inner := isNotOf ty then
            if isBoolTrueEq inner then continue
          if ty.find? (fun e => e.isConstOf ``ite) |>.isSome then
            if ty.find? (fun e => match e.fvarId? with | some fv => lb.contains fv | none => false) |>.isSome then
              lt := lt.push (mkIdent d.userName)
      return (la, lt)
    if !leafArgs.isEmpty && !leafTargets.isEmpty then
      let savedL ← saveState
      try
        evalTactic (← `(tactic|
          simp (config := { decide := false }) only [$[$leafArgs:term],*] at $[$leafTargets:ident]*))
      catch _ =>
        restoreState savedL

    -- Try full `omega` (with `ite` defs) before splitting
    let gEnd0 ← getMainGoal
    let savedEnd ← saveState
    try
      let gCleanAll ← sliceForOmega gEnd0 none (dropIteDefs := false)
      replaceMainGoal [gCleanAll]
      let iteDivModHyps : Array Ident ← gCleanAll.withContext do
        let mut out : Array Ident := #[]
        for d in ← getLCtx do
          if d.isImplementationDetail || d.userName.hasMacroScopes then continue
          let ty ← instantiateMVars d.type
          if (ty.find? (fun e => e.isConstOf ``ite)).isSome &&
             (ty.find? (fun e => e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6)).isSome then
            out := out.push (mkIdent d.userName)
        return out
      if !iteDivModHyps.isEmpty then
        try evalTactic (← `(tactic|
          simp (config := { decide := false }) (discharger := decide) only
            [ite_add_emod_of_dvd, sub_emod_ediv_mul_emod] at $[$iteDivModHyps:ident]*)) catch _ => pure ()
      evalTactic (← `(tactic| omega))
      return
    catch _ =>
      restoreState savedEnd

  let gEnd ← getMainGoal

  -- Phase 5: DPLL(LIA) branching:
  --   (a) Positive `A ∨ B` in context (`cases`)
  --   (b) Finite-domain `0 ≤ v < hi` (`2 ≤ hi ≤ 32`)
  --   (c) Undecided `Bool` `ite`-guard `b` appearing in a known `Int` def (`by_cases b = true`)
  --   (d) Boundary `v = 0` vs `1 ≤ v` for nonneg `v`
  if splitBudget > 0 then
    -- Check small finite-bounded `0 ≤ v < hi` early: when the context has nontrivial
    -- `div`/`ite` definitions (`divDefCount + iteDefCount ≥ 2`) and `2 ≤ hi ≤ 16`,
    -- splitting `v` before multi-way `Or` collapses ground integer defs once instead of `|Or|` times.
    let splitCand? ← findFiniteSplit? gEnd alreadySplit
    let isFiniteInt : Bool := match splitCand? with | some (_, lo, hi) => decide (hi - lo >= 1) | none => false
    let preferFiniteBeforeOr : Bool :=
      match splitCand? with
      | some (_, lo, hi) => decide (hi - lo >= 1 && hi - lo <= 16 && divDefCount + iteDefCount >= 2)
      | none => false

    -- Check whether there is a Priority-1 undecided `Bool` `ite`-guard inside an `Int` def
    -- (`x = ... if b = true ...`): splitting it once before a multi-way `Or` collapses the `Int`
    -- arithmetic once instead of `|Or|` times.
    let intDefGuardBool? : Option FVarId ←
      if isFiniteInt then pure none
      else gEnd.withContext do
        let mut iffBools : Std.HashSet FVarId := {}
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``Iff 2 then
            let lhs := ty.appFn!.appArg!
            if isBoolTrueEq lhs then
              if let some fv := lhs.appFn!.appArg!.fvarId? then
                if !alreadySplit.contains fv then
                  iffBools := iffBools.insert fv
        for d in ← getLCtx do
          if d.isImplementationDetail || relaxedMax.contains d.fvarId then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Int &&
             (ty.find? (fun e => e.isConstOf ``ite)).isSome then
            for fv in collectExprFVars ty do
              if iffBools.contains fv then
                return some fv
        return none

    -- (a) Positive `A ∨ B` in context (flattened into all leaf disjuncts in 1 `splitBudget` step,
    -- unless a small finite Int split or Int-def `ite`-guard collapses `Int` defs first)
    if !preferFiniteBeforeOr && intDefGuardBool?.isNone then
      let orHyp? : Option FVarId ← gEnd.withContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``Or 2 then
            return some d.fvarId
        return none
      if let some orFv := orHyp? then
        let rec flattenOr (curG : MVarId) (fv : FVarId) (k : Nat) : MetaM (List MVarId) := do
          let subs ← curG.cases fv #[{ varNames := [mkName "orl" (freshIdx + k)] }, { varNames := [mkName "orr" (freshIdx + k + 1)] }]
          let mut leaves : List MVarId := []
          let mut stepK := k + 2
          for sub in subs do
            let mut nested? : Option FVarId := none
            for f in sub.fields do
              if let some ffv := f.fvarId? then
                let fty ← sub.mvarId.withContext do instantiateMVars (← ffv.getType)
                if fty.isAppOfArity ``Or 2 then
                  nested? := some ffv
                  break
            match nested? with
            | some nfv =>
              let more ← flattenOr sub.mvarId nfv stepK
              leaves := leaves ++ more
              stepK := stepK + more.length * 2
            | none =>
              leaves := leaves ++ [sub.mvarId]
          return leaves
        let orLeaves ← flattenOr gEnd orFv 0
        let mut remAll : List MVarId := []
        let mut idxOr : Nat := 0
        for leaf in orLeaves do
          setGoals [leaf]
          dlfDagCore (splitBudget - 1) (s!"{tag}_o{idxOr}") alreadySplit
          remAll := remAll ++ (← getUnsolvedGoals)
          idxOr := idxOr + 1
        setGoals remAll
        return

    -- (c) If no small finite Int split, prefer splitting an undecided `Bool` `ite`-guard in a known def/constraint
    let iteBool? : Option FVarId ←
      if isFiniteInt then pure none
      else gEnd.withContext do
        let mut iffBools : Std.HashSet FVarId := {}
        let mut allBools : Std.HashSet FVarId := {}
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ty.isConstOf ``Bool && !alreadySplit.contains d.fvarId then
            allBools := allBools.insert d.fvarId
          if ty.isAppOfArity ``Iff 2 then
            let lhs := ty.appFn!.appArg!
            if isBoolTrueEq lhs then
              if let some fv := lhs.appFn!.appArg!.fvarId? then
                if !alreadySplit.contains fv then
                  iffBools := iffBools.insert fv
        -- Priority 1: undecided `Bool` `ite`-guard in a known non-`Iff`, non-`relaxedMax` constraint/def
        -- (e.g. `1 ≤ if x_13 = true then (x_1 - 1) / 2 else 0` or `(if x_16 = true then ...) = ...`)
        for d in ← getLCtx do
          if d.isImplementationDetail || relaxedMax.contains d.fvarId then continue
          let ty ← instantiateMVars d.type
          if !ty.isAppOfArity ``Iff 2 && (ty.find? (fun e => e.isConstOf ``ite)).isSome then
            for fv in collectExprFVars ty do
              if iffBools.contains fv then
                return some fv
        -- Priority 1b: undecided `iffBools` `ite`-guard in `relaxedMax` defs
        for d in ← getLCtx do
          if d.isImplementationDetail || !relaxedMax.contains d.fvarId then continue
          let ty ← instantiateMVars d.type
          if !ty.isAppOfArity ``Iff 2 && (ty.find? (fun e => e.isConstOf ``ite)).isSome then
            for fv in collectExprFVars ty do
              if iffBools.contains fv then
                return some fv
        -- Priority 2: unconstrained `Bool` `ite`-guards in non-`relaxedMax` `Int` defs (e.g. parity chains)
        for d in ← getLCtx do
          if d.isImplementationDetail || relaxedMax.contains d.fvarId then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``Eq 3 && (ty.find? (fun e => e.isConstOf ``ite)).isSome then
            for fv in collectExprFVars ty do
              if allBools.contains fv then
                return some fv
        -- Priority 3: `Iff` RHSs for undecided `ite`-guard bools
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``Iff 2 then
            let rhs := ty.appArg!
            if (rhs.find? (fun e => e.isConstOf ``ite)).isSome then
              for fv in collectExprFVars rhs do
                if iffBools.contains fv then
                  return some fv
        -- Priority 4: remaining `¬ (A ∧ B)` clauses for undecided `Bool` literals (standard DPLL branch)
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if let some inner := isNotOf ty then
            if inner.isAppOfArity ``And 2 then
              for fv in collectExprFVars inner do
                if iffBools.contains fv then
                  return some fv
        return none

    if let some bfv := iteBool? then
      let bIdent ← gEnd.withContext do return mkIdent (← bfv.getUserName)
      let spId := mkIdent (Name.mkSimple s!"_hb{tag}_0")
      let nextSplit := alreadySplit.insert bfv
      evalTactic (← `(tactic| by_cases $spId:ident : $bIdent = true))
      let gs ← getUnsolvedGoals
      match gs with
      | [gT, gF] =>
        setGoals [gT]
        dlfDagCore (splitBudget - 1) (tag ++ "_bt") nextSplit
        let remT ← getUnsolvedGoals
        setGoals [gF]
        dlfDagCore (splitBudget - 1) (tag ++ "_bf") nextSplit
        let remF ← getUnsolvedGoals
        setGoals (remT ++ remF)
        return
      | _ => pure ()

    if let some (fv, lo, hi) := splitCand? then
      let vIdent ← gEnd.withContext do
        return mkIdent (← fv.getUserName)
      let nextSplit := alreadySplit.insert fv
      let span := hi - lo
      if span >= 1 then
        let spanN := span.toNat
        -- Split `v` into `lo, lo + 1, ..., hi - 1` sequentially via `by_cases`
        for idx in [:spanN] do
          if (← getUnsolvedGoals).isEmpty then return
          let k : Int := lo + (idx : Int)
          let kTerm : TSyntax `term ←
            if k >= 0 then
              let kLit : TSyntax `term := Syntax.mkNumLit (toString k.toNat)
              `(term| ($kLit : Int))
            else
              let kLit : TSyntax `term := Syntax.mkNumLit (toString (-k).toNat)
              `(term| (-($kLit : Int)))
          let spId := mkIdent (Name.mkSimple s!"_hsp{tag}_{idx}")
          let childTag := s!"{tag}_c{idx}"
          if idx + 1 < spanN then
            evalTactic (← `(tactic| by_cases $spId:ident : $vIdent = $kTerm))
            let gs ← getUnsolvedGoals
            match gs with
            | gCase :: gRest =>
              setGoals [gCase]
              try evalTactic (← `(tactic| subst $vIdent)) catch _ => pure ()
              -- Quick parity/ground contradiction check (ite-free slice; keeps `x_221` mod check)
              let gAfterSubst ← getMainGoal
              let savedQ ← saveState
              try
                let gq ← sliceForOmega gAfterSubst none (dropIteDefs := true)
                replaceMainGoal [gq]
                evalTactic (← `(tactic| omega))
              catch _ =>
                restoreState savedQ
                dlfDagCore (splitBudget - 1) childTag nextSplit
              let remCase ← getUnsolvedGoals
              setGoals (gRest ++ remCase)
            | [] => return
          else
            -- Last case: prove `v = hi - 1` by `omega` on clean throwaway slice
            let gLast ← getMainGoal
            let gCopyLast ← gLast.withContext <| mkFreshExprMVar (mkConst ``False)
            let gLastSlice ← sliceForOmega gCopyLast.mvarId! (some (mkFVar fv)) (dropIteDefs := true)
            let eqGoal ← gLast.withContext do
              let rhsLit := toExpr k
              return mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Int) (mkFVar fv) rhsLit
            let mLast ← gLastSlice.withContext <| mkFreshExprMVar eqGoal
            let (remL, _) ← runTactic mLast.mvarId! (← `(tactic| omega))
            if remL.isEmpty then
              let pfLast ← gLastSlice.withContext <| instantiateMVars mLast
              let gAs ← gLast.assert (Name.mkSimple s!"_hsp{tag}_{idx}") eqGoal pfLast
              let (_, gAs) ← gAs.intro (Name.mkSimple s!"_hsp{tag}_{idx}")
              setGoals [gAs]
            else
              evalTactic (← `(tactic| have $spId:ident : $vIdent = $kTerm := by omega))
            try evalTactic (← `(tactic| subst $vIdent)) catch _ => pure ()
            let gAfterSubst ← getMainGoal
            let savedQ ← saveState
            try
              let gq ← sliceForOmega gAfterSubst none (dropIteDefs := true)
              replaceMainGoal [gq]
              evalTactic (← `(tactic| omega))
            catch _ =>
              restoreState savedQ
              dlfDagCore (splitBudget - 1) childTag nextSplit
        return
      else
        -- Split `v = 0` vs `1 ≤ v`
        let spId := mkIdent (Name.mkSimple s!"_hsp{tag}_z")
        let posId := mkIdent (Name.mkSimple s!"_hpos{tag}_p")
        evalTactic (← `(tactic| by_cases $spId:ident : $vIdent = (0 : Int)))
        let gs ← getUnsolvedGoals
        match gs with
        | [gZero, gPos] =>
          setGoals [gZero]
          try evalTactic (← `(tactic| subst $vIdent)) catch _ => pure ()
          dlfDagCore (splitBudget - 1) (tag ++ "_z") nextSplit
          let rem0 ← getUnsolvedGoals
          setGoals [gPos]
          try evalTactic (← `(tactic| have $posId:ident : (1 : Int) ≤ $vIdent := by omega)) catch _ => pure ()
          dlfDagCore (splitBudget - 1) (tag ++ "_p") nextSplit
          let rem1 ← getUnsolvedGoals
          setGoals (rem0 ++ rem1)
          return
        | _ => pure ()

  if !(← getUnsolvedGoals).isEmpty then
    let gRem ← getMainGoal
    let iteDivModHyps : Array Ident ← gRem.withContext do
      let mut out : Array Ident := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || d.userName.hasMacroScopes then continue
        let ty ← instantiateMVars d.type
        if (ty.find? (fun e => e.isConstOf ``ite)).isSome &&
           (ty.find? (fun e => e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6)).isSome then
          out := out.push (mkIdent d.userName)
      return out
    if !iteDivModHyps.isEmpty then
      try evalTactic (← `(tactic|
        simp (config := { decide := false }) (discharger := decide) only
          [ite_add_emod_of_dvd, sub_emod_ediv_mul_emod] at $[$iteDivModHyps:ident]*)) catch _ => pure ()
    let gRem ← getMainGoal
    let lctxSize ← gRem.withContext do return (← getLCtx).size
    if lctxSize <= 40 then
      evalTactic (← `(tactic| first | assumption | omega | grind))
    else
      evalTactic (← `(tactic| first | assumption | omega))

elab "dlf_dag_omega" : tactic => dlfDagCore 6 "" {}

/-- Close a right-associated `Or` goal by injecting hypothesis `h` at 0-based index `idx`
    as an explicit `@Or.inr` / `@Or.inl` kernel term (O(idx), zero metavariables, pointer-shared tails). -/
elab "or_pick " idx:num h:ident : tactic => withMainContext do
  let n := idx.getNat
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  let some decl := lctx.findFromUserName? h.getId
    | throwError "or_pick: unknown hypothesis {h.getId}"
  let mut steps : Array (Expr × Expr) := #[]
  let mut cur := target
  for _ in [:n] do
    if cur.isAppOfArity ``Or 2 then
      let l := cur.appFn!.appArg!
      let r := cur.appArg!
      steps := steps.push (l, r)
      cur := r
    else
      throwError "or_pick: target does not have {n} Or layers"
  let mut acc : Expr :=
    if cur.isAppOfArity ``Or 2 then
      mkApp3 (mkConst ``Or.inl) cur.appFn!.appArg! cur.appArg! (mkFVar decl.fvarId)
    else
      mkFVar decl.fvarId
  for (l, r) in steps.reverse do
    acc := mkApp3 (mkConst ``Or.inr) l r acc
  g.assign acc

end DlfDagOmega

end PtxSem.Symbolic.Reconstruct.DlfDrf
