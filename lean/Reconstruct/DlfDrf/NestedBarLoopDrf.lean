import Reconstruct.DlfDrf.ProofTrack
import Reconstruct.DlfDrf.TrackedDrf
import Reconstruct.DlfDrf.BarSyncLoopDrf

/-!
# General `ProofCore` Replay for 2-Level Nested `bar.sync 0` + `cp.async` Loop Pipelines

100% general, zero-SMT, zero-specialization proof-tracking DRF replay for CTA-wide
`bar.sync 0` + per-thread `cp.async` (`cpIssue`/`cpWait`) kernels with 2-level nested loops
(outer depth-0 loop containing CTA-uniform outer barriers, outer `cp.async` issues, and a nested
depth-1 inner loop with CTA-uniform inner barriers and `d = 0` / `d = 1` `cp.async` pipelines):

1. **Compositional arbitrary-depth placed barrier skeleton (`NestedSkelItem`)**:
   Fuel-bounded structural extractor (`extractNestedSkel`) allowing `isCtaUniformTerm` guards
   and trip counts at every nesting level, with a single compositional extraction theorem
   (`evalItemsTagged_nestedSkel_foldl`) yielding exact `bar.sync 0` round numbers and strict
   lexicographic round monotonicity across `(k₀, oIdx, k₁, iIdx)`.
2. **General outer-loop leading-barrier dichotomy (`OuterLeadOrderValid`)**:
   Parameterized by an abstract per-launch dichotomy (`outerTrips ≤ 1 ∨ (gBody = 1 → gLead = 1)`),
   plus a general grid-stride discharge lemma (`outerLeadOrderValid_of_gridStride`) reusing
   `Summary.lean`'s `mkGridStrideTrips` / `mkNotParamBoolZero`.
3. **General parity-aware double-buffer intervals (`ParityIvGuide`)**:
   Evaluates 32-bit address intervals parameterized by parity `p = (base - k₁) % 2 ∈ {0, 1}`
   when `0 ≤ toSigned .w32 base` (implied automatically by inner-loop `notLast1`), certifying
   double-buffered prefetch vs current-iteration reads without wrap-around loss.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend Relation
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

section NestedBarLoopDrfCore
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Compositional Recursive Placed Barrier-Loop Skeleton -/

/-- Recursive placed CTA-uniform `bar.sync 0` skeleton item at arbitrary nesting depth. -/
inductive NestedSkelItem where
  | bar (place : Nat) (guard : SymTerm)
  | loop (depth place : Nat) (guard trips : SymTerm)
      (bodySkel : List NestedSkelItem) (body : List SyncItemSummary)
  deriving Inhabited

/-- Fuel-bounded structural extractor of placed CTA-uniform `bar.sync 0` + sync-loop skeletons. -/
def extractNestedSkelGo (ntid : Nat) : Nat → List SyncItemSummary → Option (List NestedSkelItem)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, .op _ place g (.barSync 0 cnt?) _ :: rest =>
    if isCtaUniformTerm g && cnt?.all (· == ntid) then
      (extractNestedSkelGo ntid fuel rest).map (.bar place g :: ·)
    else none
  | fuel + 1, .op _ _ _ (.warpCollective _ _) _ :: rest
  | fuel + 1, .op _ _ _ (.cpIssue _ _) _ :: rest
  | fuel + 1, .op _ _ _ (.cpWait _) _ :: rest =>
    extractNestedSkelGo ntid fuel rest
  | fuel + 1, .loop d _ place lg trips _ body :: rest =>
    if itemsNoSymOp body then
      extractNestedSkelGo ntid fuel rest
    else
      match extractNestedSkelGo ntid fuel body with
      | none => none
      | some bSkel =>
        if isCtaUniformTerm lg && isCtaUniformTerm trips then
          (extractNestedSkelGo ntid fuel rest).map (.loop d place lg trips bSkel body :: ·)
        else none
  | _ + 1, _ :: _ => none

def extractNestedSkel (ntid : Nat) (items : List SyncItemSummary) : Option (List NestedSkelItem) :=
  extractNestedSkelGo ntid 256 items

/-- Fuel-bounded structural round-equivalence of two `NestedSkelItem` lists (ignoring places & bodies). -/
def nestedSkelEqGo : Nat → List NestedSkelItem → List NestedSkelItem → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | fuel + 1, .bar _ g₁ :: xs, .bar _ g₂ :: ys =>
    symTermEq g₁ g₂ && nestedSkelEqGo fuel xs ys
  | fuel + 1, .loop d₁ _ lg₁ tr₁ b₁ _ :: xs, .loop d₂ _ lg₂ tr₂ b₂ _ :: ys =>
    d₁ == d₂ && symTermEq lg₁ lg₂ && symTermEq tr₁ tr₂ &&
      nestedSkelEqGo fuel b₁ b₂ && nestedSkelEqGo fuel xs ys
  | _ + 1, _, _ => false

def nestedSkelEq (sk₁ sk₂ : List NestedSkelItem) : Bool :=
  nestedSkelEqGo 256 sk₁ sk₂

mutual
private def NestedSkelItemUniform : NestedSkelItem → Prop
  | .bar _ g => isCtaUniformTerm g = true
  | .loop _ _ lg tr bSkel _ =>
    isCtaUniformTerm lg = true ∧ isCtaUniformTerm tr = true ∧ NestedSkelUniform bSkel

private def NestedSkelUniform : List NestedSkelItem → Prop
  | [] => True
  | x :: xs => NestedSkelItemUniform x ∧ NestedSkelUniform xs
end

mutual
/-- Exact CTA-uniform `bar.sync 0` round count contributed by one `NestedSkelItem`. -/
def nestedSkelItemRounds (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) : NestedSkelItem → Nat
  | .bar _ g =>
    if evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ g == some 1 then 1 else 0
  | .loop d _ lg trips bSkel _ =>
    if evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ lg != some 1 then 0
    else
      let nTrips := ((evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ trips).getD 0).toNat
      (List.range nTrips).foldl (init := 0) fun acc k =>
        acc + nestedSkelRounds cuts L cid M₀ ((d, k) :: iters) bSkel

/-- Exact CTA-uniform `bar.sync 0` round count contributed by a `NestedSkelItem` list. -/
def nestedSkelRounds (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) : List NestedSkelItem → Nat
  | [] => 0
  | x :: xs =>
    nestedSkelItemRounds cuts L cid M₀ iters x + nestedSkelRounds cuts L cid M₀ iters xs
end

/-- Sum of rounds across loop iterations `0 .. k - 1`. -/
def nestedLoopPfxRounds (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (d : Nat) (iters : List (Nat × Nat)) (bSkel : List NestedSkelItem) (k : Nat) : Nat :=
  (List.range k).foldl (init := 0) fun acc j =>
    acc + nestedSkelRounds cuts L cid M₀ ((d, j) :: iters) bSkel

private theorem foldl_add_mono {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (a b : Nat), a ≤ b →
      xs.foldl (fun acc x => acc + f x) a ≤ xs.foldl (fun acc x => acc + f x) b
  | [], _, _, h => h
  | x :: xs, a, b, h => foldl_add_mono f xs (a + f x) (b + f x) (by omega)

private theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (a : Nat),
      xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (a + f x), foldl_add_shift f xs (f x)]
    omega

private theorem nestedLoopPfxRounds_succ (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (d : Nat) (iters : List (Nat × Nat)) (bSkel : List NestedSkelItem) (k : Nat) :
    nestedLoopPfxRounds cuts L cid M₀ d iters bSkel (k + 1) =
      nestedLoopPfxRounds cuts L cid M₀ d iters bSkel k +
        nestedSkelRounds cuts L cid M₀ ((d, k) :: iters) bSkel := by
  simp [nestedLoopPfxRounds, List.range_succ]

private theorem nestedLoopPfxRounds_mono (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (d : Nat) (iters : List (Nat × Nat)) (bSkel : List NestedSkelItem) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    nestedLoopPfxRounds cuts L cid M₀ d iters bSkel k₁ ≤
      nestedLoopPfxRounds cuts L cid M₀ d iters bSkel k₂ := by
  induction hle with
  | refl => exact le_refl _
  | step _ ih =>
    rw [nestedLoopPfxRounds_succ]
    omega

private theorem nestedSkelRounds_take_add_item (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) :
    ∀ {sk : List NestedSkelItem} {i : Nat} {x : NestedSkelItem},
      sk[i]? = some x →
      nestedSkelRounds cuts L cid M₀ iters (sk.take i) +
        nestedSkelItemRounds cuts L cid M₀ iters x ≤
      nestedSkelRounds cuts L cid M₀ iters sk
  | [], _, _, h => by simp at h
  | y :: ys, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [nestedSkelRounds]
  | y :: ys, i + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := nestedSkelRounds_take_add_item cuts L cid M₀ iters h
    simp only [List.take_succ_cons, nestedSkelRounds]
    omega

private theorem nestedSkelRounds_take_lt_of_lt (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) :
    ∀ {sk : List NestedSkelItem} {i j : Nat} {x : NestedSkelItem},
      sk[i]? = some x → i < j →
      nestedSkelRounds cuts L cid M₀ iters (sk.take i) +
        nestedSkelItemRounds cuts L cid M₀ iters x ≤
      nestedSkelRounds cuts L cid M₀ iters (sk.take j)
  | [], _, _, _, h, _ => by simp at h
  | y :: ys, 0, j, x, h, hlt => by
    cases j with
    | zero => omega
    | succ j' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp [List.take_succ_cons, nestedSkelRounds]
  | y :: ys, i + 1, j, x, h, hlt => by
    cases j with
    | zero => omega
    | succ j' =>
      simp only [List.getElem?_cons_succ] at h
      have ih := nestedSkelRounds_take_lt_of_lt cuts L cid M₀ iters h (by omega : i < j')
      simp only [List.take_succ_cons, nestedSkelRounds]
      omega

private theorem nestedSkelRounds_take_mono (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) :
    ∀ (sk : List NestedSkelItem) {i j : Nat}, i ≤ j →
      nestedSkelRounds cuts L cid M₀ iters (sk.take i) ≤
        nestedSkelRounds cuts L cid M₀ iters (sk.take j)
  | [], _, _, _ => by simp [nestedSkelRounds]
  | y :: ys, 0, _, _ => by simp [nestedSkelRounds]
  | y :: ys, i + 1, 0, h => by omega
  | y :: ys, i + 1, j + 1, h => by
    have ih := nestedSkelRounds_take_mono cuts L cid M₀ iters ys (by omega : i ≤ j)
    simp only [List.take_succ_cons, nestedSkelRounds]
    omega

private theorem nestedSkelEq_rounds_go (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) :
    ∀ (fuel : Nat) (iters : List (Nat × Nat)) {sk₁ sk₂ : List NestedSkelItem},
      nestedSkelEqGo fuel sk₁ sk₂ = true →
      nestedSkelRounds cuts L cid M₀ iters sk₁ = nestedSkelRounds cuts L cid M₀ iters sk₂
  | 0, _, _, _, h => by cases h
  | _ + 1, _, [], [], _ => rfl
  | fuel + 1, iters, .bar _ g₁ :: xs, .bar _ g₂ :: ys, h => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    have hg := (symTermEq_iff _ _).mp h.1; subst hg
    have ih := nestedSkelEq_rounds_go cuts L cid M₀ fuel iters h.2
    simp [nestedSkelRounds, nestedSkelItemRounds, ih]
  | fuel + 1, iters, .loop d₁ _ lg₁ tr₁ b₁ _ :: xs, .loop d₂ _ lg₂ tr₂ b₂ _ :: ys, h => by
    simp only [nestedSkelEqGo, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hd, hlg⟩, htr⟩, hb⟩, hrest⟩ := h
    subst hd
    have hlg' := (symTermEq_iff _ _).mp hlg; subst hlg'
    have htr' := (symTermEq_iff _ _).mp htr; subst htr'
    have ihRest := nestedSkelEq_rounds_go cuts L cid M₀ fuel iters hrest
    simp only [nestedSkelRounds, nestedSkelItemRounds, ihRest]
    congr 1
    split
    · rfl
    · congr 1
      funext acc k
      rw [nestedSkelEq_rounds_go cuts L cid M₀ fuel ((d₁, k) :: iters) hb]
  | _ + 1, _, [], _ :: _, h => by simp [nestedSkelEqGo] at h
  | _ + 1, _, _ :: _, [], h => by simp [nestedSkelEqGo] at h
  | _ + 1, _, .bar _ _ :: _, .loop _ _ _ _ _ _ :: _, h => by simp [nestedSkelEqGo] at h
  | _ + 1, _, .loop _ _ _ _ _ _ :: _, .bar _ _ :: _, h => by simp [nestedSkelEqGo] at h

private theorem nestedSkelEq_take_go :
    ∀ (fuel : Nat) (k : Nat) {sk₁ sk₂ : List NestedSkelItem},
      nestedSkelEqGo fuel sk₁ sk₂ = true →
      nestedSkelEqGo fuel (sk₁.take k) (sk₂.take k) = true
  | 0, _, _, _, h => by cases h
  | _ + 1, 0, _, _, _ => by simp [nestedSkelEqGo]
  | _ + 1, _ + 1, [], [], _ => by simp [nestedSkelEqGo]
  | fuel + 1, k + 1, .bar _ g₁ :: xs, .bar _ g₂ :: ys, h => by
    simp only [List.take_succ_cons, nestedSkelEqGo, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, nestedSkelEq_take_go fuel k h.2⟩
  | fuel + 1, k + 1, .loop d₁ _ lg₁ tr₁ b₁ _ :: xs, .loop d₂ _ lg₂ tr₂ b₂ _ :: ys, h => by
    simp only [List.take_succ_cons, nestedSkelEqGo, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, nestedSkelEq_take_go fuel k h.2⟩
  | _ + 1, _ + 1, [], _ :: _, h => by simp [nestedSkelEqGo] at h
  | _ + 1, _ + 1, _ :: _, [], h => by simp [nestedSkelEqGo] at h
  | _ + 1, _ + 1, .bar _ _ :: _, .loop _ _ _ _ _ _ :: _, h => by simp [nestedSkelEqGo] at h
  | _ + 1, _ + 1, .loop _ _ _ _ _ _ :: _, .bar _ _ :: _, h => by simp [nestedSkelEqGo] at h

private theorem nestedSkelEqGo_mono :
    ∀ {f₁ f₂ : Nat} {sk₁ sk₂ : List NestedSkelItem},
      f₁ ≤ f₂ → nestedSkelEqGo f₁ sk₁ sk₂ = true → nestedSkelEqGo f₂ sk₁ sk₂ = true
  | 0, _, _, _, _, h => by cases h
  | _ + 1, 0, _, _, hle, _ => by omega
  | _ + 1, _ + 1, [], [], _, _ => rfl
  | f₁ + 1, f₂ + 1, .bar _ g₁ :: xs, .bar _ g₂ :: ys, hle, h => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, nestedSkelEqGo_mono (by omega) h.2⟩
  | f₁ + 1, f₂ + 1, .loop d₁ _ lg₁ tr₁ b₁ _ :: xs, .loop d₂ _ lg₂ tr₂ b₂ _ :: ys, hle, h => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, nestedSkelEqGo_mono (by omega) h.1.2⟩, nestedSkelEqGo_mono (by omega) h.2⟩
  | _ + 1, _ + 1, [], _ :: _, _, h => by simp [nestedSkelEqGo] at h
  | _ + 1, _ + 1, _ :: _, [], _, h => by simp [nestedSkelEqGo] at h
  | _ + 1, _ + 1, .bar _ _ :: _, .loop _ _ _ _ _ _ :: _, _, h => by simp [nestedSkelEqGo] at h
  | _ + 1, _ + 1, .loop _ _ _ _ _ _ :: _, .bar _ _ :: _, _, h => by simp [nestedSkelEqGo] at h

private theorem nestedSkelEqGo_refl_of_extract {ntid : Nat} :
    ∀ (fuel : Nat) {items : List SyncItemSummary} {sk : List NestedSkelItem},
      extractNestedSkelGo ntid fuel items = some sk →
      nestedSkelEqGo fuel sk sk = true
  | 0, _, _, h => by simp [extractNestedSkelGo] at h
  | _ + 1, [], sk, h => by
    simp only [extractNestedSkelGo, Option.some.injEq] at h; subst h; rfl
  | fuel + 1, .op _ _ g op _ :: rest, sk, h => by
    cases op with
    | barSync id cnt? =>
      cases id with
      | zero =>
        simp only [extractNestedSkelGo] at h; split_ifs at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨skRest, hskRest, rfl⟩ := h
        simp only [nestedSkelEqGo, Bool.and_eq_true, (symTermEq_iff g g).mpr rfl, true_and]
        exact nestedSkelEqGo_refl_of_extract fuel hskRest
      | succ _ => simp [extractNestedSkelGo] at h
    | warpCollective _ _ | cpIssue _ _ | cpWait _ =>
      simp only [extractNestedSkelGo] at h
      exact nestedSkelEqGo_mono (Nat.le_succ fuel) (nestedSkelEqGo_refl_of_extract fuel h)
    | _ => simp [extractNestedSkelGo] at h
  | fuel + 1, .loop d _ _ lg tr _ body :: rest, sk, h => by
    simp only [extractNestedSkelGo] at h
    by_cases hnb : itemsNoSymOp body = true
    · simp only [hnb, ↓reduceIte] at h
      exact nestedSkelEqGo_mono (Nat.le_succ fuel) (nestedSkelEqGo_refl_of_extract fuel h)
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at h
      cases hb : extractNestedSkelGo ntid fuel body with
      | none => rw [hb] at h; cases h
      | some bSkel =>
        rw [hb] at h; dsimp only at h; split_ifs at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨skRest, hskRest, rfl⟩ := h
        simp only [nestedSkelEqGo, Bool.and_eq_true, beq_self_eq_true,
          (symTermEq_iff lg lg).mpr rfl, (symTermEq_iff tr tr).mpr rfl, true_and]
        exact ⟨nestedSkelEqGo_refl_of_extract fuel hb, nestedSkelEqGo_refl_of_extract fuel hskRest⟩

private theorem nestedSkelEqGo_getElem_bar :
    ∀ {fuel i : Nat} {sk₁ sk₂ : List NestedSkelItem} {p₁ : Nat} {g₁ : SymTerm},
      nestedSkelEqGo fuel sk₁ sk₂ = true →
      sk₁[i]? = some (.bar p₁ g₁) →
      ∃ p₂, sk₂[i]? = some (.bar p₂ g₁)
  | 0, _, _, _, _, _, h, _ => by cases h
  | _ + 1, _, [], _, _, _, _, hi => by simp at hi
  | _ + 1, _, _ :: _, [], _, _, h, _ => by simp [nestedSkelEqGo] at h
  | fuel + 1, 0, .bar _ g₁' :: _, .bar p₂ g₂ :: _, p₁, g₁, h, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, NestedSkelItem.bar.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    have hg := (symTermEq_iff _ _).mp h.1; subst hg
    exact ⟨p₂, rfl⟩
  | fuel + 1, i + 1, .bar _ _ :: xs, .bar _ _ :: ys, p₁, g₁, h, hi => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hi
    obtain ⟨p₂, hp₂⟩ := nestedSkelEqGo_getElem_bar h.2 hi
    exact ⟨p₂, by simpa using hp₂⟩
  | fuel + 1, 0, .loop _ _ _ _ _ _ :: _, _, _, _, _, hi => by simp at hi
  | fuel + 1, i + 1, .loop _ _ _ _ _ _ :: xs, .loop _ _ _ _ _ _ :: ys, p₁, g₁, h, hi => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hi
    obtain ⟨p₂, hp₂⟩ := nestedSkelEqGo_getElem_bar h.2 hi
    exact ⟨p₂, by simpa using hp₂⟩
  | _ + 1, _, .bar _ _ :: _, .loop _ _ _ _ _ _ :: _, _, _, h, _ => by simp [nestedSkelEqGo] at h
  | _ + 1, _, .loop _ _ _ _ _ _ :: _, .bar _ _ :: _, _, _, h, _ => by simp [nestedSkelEqGo] at h

private theorem nestedSkelEqGo_getElem_bar_rev :
    ∀ {fuel i : Nat} {sk₁ sk₂ : List NestedSkelItem} {p₂ : Nat} {g₂ : SymTerm},
      nestedSkelEqGo fuel sk₁ sk₂ = true →
      sk₂[i]? = some (.bar p₂ g₂) →
      ∃ p₁, sk₁[i]? = some (.bar p₁ g₂)
  | 0, _, _, _, _, _, h, _ => by cases h
  | _ + 1, _, _, [], _, _, _, hi => by simp at hi
  | _ + 1, _, [], _ :: _, _, _, h, _ => by simp [nestedSkelEqGo] at h
  | fuel + 1, 0, .bar p₁ g₁ :: _, .bar _ g₂' :: _, p₂, g₂, h, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, NestedSkelItem.bar.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    have hg := (symTermEq_iff _ _).mp h.1; subst hg
    exact ⟨p₁, rfl⟩
  | fuel + 1, i + 1, .bar _ _ :: xs, .bar _ _ :: ys, p₂, g₂, h, hi => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hi
    obtain ⟨p₁, hp₁⟩ := nestedSkelEqGo_getElem_bar_rev h.2 hi
    exact ⟨p₁, by simpa using hp₁⟩
  | fuel + 1, 0, _, .loop _ _ _ _ _ _ :: _, _, _, _, hi => by simp at hi
  | fuel + 1, i + 1, .loop _ _ _ _ _ _ :: xs, .loop _ _ _ _ _ _ :: ys, p₂, g₂, h, hi => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hi
    obtain ⟨p₁, hp₁⟩ := nestedSkelEqGo_getElem_bar_rev h.2 hi
    exact ⟨p₁, by simpa using hp₁⟩
  | _ + 1, _, .bar _ _ :: _, .loop _ _ _ _ _ _ :: _, _, _, h, _ => by simp [nestedSkelEqGo] at h
  | _ + 1, _, .loop _ _ _ _ _ _ :: _, .bar _ _ :: _, _, _, h, _ => by simp [nestedSkelEqGo] at h

private theorem nestedSkelEqGo_getElem_loop_rev :
    ∀ {fuel i : Nat} {sk₁ sk₂ : List NestedSkelItem} {d p₂ : Nat} {lg tr : SymTerm}
      {b₂ : List NestedSkelItem} {body₂ : List SyncItemSummary},
      nestedSkelEqGo fuel sk₁ sk₂ = true →
      sk₂[i]? = some (.loop d p₂ lg tr b₂ body₂) →
      ∃ p₁ b₁ body₁ f', sk₁[i]? = some (.loop d p₁ lg tr b₁ body₁) ∧ nestedSkelEqGo f' b₁ b₂ = true
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | _ + 1, _, _, [], _, _, _, _, _, _, _, hi => by simp at hi
  | _ + 1, _, [], _ :: _, _, _, _, _, _, _, h, _ => by simp [nestedSkelEqGo] at h
  | fuel + 1, 0, .loop d₁ p₁ lg₁ tr₁ b₁ body₁ :: _, .loop d₂ p₂ lg₂ tr₂ b₂ body₂ :: _, d, p₂', lg, tr, b₂', body₂', h, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, NestedSkelItem.loop.injEq] at hi
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hi
    simp only [nestedSkelEqGo, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hd, hlg⟩, htr⟩, hb⟩, _⟩ := h
    subst hd
    have hlg' := (symTermEq_iff _ _).mp hlg; subst hlg'
    have htr' := (symTermEq_iff _ _).mp htr; subst htr'
    exact ⟨p₁, b₁, body₁, fuel, rfl, hb⟩
  | fuel + 1, i + 1, .loop _ _ _ _ _ _ :: xs, .loop _ _ _ _ _ _ :: ys, d, p₂, lg, tr, b₂, body₂, h, hi => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hi
    obtain ⟨p₁, b₁, body₁, f', hget, hb⟩ := nestedSkelEqGo_getElem_loop_rev h.2 hi
    exact ⟨p₁, b₁, body₁, f', by simpa using hget, hb⟩
  | fuel + 1, 0, _, .bar _ _ :: _, _, _, _, _, _, _, _, hi => by simp at hi
  | fuel + 1, i + 1, .bar _ _ :: xs, .bar _ _ :: ys, d, p₂, lg, tr, b₂, body₂, h, hi => by
    simp only [nestedSkelEqGo, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hi
    obtain ⟨p₁, b₁, body₁, f', hget, hb⟩ := nestedSkelEqGo_getElem_loop_rev h.2 hi
    exact ⟨p₁, b₁, body₁, f', by simpa using hget, hb⟩
  | _ + 1, _, .bar _ _ :: _, .loop _ _ _ _ _ _ :: _, _, _, _, _, _, _, h, _ => by simp [nestedSkelEqGo] at h
  | _ + 1, _, .loop _ _ _ _ _ _ :: _, .bar _ _ :: _, _, _, _, _, _, _, h, _ => by simp [nestedSkelEqGo] at h

private theorem nestedSkelEq_pfxRounds_go (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    {fuel d : Nat} {iters : List (Nat × Nat)} {b₁ b₂ : List NestedSkelItem}
    (h : nestedSkelEqGo fuel b₁ b₂ = true) (k : Nat) :
    nestedLoopPfxRounds cuts L cid M₀ d iters b₁ k =
      nestedLoopPfxRounds cuts L cid M₀ d iters b₂ k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    rw [nestedLoopPfxRounds_succ, nestedLoopPfxRounds_succ, ih,
      nestedSkelEq_rounds_go cuts L cid M₀ fuel ((d, k') :: iters) h]

private theorem nestedSkelUniform_getElem_bar {sk : List NestedSkelItem} {i p : Nat} {g : SymTerm}
    (hu : NestedSkelUniform sk) (hg : sk[i]? = some (.bar p g)) :
    isCtaUniformTerm g = true := by
  induction sk generalizing i with
  | nil => simp at hg
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
      exact hu.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hg
      exact ih hu.2 hg

private theorem nestedSkelUniform_getElem_loop {sk : List NestedSkelItem} {i d p : Nat}
    {lg tr : SymTerm} {bSkel : List NestedSkelItem} {body : List SyncItemSummary}
    (hu : NestedSkelUniform sk) (hg : sk[i]? = some (.loop d p lg tr bSkel body)) :
    isCtaUniformTerm lg = true ∧ isCtaUniformTerm tr = true ∧ NestedSkelUniform bSkel := by
  induction sk generalizing i with
  | nil => simp at hg
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
      exact hu.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hg
      exact ih hu.2 hg

private theorem extractNestedSkelGo_sub_loop {ntid : Nat} :
    ∀ {fuel : Nat} {items : List SyncItemSummary} {sk : List NestedSkelItem}
      {i d p : Nat} {lg tr : SymTerm} {bSkel : List NestedSkelItem} {body : List SyncItemSummary},
      extractNestedSkelGo ntid fuel items = some sk →
      sk[i]? = some (.loop d p lg tr bSkel body) →
      ∃ f', extractNestedSkelGo ntid f' body = some bSkel
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by simp [extractNestedSkelGo] at h
  | _ + 1, [], sk, _, _, _, _, _, _, _, h, hi => by
    simp only [extractNestedSkelGo, Option.some.injEq] at h; subst h; simp at hi
  | fuel + 1, .op _ _ _ op _ :: rest, sk, i, d, p, lg, tr, bSkel, body, h, hi => by
    cases op with
    | barSync id cnt? =>
      cases id with
      | zero =>
        simp only [extractNestedSkelGo] at h; split_ifs at h
        simp only [Option.map_eq_some_iff] at h; obtain ⟨skRest, hskRest, rfl⟩ := h
        cases i with
        | zero => simp at hi
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hi
          exact extractNestedSkelGo_sub_loop hskRest hi
      | succ _ => simp [extractNestedSkelGo] at h
    | warpCollective _ _ | cpIssue _ _ | cpWait _ =>
      simp only [extractNestedSkelGo] at h
      exact extractNestedSkelGo_sub_loop h hi
    | _ => simp [extractNestedSkelGo] at h
  | fuel + 1, .loop d' _ p' lg' tr' _ body' :: rest, sk, i, d, p, lg, tr, bSkel, body, h, hi => by
    simp only [extractNestedSkelGo] at h
    by_cases hnb : itemsNoSymOp body' = true
    · simp only [hnb, ↓reduceIte] at h
      exact extractNestedSkelGo_sub_loop h hi
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at h
      cases hb : extractNestedSkelGo ntid fuel body' with
      | none => rw [hb] at h; cases h
      | some bSkel' =>
        rw [hb] at h; dsimp only at h; split_ifs at h
        simp only [Option.map_eq_some_iff] at h; obtain ⟨skRest, hskRest, rfl⟩ := h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, NestedSkelItem.loop.injEq] at hi
          obtain ⟨_, _, _, _, rfl, rfl⟩ := hi
          exact ⟨fuel, hb⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hi
          exact extractNestedSkelGo_sub_loop hskRest hi

private theorem iterListEnv_nil (env : Var → Option (Val 𝕜)) :
    iterListEnv env [] = env := by
  funext v; cases v <;> simp [iterListEnv]

private theorem evalVal_ctaUniform_thread_congr {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t₁ t₂ : Nat} {it : List (Nat × Nat)} {e : SymTerm} (h : isCtaUniformTerm e = true) :
    evalInt (iterListEnv (cutThreadEnv cuts L cid t₁) it) M₀ e =
      evalInt (iterListEnv (cutThreadEnv cuts L cid t₂) it) M₀ e :=
  evalInt_ctaUniform_eq cuts L cid M₀ t₁ t₂ it h

private theorem noPartVar_of_isCtaUniformTerm : ∀ (e : SymTerm), isCtaUniformTerm e = true → noPartVar e = true := by
  intro e
  induction e with
  | const _ => intro _; rfl
  | unknown => intro _; rfl
  | var v =>
    intro hv; cases v <;> simp [isCtaUniformTerm, noPartVar] at hv ⊢
  | app1 f a iha =>
    intro ha; simp only [isCtaUniformTerm] at ha; exact iha ha
  | app2 f a b iha ihb =>
    intro hab
    cases f <;> simp only [isCtaUniformTerm, noPartVar, Bool.and_eq_true] at hab ⊢
    all_goals first | exact ⟨iha hab.1, ihb hab.2⟩ | cases hab
  | app3 f a b c iha ihb ihc =>
    intro habc
    cases f <;> simp only [isCtaUniformTerm, noPartVar, isNoEnvFn3, Bool.and_eq_true] at habc ⊢
    all_goals first | exact ⟨⟨⟨trivial, iha habc.1.1⟩, ihb habc.1.2⟩, ihc habc.2⟩ | cases habc

private theorem evalInt_ctaUniform_access_to_thread {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t₁ p₁ t₂ : Nat} {it : List (Nat × Nat)} {e : SymTerm} (h : isCtaUniformTerm e = true) :
    evalInt (accessValEnv cuts L cid t₁ p₁ it) M₀ e =
      evalInt (iterListEnv (cutThreadEnv cuts L cid t₂) it) M₀ e := by
  rw [evalInt_accessValEnv_noPartVar (noPartVar_of_isCtaUniformTerm _ h)]
  exact evalInt_ctaUniform_eq cuts L cid M₀ t₁ t₂ it h

/-- Compositional arbitrary-depth tagged extraction for `extractNestedSkelGo`. -/
private theorem evalItemsTagged_nestedSkel_foldl_go
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid : Nat} :
    ∀ (fuel : Nat) (pathPfx : List Nat) (iters : List (Nat × Nat))
      {items : List SyncItemSummary} {sk : List NestedSkelItem},
      extractNestedSkelGo ntid fuel items = some sk →
      NestedSkelUniform sk ∧
      ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
        let raw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters items).1
        let res := raw.foldl numRawStep (acc, cnts)
        (res.2.lookup (barObjId 0)).getD 0 =
          (cnts.lookup (barObjId 0)).getD 0 + nestedSkelRounds cuts L cid M₀ iters sk ∧
        (∀ (sIdx bp : Nat) (gb : SymTerm), sk[sIdx]? = some (.bar bp gb) →
          evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ gb = some 1 →
          let r := (cnts.lookup (barObjId 0)).getD 0 + nestedSkelRounds cuts L cid M₀ iters (sk.take sIdx)
          ∃ idx ≥ acc.length,
            res.1[idx]? = some ({ issuerTid := t, path := pathPfx ++ [bp], iters, isCopy := false },
              .contrib (barObjId 0) 1, (r : ℤ)) ∧
            res.1[idx + 1]? = some ({ issuerTid := t, path := pathPfx ++ [bp], iters, isCopy := false },
              .waitRound (barObjId 0), (r : ℤ))) ∧
        (∀ (sIdx d lp k : Nat) (lg trips : SymTerm) (bSkel : List NestedSkelItem) (body : List SyncItemSummary),
          sk[sIdx]? = some (.loop d lp lg trips bSkel body) →
          evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ lg = some 1 →
          k < ((evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ trips).getD (0 : ℤ)).toNat →
          ∃ (acc' : List (SyncActTag × SyncAct × ℤ)) (cnts' : List (Nat × Nat))
            (tail : List (SyncActTag × SyncAct × ℤ)),
            acc.length ≤ acc'.length ∧
            (cnts'.lookup (barObjId 0)).getD 0 =
              (cnts.lookup (barObjId 0)).getD 0 +
                nestedSkelRounds cuts L cid M₀ iters (sk.take sIdx) +
                nestedLoopPfxRounds cuts L cid M₀ d iters bSkel k ∧
            res.1 =
              ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ (pathPfx ++ [lp]) ((d, k) :: iters) body).1.foldl
                numRawStep (acc', cnts')).1 ++ tail ∧
            (∃ lsite th, SyncItemSummary.loop d lsite lp lg trips th body ∈ items))
  | 0, _, _, _, _, h => by simp [extractNestedSkelGo] at h
  | _ + 1, pathPfx, iters, [], sk, h => by
    simp only [extractNestedSkelGo, Option.some.injEq] at h; subst h
    refine ⟨trivial, fun acc cnts => ⟨by simp [DlfSummary.evalItemsTagged, nestedSkelRounds],
      fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ _ h => by simp at h⟩⟩
  | fuel + 1, pathPfx, iters, .op site place g op num :: rest, sk, h => by
    cases op with
    | barSync id cnt? =>
      cases id with
      | zero =>
        simp only [extractNestedSkelGo, Bool.and_eq_true] at h
        split_ifs at h with hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨skRest, hskRest, rfl⟩ := h
        obtain ⟨huniRest, ihRest⟩ := evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ fuel pathPfx iters hskRest
        refine ⟨⟨hc.1, huniRest⟩, fun acc cnts => ?_⟩
        have hgdEq := evalInt_ctaUniform_eq cuts L cid M₀ t 0 iters hc.1
        by_cases hgd0 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ g = some 1
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false := by
            rw [hgdEq]; simp [hgd0]
          let r0 := (cnts.lookup (barObjId 0)).getD 0
          let tag0 : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false }
          let acc1 := acc ++ [(tag0, .contrib (barObjId 0) 1, (r0 : ℤ)), (tag0, .waitRound (barObjId 0), (r0 : ℤ))]
          let cnts1 := (barObjId 0, r0 + 1) :: cnts.filter (·.1 != barObjId 0)
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.op site place g (.barSync 0 cnt?) num :: rest)).1 =
              (tag0, .contrib (barObjId 0) 1, (0 : ℤ), true) ::
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hne, tag0]
          obtain ⟨hcntR, hbarR, hloopR⟩ := ihRest acc1 cnts1
          have hcnt1 : (cnts1.lookup (barObjId 0)).getD 0 = r0 + 1 := by simp [cnts1]
          have hadd : ∀ si, (cnts1.lookup (barObjId 0)).getD 0 + nestedSkelRounds cuts L cid M₀ iters (skRest.take si) =
              r0 + nestedSkelRounds cuts L cid M₀ iters ((NestedSkelItem.bar place g :: skRest).take (si + 1)) := by
            intro si; rw [hcnt1]
            simp only [List.take_succ_cons, nestedSkelRounds, nestedSkelItemRounds, hgd0,
              beq_self_eq_true, ↓reduceIte]; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            change (((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
              numRawStep (acc1, cnts1)).2.lookup (barObjId 0)).getD 0 = _
            rw [hcntR, hcnt1]
            simp only [nestedSkelRounds, nestedSkelItemRounds, hgd0, beq_self_eq_true, ↓reduceIte]
            omega
          · intro sIdx bp gb hget hgb
            cases sIdx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, NestedSkelItem.bar.injEq] at hget
              obtain ⟨rfl, rfl⟩ := hget
              obtain ⟨tail, htail⟩ := numberRawActsTagged_foldl_append
                (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 acc1 cnts1
              have htail' : ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
                  numRawStep (acc1, cnts1)).1 = acc1 ++ tail := htail
              refine ⟨acc.length, le_refl _, ?_, ?_⟩
              · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
                  numRawStep (acc1, cnts1)).1[acc.length]? = _
                rw [htail']; simp [acc1, List.append_assoc, nestedSkelRounds, tag0, r0]
              · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
                  numRawStep (acc1, cnts1)).1[acc.length + 1]? = _
                rw [htail']; simp only [acc1, List.append_assoc,
                  List.getElem?_append_right (Nat.le_succ acc.length),
                  show acc.length + 1 - acc.length = 1 by omega]
                simp [nestedSkelRounds, tag0, r0]
            | succ si' =>
              simp only [List.getElem?_cons_succ] at hget
              obtain ⟨idx, hge, h1, h2⟩ := hbarR si' bp gb hget hgb
              rw [hadd si'] at h1 h2
              refine ⟨idx, by simp [acc1] at hge; omega, ?_, ?_⟩
              · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h1
              · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h2
          · intro sIdx d lp k lg tr bSkel body hget hlg hk
            cases sIdx with
            | zero => simp at hget
            | succ si' =>
              simp only [List.getElem?_cons_succ] at hget
              obtain ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, hmem⟩ := hloopR si' d lp k lg tr bSkel body hget hlg hk
              rw [hadd si'] at hcnt'
              refine ⟨acc', cnts', tail, by simp [acc1] at hlen; omega, hcnt', ?_, lsite, th, List.mem_cons_of_mem _ hmem⟩
              rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hres
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true := by
            rw [hgdEq]; simp [bne, hgd0]
          have hgd0f : (evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ g == some 1) = false := beq_false_of_ne hgd0
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.op site place g (.barSync 0 cnt?) num :: rest)).1 =
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, hne]
          obtain ⟨hcntR, hbarR, hloopR⟩ := ihRest acc cnts
          have hadd : ∀ si, nestedSkelRounds cuts L cid M₀ iters ((NestedSkelItem.bar place g :: skRest).take (si + 1)) =
              nestedSkelRounds cuts L cid M₀ iters (skRest.take si) := by
            intro si; simp [List.take_succ_cons, nestedSkelRounds, nestedSkelItemRounds, hgd0f]
          refine ⟨?_, ?_, ?_⟩
          · rw [hstep, hcntR]; simp [nestedSkelRounds, nestedSkelItemRounds, hgd0f]
          · intro sIdx bp gb hget hgb
            cases sIdx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, NestedSkelItem.bar.injEq] at hget
              obtain ⟨_, rfl⟩ := hget; exact absurd hgb hgd0
            | succ si' =>
              simp only [List.getElem?_cons_succ] at hget
              rw [hstep, hadd si']; exact hbarR si' bp gb hget hgb
          · intro sIdx d lp k lg tr bSkel body hget hlg hk
            cases sIdx with
            | zero => simp at hget
            | succ si' =>
              simp only [List.getElem?_cons_succ] at hget
              obtain ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, hmem⟩ := hloopR si' d lp k lg tr bSkel body hget hlg hk
              rw [hstep, hadd si']
              exact ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, List.mem_cons_of_mem _ hmem⟩
      | succ _ => simp [extractNestedSkelGo] at h
    | warpCollective kind mask =>
      simp only [extractNestedSkelGo] at h
      obtain ⟨huniR, ihR⟩ := evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ fuel pathPfx iters h
      refine ⟨huniR, fun acc cnts => ?_⟩
      have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          (.op site place g (.warpCollective kind mask) num :: rest)).1 =
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
        simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
      obtain ⟨h1, h2, h3⟩ := ihR acc cnts
      refine ⟨by rw [hstep]; exact h1, by rw [hstep]; exact h2, fun sIdx d lp k lg tr bSkel body hget hlg hk => ?_⟩
      obtain ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, hmem⟩ := h3 sIdx d lp k lg tr bSkel body hget hlg hk
      rw [hstep]; exact ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, List.mem_cons_of_mem _ hmem⟩
    | cpIssue sl gr =>
      simp only [extractNestedSkelGo] at h
      obtain ⟨huniR, ihR⟩ := evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ fuel pathPfx iters h
      refine ⟨huniR, fun acc cnts => ?_⟩
      by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true
      · have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            (.op site place g (.cpIssue sl gr) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
          simp [DlfSummary.evalItemsTagged, hgd]
        obtain ⟨h1, h2, h3⟩ := ihR acc cnts
        refine ⟨by rw [hstep]; exact h1, by rw [hstep]; exact h2, fun sIdx d lp k lg tr bSkel body hget hlg hk => ?_⟩
        obtain ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, hmem⟩ := h3 sIdx d lp k lg tr bSkel body hget hlg hk
        rw [hstep]; exact ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, List.mem_cons_of_mem _ hmem⟩
      · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false :=
          Bool.eq_false_iff.mpr hgd
        let slVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ sl).getD (0 : ℤ)).toNat
        let acc1 := acc ++ [({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := false },
          .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ))]
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            (.op site place g (.cpIssue sl gr) num :: rest)).1 =
            ({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := false },
              .contrib (copyObjId (2 * slVal)) 1, (0 : ℤ), false) ::
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
          simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', slVal]
        obtain ⟨h1, h2, h3⟩ := ihR acc1 cnts
        rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
        refine ⟨h1, fun sIdx bp gb hget hgb => ?_, fun sIdx d lp k lg tr bSkel body hget hlg hk => ?_⟩
        · obtain ⟨idx, hge, ha, hb⟩ := h2 sIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, ha, hb⟩
        · obtain ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, hmem⟩ := h3 sIdx d lp k lg tr bSkel body hget hlg hk
          exact ⟨acc', cnts', tail, by simp [acc1] at hlen; omega, hcnt', hres, lsite, th, List.mem_cons_of_mem _ hmem⟩
    | cpWait gr =>
      simp only [extractNestedSkelGo] at h
      obtain ⟨huniR, ihR⟩ := evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ fuel pathPfx iters h
      refine ⟨huniR, fun acc cnts => ?_⟩
      by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true
      · have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            (.op site place g (.cpWait gr) num :: rest)).1 =
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
          simp [DlfSummary.evalItemsTagged, hgd]
        obtain ⟨h1, h2, h3⟩ := ihR acc cnts
        refine ⟨by rw [hstep]; exact h1, by rw [hstep]; exact h2, fun sIdx d lp k lg tr bSkel body hget hlg hk => ?_⟩
        obtain ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, hmem⟩ := h3 sIdx d lp k lg tr bSkel body hget hlg hk
        rw [hstep]; exact ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, List.mem_cons_of_mem _ hmem⟩
      · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false :=
          Bool.eq_false_iff.mpr hgd
        let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr).getD (0 : ℤ)).toNat
        let acc1 := acc ++ [({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
          .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ))]
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            (.op site place g (.cpWait gr) num :: rest)).1 =
            ({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
              .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ::
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
          simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', grVal]
        obtain ⟨h1, h2, h3⟩ := ihR acc1 cnts
        rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
        refine ⟨h1, fun sIdx bp gb hget hgb => ?_, fun sIdx d lp k lg tr bSkel body hget hlg hk => ?_⟩
        · obtain ⟨idx, hge, ha, hb⟩ := h2 sIdx bp gb hget hgb
          exact ⟨idx, by simp [acc1] at hge; omega, ha, hb⟩
        · obtain ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th, hmem⟩ := h3 sIdx d lp k lg tr bSkel body hget hlg hk
          exact ⟨acc', cnts', tail, by simp [acc1] at hlen; omega, hcnt', hres, lsite, th, List.mem_cons_of_mem _ hmem⟩
    | _ => simp [extractNestedSkelGo] at h
  | fuel + 1, pathPfx, iters, .loop d site place lg trips th inner :: rest, sk, h => by
    simp only [extractNestedSkelGo] at h
    by_cases hnb : itemsNoSymOp inner = true
    · simp only [hnb, ↓reduceIte] at h
      obtain ⟨huniR, ihR⟩ := evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ fuel pathPfx iters h
      refine ⟨huniR, fun acc cnts => ?_⟩
      have hnsLoop : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          [.loop d site place lg trips th inner]).1, x.2.2.2 = false := by
        have hok : itemsNoSymOpGo 257 [.loop d site place lg trips th inner] = true := by
          simp [itemsNoSymOpGo]; exact hnb
        exact evalItemsTagged_noSymOp t (cutThreadEnv cuts L cid t) M₀ pathPfx 257 _ iters hok
      have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          (.loop d site place lg trips th inner :: rest)).1 =
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            [.loop d site place lg trips th inner]).1 ++
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
        simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
      let acc1 := acc ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
        [.loop d site place lg trips th inner]).1.map (fun x => (x.1, x.2.1, x.2.2.1))
      obtain ⟨h1, h2, h3⟩ := ihR acc1 cnts
      dsimp only
      rw [hsplit, List.foldl_append]
      have hno := numberRawActsTagged_foldl_noSym _ hnsLoop acc cnts
      change (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          [.loop d site place lg trips th inner]).1.foldl numRawStep (acc, cnts) = (acc1, cnts) at hno
      rw [hno]
      refine ⟨h1, fun sIdx bp gb hget hgb => ?_, fun sIdx d' lp k lg' tr bSkel body hget hlg hk => ?_⟩
      · obtain ⟨idx, hge, ha, hb⟩ := h2 sIdx bp gb hget hgb
        exact ⟨idx, by simp [acc1] at hge; omega, ha, hb⟩
      · obtain ⟨acc', cnts', tail, hlen, hcnt', hres, lsite, th', hmem⟩ := h3 sIdx d' lp k lg' tr bSkel body hget hlg hk
        exact ⟨acc', cnts', tail, by simp [acc1] at hlen; omega, hcnt', hres, lsite, th', List.mem_cons_of_mem _ hmem⟩
    · have hnbF : itemsNoSymOp inner = false := Bool.eq_false_iff.mpr hnb
      simp only [hnbF, Bool.false_eq_true, ↓reduceIte] at h
      cases hb : extractNestedSkelGo ntid fuel inner with
      | none => rw [hb] at h; cases h
      | some bSkel0 =>
        rw [hb] at h; dsimp only at h; split_ifs at h with huniLT
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨skRest, hskRest, rfl⟩ := h
        simp only [Bool.and_eq_true] at huniLT
        have hbUni : NestedSkelUniform bSkel0 :=
          (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) fuel (pathPfx ++ [place]) ((d, 0) :: iters) hb).1
        obtain ⟨huniR, ihR⟩ := evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ fuel pathPfx iters hskRest
        refine ⟨⟨⟨huniLT.1, huniLT.2, hbUni⟩, huniR⟩, fun acc cnts => ?_⟩
        have hlgEq := evalInt_ctaUniform_eq cuts L cid M₀ t 0 iters huniLT.1
        have htrEq := evalInt_ctaUniform_eq cuts L cid M₀ t 0 iters huniLT.2
        by_cases hlg0 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ lg = some 1
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ lg != some 1) = false := by
            rw [hlgEq]; simp [hlg0]
          have hne0 : (evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ lg != some 1) = false := by
            simp [hlg0]
          set nTrips := ((evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ trips).getD (0 : ℤ)).toNat
          have htrN : ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ trips).getD (0 : ℤ)).toNat = nTrips := by
            rw [htrEq]
          -- Inductive fold over `m : Nat` iterations of `inner`
          have hfoldL : ∀ (m : Nat),
              let rawM := ((List.range m).foldl (init := ([], [])) fun (aA, cA) k =>
                let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ (pathPfx ++ [place]) ((d, k) :: iters) inner
                (aA ++ bA, cA ++ bC)).1
              let resM := rawM.foldl numRawStep (acc, cnts)
              (resM.2.lookup (barObjId 0)).getD 0 =
                (cnts.lookup (barObjId 0)).getD 0 + nestedLoopPfxRounds cuts L cid M₀ d iters bSkel0 m ∧
              (∀ k < m, ∃ acc' cnts' tail,
                acc.length ≤ acc'.length ∧
                (cnts'.lookup (barObjId 0)).getD 0 =
                  (cnts.lookup (barObjId 0)).getD 0 + nestedLoopPfxRounds cuts L cid M₀ d iters bSkel0 k ∧
                resM.1 =
                  ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ (pathPfx ++ [place]) ((d, k) :: iters) inner).1.foldl
                    numRawStep (acc', cnts')).1 ++ tail) := by
            intro m
            induction m with
            | zero => exact ⟨by simp [nestedLoopPfxRounds], fun _ hk => by omega⟩
            | succ m' ihm =>
              obtain ⟨hcntM, hsubM⟩ := ihm
              set prevRaw := ((List.range m').foldl (init := ([], [])) fun (aA, cA) k =>
                let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ (pathPfx ++ [place]) ((d, k) :: iters) inner
                (aA ++ bA, cA ++ bC)).1
              set stM := prevRaw.foldl numRawStep (acc, cnts)
              set curRaw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ (pathPfx ++ [place]) ((d, m') :: iters) inner).1
              have hsp : ((List.range (m' + 1)).foldl (init := ([], [])) fun (aA, cA) k =>
                  let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ (pathPfx ++ [place]) ((d, k) :: iters) inner
                  (aA ++ bA, cA ++ bC)).1 = prevRaw ++ curRaw := by
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              have hcurCnt := ((evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) fuel (pathPfx ++ [place]) ((d, m') :: iters) hb).2 stM.1 stM.2).1
              obtain ⟨tailCur, htailCur⟩ := numberRawActsTagged_foldl_append curRaw stM.1 stM.2
              have hlenM : acc.length ≤ stM.1.length := by
                obtain ⟨tM, htM⟩ := numberRawActsTagged_foldl_append prevRaw acc cnts
                rw [show stM.1 = acc ++ tM from htM]; simp
              refine ⟨?_, ?_⟩
              · rw [hsp, List.foldl_append]
                change ((curRaw.foldl numRawStep stM).2.lookup (barObjId 0)).getD 0 = _
                rw [hcurCnt, hcntM, nestedLoopPfxRounds_succ]; omega
              · intro k hk
                rw [hsp, List.foldl_append]
                rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
                · obtain ⟨acc', cnts', tail', hlen', hcnt', hres'⟩ := hsubM k hlt
                  refine ⟨acc', cnts', tail' ++ tailCur, hlen', hcnt', ?_⟩
                  change (curRaw.foldl numRawStep (stM.1, stM.2)).1 = _
                  change (curRaw.foldl numRawStep (stM.1, stM.2)).1 = stM.1 ++ tailCur at htailCur
                  rw [htailCur, hres', List.append_assoc]
                · refine ⟨stM.1, stM.2, [], hlenM, hcntM, ?_⟩
                  change (curRaw.foldl numRawStep (stM.1, stM.2)).1 = _
                  simp [curRaw]
          set rawLoop := ((List.range nTrips).foldl (init := ([], [])) fun (aA, cA) k =>
            let (bA, bC) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ (pathPfx ++ [place]) ((d, k) :: iters) inner
            (aA ++ bA, cA ++ bC)).1
          have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.loop d site place lg trips th inner :: rest)).1 =
              rawLoop ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, hne, htrN, rawLoop]
          set stL := rawLoop.foldl numRawStep (acc, cnts)
          obtain ⟨hcntL, hsubL⟩ := hfoldL nTrips
          obtain ⟨tailL, htailL⟩ := numberRawActsTagged_foldl_append
            (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 stL.1 stL.2
          obtain ⟨hcntR, hbarR, hloopR⟩ := ihR stL.1 stL.2
          have hlenL : acc.length ≤ stL.1.length := by
            obtain ⟨tL, htL⟩ := numberRawActsTagged_foldl_append rawLoop acc cnts
            rw [show stL.1 = acc ++ tL from htL]; simp
          have hitemR : nestedSkelItemRounds cuts L cid M₀ iters (.loop d place lg trips bSkel0 inner) =
              nestedLoopPfxRounds cuts L cid M₀ d iters bSkel0 nTrips := by
            simp [nestedSkelItemRounds, nestedLoopPfxRounds, hne0, nTrips]
          have hadd : ∀ si, (stL.2.lookup (barObjId 0)).getD 0 + nestedSkelRounds cuts L cid M₀ iters (skRest.take si) =
              (cnts.lookup (barObjId 0)).getD 0 +
                nestedSkelRounds cuts L cid M₀ iters ((NestedSkelItem.loop d place lg trips bSkel0 inner :: skRest).take (si + 1)) := by
            intro si; rw [hcntL]
            simp only [List.take_succ_cons, nestedSkelRounds, hitemR]; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hsplit, List.foldl_append]
            change (((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
              numRawStep stL).2.lookup (barObjId 0)).getD 0 = _
            rw [hcntR, hcntL]; simp only [nestedSkelRounds, hitemR]; omega
          · intro sIdx bp gb hget hgb
            cases sIdx with
            | zero => simp at hget
            | succ si' =>
              simp only [List.getElem?_cons_succ] at hget
              obtain ⟨idx, hge, h1, h2⟩ := hbarR si' bp gb hget hgb
              rw [hadd si'] at h1 h2
              rw [hsplit, List.foldl_append]
              exact ⟨idx, le_trans hlenL hge, h1, h2⟩
          · intro sIdx d' lp k lg' tr bSkel body hget hlg' hk
            rw [hsplit, List.foldl_append]
            cases sIdx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, NestedSkelItem.loop.injEq] at hget
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hget
              obtain ⟨acc', cnts', tail', hlen', hcnt', hres'⟩ := hsubL k hk
              refine ⟨acc', cnts', tail' ++ tailL, hlen', by simpa [nestedSkelRounds] using hcnt', ?_, site, th, List.mem_cons_self ..⟩
              change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
                numRawStep (stL.1, stL.2)).1 = _
              change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
                numRawStep (stL.1, stL.2)).1 = stL.1 ++ tailL at htailL
              rw [htailL, hres', List.append_assoc]
            | succ si' =>
              simp only [List.getElem?_cons_succ] at hget
              obtain ⟨acc', cnts', tail', hlen', hcnt', hres', lsite, th', hmem⟩ := hloopR si' d' lp k lg' tr bSkel body hget hlg' hk
              rw [hadd si'] at hcnt'
              exact ⟨acc', cnts', tail', le_trans hlenL hlen', hcnt', hres', lsite, th', List.mem_cons_of_mem _ hmem⟩
        · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ lg != some 1) = true := by
            rw [hlgEq]; simp [bne, hlg0]
          have hne0 : (evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ lg != some 1) = true := by
            simp [bne, hlg0]
          have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.loop d site place lg trips th inner :: rest)).1 =
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            simp [DlfSummary.evalItemsTagged, hne]
          obtain ⟨hcntR, hbarR, hloopR⟩ := ihR acc cnts
          have hadd : ∀ si, nestedSkelRounds cuts L cid M₀ iters ((NestedSkelItem.loop d place lg trips bSkel0 inner :: skRest).take (si + 1)) =
              nestedSkelRounds cuts L cid M₀ iters (skRest.take si) := by
            intro si; simp [List.take_succ_cons, nestedSkelRounds, nestedSkelItemRounds, hne0]
          refine ⟨?_, ?_, ?_⟩
          · rw [hstep, hcntR]; simp [nestedSkelRounds, nestedSkelItemRounds, hne0]
          · intro sIdx bp gb hget hgb
            cases sIdx with
            | zero => simp at hget
            | succ si' =>
              simp only [List.getElem?_cons_succ] at hget
              rw [hstep, hadd si']; exact hbarR si' bp gb hget hgb
          · intro sIdx d' lp k lg' tr bSkel body hget hlg' hk
            cases sIdx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, NestedSkelItem.loop.injEq] at hget
              obtain ⟨_, _, rfl, _, _, _⟩ := hget; exact absurd hlg' hlg0
            | succ si' =>
              simp only [List.getElem?_cons_succ] at hget
              obtain ⟨acc', cnts', tail', hlen', hcnt', hres', lsite, th', hmem⟩ := hloopR si' d' lp k lg' tr bSkel body hget hlg' hk
              rw [hstep, hadd si']
              exact ⟨acc', cnts', tail', hlen', hcnt', hres', lsite, th', List.mem_cons_of_mem _ hmem⟩

/-- Check whether `body` has `.op _ pWt gWt (.cpWait gr) _` strictly before the `bIdx`-th skeleton item
(where the `bIdx`-th skeleton item is a `.bar`). -/
def hasBodyCpWaitBeforeBarN (pWt : Nat) (gWt gr : SymTerm) : Nat → List SyncItemSummary → Bool
  | _, [] => false
  | bIdx, .op _ p g (.cpWait gr') _ :: rest =>
    if p == pWt && symTermEq g gWt && symTermEq gr' gr then true
    else hasBodyCpWaitBeforeBarN pWt gWt gr bIdx rest
  | 0, .op _ _ _ (.barSync 0 _) _ :: _ => false
  | bIdx + 1, .op _ _ _ (.barSync 0 _) _ :: rest =>
    hasBodyCpWaitBeforeBarN pWt gWt gr bIdx rest
  | bIdx, .loop _ _ _ _ _ _ bd :: rest =>
    if itemsNoSymOp bd then hasBodyCpWaitBeforeBarN pWt gWt gr bIdx rest
    else match bIdx with
      | 0 => false
      | bIdx' + 1 => hasBodyCpWaitBeforeBarN pWt gWt gr bIdx' rest
  | bIdx, _ :: rest => hasBodyCpWaitBeforeBarN pWt gWt gr bIdx rest

private theorem evalItemsTagged_bodyCpWait_before_barN
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) {t ntid pWt : Nat}
    (pathPfx : List Nat) (iters : List (Nat × Nat)) {gWt gr : SymTerm} :
    ∀ (fuel : Nat) {body : List SyncItemSummary} {sk : List NestedSkelItem} {bIdx bp : Nat} {gb : SymTerm},
      extractNestedSkelGo ntid fuel body = some sk →
      hasBodyCpWaitBeforeBarN pWt gWt gr bIdx body = true →
      sk[bIdx]? = some (.bar bp gb) →
      evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ gb = some 1 →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gWt = some 1 →
      ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
        let raw := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters body).1
        let res := raw.foldl numRawStep (acc, cnts)
        let r := (cnts.lookup (barObjId 0)).getD 0 + nestedSkelRounds cuts L cid M₀ iters (sk.take bIdx)
        let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr).getD (0 : ℤ)).toNat
        ∃ idxW idxB, acc.length ≤ idxW ∧ idxW < idxB ∧
          res.1[idxW]? = some ({ issuerTid := t, path := pathPfx ++ [pWt], iters, isCopy := false },
            .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ)) ∧
          res.1[idxB]? = some ({ issuerTid := t, path := pathPfx ++ [bp], iters, isCopy := false },
            .contrib (barObjId 0) 1, (r : ℤ))
  | 0, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [extractNestedSkelGo] at h
  | _ + 1, [], _, _, _, _, _, hwb, _, _, _, _, _ => by cases hwb
  | fuel + 1, .op site place g op num :: rest, sk, bIdx, bp, gb, hb, hwb, hget, hgb, hgw, acc, cnts => by
    cases op with
    | cpWait gr' =>
      simp only [extractNestedSkelGo] at hb
      simp only [hasBodyCpWaitBeforeBarN] at hwb
      split_ifs at hwb with hmatch
      · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨hpEq, hgEq⟩, hgrEq⟩ := hmatch
        have hge := (symTermEq_iff _ _).mp hgEq
        have hgre := (symTermEq_iff _ _).mp hgrEq
        subst hpEq; subst hge; subst hgre
        have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false := by simp [hgw]
        let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr').getD (0 : ℤ)).toNat
        let wItem : SyncActTag × SyncAct × ℤ :=
          ({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
            .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ))
        let acc1 := acc ++ [wItem]
        have hbar := ((evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) fuel pathPfx iters hb).2 acc1 cnts).2.1
        obtain ⟨idxB, hgeB, hB, _⟩ := hbar bIdx bp gb hget hgb
        obtain ⟨tail, htail⟩ := numberRawActsTagged_foldl_append
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 acc1 cnts
        have htail' : ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
            numRawStep (acc1, cnts)).1 = acc1 ++ tail := htail
        have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            (.op site place g (.cpWait gr') num :: rest)).1 =
            ({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
              .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ), false) ::
              (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
          simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hne, grVal]
        refine ⟨acc.length, idxB, le_refl _, by simp [acc1] at hgeB; omega, ?_, ?_⟩
        · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]
          change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1.foldl
            numRawStep (acc1, cnts)).1[acc.length]? = _
          rw [htail']; simp [acc1, List.append_assoc, wItem, grVal]
        · rw [hstep]; simp only [List.foldl_cons, numRawStep, Bool.not_false, ↓reduceIte]; exact hB
      · by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true
        · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
          exact evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hb hwb hget hgb hgw acc cnts
        · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false :=
            Bool.eq_false_iff.mpr hgd
          let grV := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ gr').getD (0 : ℤ)).toNat
          let acc1 := acc ++ [({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false },
            .waitParity (copyObjId (2 * grV + 1)) 0, (0 : ℤ))]
          obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
            evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hb hwb hget hgb hgw acc1 cnts
          refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hW
          · simp only [DlfSummary.evalItemsTagged, hgd', Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hB
    | barSync id cnt? =>
      cases id with
      | zero =>
        cases bIdx with
        | zero => simp [hasBodyCpWaitBeforeBarN] at hwb
        | succ bi' =>
          simp only [hasBodyCpWaitBeforeBarN] at hwb
          simp only [extractNestedSkelGo] at hb; split_ifs at hb with hc
          simp only [Option.map_eq_some_iff] at hb
          obtain ⟨skRest, hskRest, rfl⟩ := hb
          simp only [List.getElem?_cons_succ] at hget
          simp only [Bool.and_eq_true] at hc
          have hgdEq := evalInt_ctaUniform_eq cuts L cid M₀ t 0 iters hc.1
          by_cases hgd0 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ g = some 1
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false := by
              rw [hgdEq]; simp [hgd0]
            let r0 := (cnts.lookup (barObjId 0)).getD 0
            let tag0 : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false }
            let acc1 := acc ++ [(tag0, .contrib (barObjId 0) 1, (r0 : ℤ)), (tag0, .waitRound (barObjId 0), (r0 : ℤ))]
            let cnts1 := (barObjId 0, r0 + 1) :: cnts.filter (·.1 != barObjId 0)
            obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
              evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hskRest hwb hget hgb hgw acc1 cnts1
            have hcnt1 : (cnts1.lookup (barObjId 0)).getD 0 = r0 + 1 := by simp [cnts1]
            have hreq : (cnts1.lookup (barObjId 0)).getD 0 + nestedSkelRounds cuts L cid M₀ iters (skRest.take bi') =
                r0 + nestedSkelRounds cuts L cid M₀ iters ((NestedSkelItem.bar place g :: skRest).take (bi' + 1)) := by
              rw [hcnt1]; simp only [List.take_succ_cons, nestedSkelRounds, nestedSkelItemRounds, hgd0,
                beq_self_eq_true, ↓reduceIte]; omega
            rw [hreq] at hB
            refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
            · simp only [DlfSummary.evalItemsTagged, hne, Bool.false_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_true]; exact hW
            · simp only [DlfSummary.evalItemsTagged, hne, Bool.false_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_true]; exact hB
          · have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true := by
              rw [hgdEq]; simp [bne, hgd0]
            have hgd0f : (evalInt (iterListEnv (cutThreadEnv cuts L cid 0) iters) M₀ g == some 1) = false := beq_false_of_ne hgd0
            obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
              evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hskRest hwb hget hgb hgw acc cnts
            refine ⟨idxW, idxB, hgeW, hlt, ?_, ?_⟩
            · simp only [DlfSummary.evalItemsTagged, hne, ↓reduceIte, List.nil_append]; exact hW
            · simp only [DlfSummary.evalItemsTagged, hne, ↓reduceIte, List.nil_append]
              simpa [List.take_succ_cons, nestedSkelRounds, nestedSkelItemRounds, hgd0f] using hB
      | succ _ => simp [extractNestedSkelGo] at hb
    | warpCollective kind mask =>
      simp only [extractNestedSkelGo] at hb; simp only [hasBodyCpWaitBeforeBarN] at hwb
      have hstep : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          (.op site place g (.warpCollective kind mask) num :: rest)).1 =
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
        simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
      simp only [hstep]
      exact evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hb hwb hget hgb hgw acc cnts
    | cpIssue sl gr' =>
      simp only [extractNestedSkelGo] at hb; simp only [hasBodyCpWaitBeforeBarN] at hwb
      by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = true
      · simp only [DlfSummary.evalItemsTagged, hgd, ↓reduceIte, List.nil_append]
        exact evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hb hwb hget hgb hgw acc cnts
      · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ g != some 1) = false :=
          Bool.eq_false_iff.mpr hgd
        let slV := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ sl).getD (0 : ℤ)).toNat
        let acc1 := acc ++ [({ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := false },
          .contrib (copyObjId (2 * slV)) 1, (0 : ℤ))]
        obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
          evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hb hwb hget hgb hgw acc1 cnts
        refine ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, ?_, ?_⟩
        · simp only [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hW
        · simp only [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, List.foldl_cons, numRawStep, Bool.not_false]; exact hB
    | _ => simp [extractNestedSkelGo] at hb
  | fuel + 1, .loop d site place lg trips th inner :: rest, sk, bIdx, bp, gb, hb, hwb, hget, hgb, hgw, acc, cnts => by
    simp only [extractNestedSkelGo] at hb
    by_cases hnb : itemsNoSymOp inner = true
    · simp only [hnb, ↓reduceIte] at hb
      simp only [hasBodyCpWaitBeforeBarN, hnb, ↓reduceIte] at hwb
      have hnsLoop : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          [.loop d site place lg trips th inner]).1, x.2.2.2 = false := by
        have hok : itemsNoSymOpGo 257 [.loop d site place lg trips th inner] = true := by
          simp [itemsNoSymOpGo]; exact hnb
        exact evalItemsTagged_noSymOp t (cutThreadEnv cuts L cid t) M₀ pathPfx 257 _ iters hok
      have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          (.loop d site place lg trips th inner :: rest)).1 =
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            [.loop d site place lg trips th inner]).1 ++
          (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
        simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
      let acc1 := acc ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
        [.loop d site place lg trips th inner]).1.map (fun x => (x.1, x.2.1, x.2.2.1))
      obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
        evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hb hwb hget hgb hgw acc1 cnts
      dsimp only
      rw [hsplit, List.foldl_append]
      have hno := numberRawActsTagged_foldl_noSym _ hnsLoop acc cnts
      change (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
          [.loop d site place lg trips th inner]).1.foldl numRawStep (acc, cnts) = (acc1, cnts) at hno
      rw [hno]
      exact ⟨idxW, idxB, by simp [acc1] at hgeW; omega, hlt, hW, hB⟩
    · have hnbF : itemsNoSymOp inner = false := Bool.eq_false_iff.mpr hnb
      simp only [hnbF, Bool.false_eq_true, ↓reduceIte] at hb
      simp only [hasBodyCpWaitBeforeBarN, hnbF, Bool.false_eq_true, ↓reduceIte] at hwb
      cases bIdx with
      | zero => simp at hwb
      | succ bi' =>
        dsimp only at hwb
        cases hbi : extractNestedSkelGo ntid fuel inner with
        | none => rw [hbi] at hb; cases hb
        | some bSkel0 =>
          rw [hbi] at hb; dsimp only at hb; split_ifs at hb with huniLT
          simp only [Option.map_eq_some_iff] at hb
          obtain ⟨skRest, hskRest, rfl⟩ := hb
          simp only [List.getElem?_cons_succ] at hget
          have hlgEq := evalInt_ctaUniform_eq cuts L cid M₀ t 0 iters (Bool.and_eq_true_iff.mp huniLT).1
          have htrEq := evalInt_ctaUniform_eq cuts L cid M₀ t 0 iters (Bool.and_eq_true_iff.mp huniLT).2
          have hitemSkel : extractNestedSkelGo ntid (fuel + 1) [.loop d site place lg trips th inner] =
              some [.loop d place lg trips bSkel0 inner] := by
            cases fuel with
            | zero => simp [extractNestedSkelGo] at hbi
            | succ f' =>
              simp only [extractNestedSkelGo, hnbF, Bool.false_eq_true, ↓reduceIte, hbi, huniLT, Option.map_some]
          have hitemCnt := ((evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) (fuel + 1) pathPfx iters
            hitemSkel).2 acc cnts).1
          set rawOne := (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
            [.loop d site place lg trips th inner]).1
          set st1 := rawOne.foldl numRawStep (acc, cnts)
          have hsplit : (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters
              (.loop d site place lg trips th inner :: rest)).1 =
              rawOne ++ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ pathPfx iters rest).1 := by
            cases hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ lg != some 1) <;>
              simp [rawOne, DlfSummary.evalItemsTagged, hne]
          obtain ⟨idxW, idxB, hgeW, hlt, hW, hB⟩ :=
            evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ pathPfx iters fuel hskRest hwb hget hgb hgw st1.1 st1.2
          have hlen1 : acc.length ≤ st1.1.length := by
            obtain ⟨t1, ht1⟩ := numberRawActsTagged_foldl_append rawOne acc cnts
            rw [show st1.1 = acc ++ t1 from ht1]; simp
          have hreq : (st1.2.lookup (barObjId 0)).getD 0 + nestedSkelRounds cuts L cid M₀ iters (skRest.take bi') =
              (cnts.lookup (barObjId 0)).getD 0 +
                nestedSkelRounds cuts L cid M₀ iters ((NestedSkelItem.loop d place lg trips bSkel0 inner :: skRest).take (bi' + 1)) := by
            rw [show (st1.2.lookup (barObjId 0)).getD 0 =
                (cnts.lookup (barObjId 0)).getD 0 + nestedSkelRounds cuts L cid M₀ iters [.loop d place lg trips bSkel0 inner] from hitemCnt]
            simp only [List.take_succ_cons, nestedSkelRounds]; omega
          rw [hreq] at hB
          dsimp only
          rw [hsplit, List.foldl_append]
          exact ⟨idxW, idxB, le_trans hlen1 hgeW, hlt, hW, hB⟩

/-- Copy-thread membership inside an arbitrary-depth loop body. -/
private theorem evalItemsTagged_mem_body_cpIssue_gen {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pathPfx : List Nat} {iters : List (Nat × Nat)} {site place : Nat} {g sl num : SymTerm} :
    ∀ {items : List SyncItemSummary},
      SyncItemSummary.op site place g (.cpIssue sl sl) num ∈ items →
      evalInt (iterListEnv env iters) M₀ g = some 1 →
      let slVal := ((evalInt (iterListEnv env iters) M₀ sl).getD (0 : ℤ)).toNat
      let ctag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true }
      [(ctag, .waitParity (copyObjId (2 * slVal)) 0, (0 : ℤ)),
       (ctag, .contrib (copyObjId (2 * slVal + 1)) 1, (0 : ℤ))] ∈
        (DlfSummary.evalItemsTagged t env M₀ pathPfx iters items).2
  | [], h, _ => by cases h
  | item :: rest, h, hg => by
    rcases List.mem_cons.mp h with rfl | hrest
    · simp only [DlfSummary.evalItemsTagged]
      have hne : (evalInt (iterListEnv env iters) M₀ g != some 1) = false := by simp [hg]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
      exact List.mem_cons_self ..
    · have ih := evalItemsTagged_mem_body_cpIssue_gen (t := t) (pathPfx := pathPfx) (iters := iters) hrest hg
      cases item with
      | op _ _ _ op' _ =>
        cases op' <;> (simp only [DlfSummary.evalItemsTagged]; try split_ifs) <;>
          first | exact ih | exact List.mem_append_right _ ih
      | loop _ _ _ _ _ _ _ =>
        simp only [DlfSummary.evalItemsTagged]; split_ifs
        · exact ih
        · exact List.mem_append_right _ ih

private theorem evalItemsTagged_mem_loop_copies {t d lsite lp k : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pathPfx : List Nat} {iters : List (Nat × Nat)} {lg trips th : SymTerm} {body : List SyncItemSummary}
    {cp : List (SyncActTag × SyncAct × ℤ)} :
    ∀ {items : List SyncItemSummary},
      SyncItemSummary.loop d lsite lp lg trips th body ∈ items →
      evalInt (iterListEnv env iters) M₀ lg = some 1 →
      k < ((evalInt (iterListEnv env iters) M₀ trips).getD (0 : ℤ)).toNat →
      cp ∈ (DlfSummary.evalItemsTagged t env M₀ (pathPfx ++ [lp]) ((d, k) :: iters) body).2 →
      cp ∈ (DlfSummary.evalItemsTagged t env M₀ pathPfx iters items).2
  | [], h, _, _, _ => by cases h
  | item :: rest, h, hlg, hk, hcp => by
    rcases List.mem_cons.mp h with rfl | hrest
    · simp only [DlfSummary.evalItemsTagged]
      have hne : (evalInt (iterListEnv env iters) M₀ lg != some 1) = false := by simp [hlg]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      apply List.mem_append_left
      have hfold : ∀ (m : Nat), k < m →
          cp ∈ ((List.range m).foldl (init := ([], [])) fun (aA, cA) j =>
            let (bA, bC) := DlfSummary.evalItemsTagged t env M₀ (pathPfx ++ [lp]) ((d, j) :: iters) body
            (aA ++ bA, cA ++ bC)).2 := by
        intro m
        induction m with
        | zero => intro hk0; omega
        | succ m' ihm =>
          intro hkm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
          · exact List.mem_append_left _ (ihm hlt)
          · exact List.mem_append_right _ hcp
      exact hfold _ hk
    · have ih := evalItemsTagged_mem_loop_copies hrest hlg hk hcp
      cases item with
      | op _ _ _ op' _ =>
        cases op' <;> (simp only [DlfSummary.evalItemsTagged]; try split_ifs) <;>
          first | exact ih | exact List.mem_append_right _ ih
      | loop _ _ _ _ _ _ _ =>
        simp only [DlfSummary.evalItemsTagged]; split_ifs
        · exact ih
        · exact List.mem_append_right _ ih

/-! ## 2. General Outer-Loop Leading-Barrier Dichotomy & Inner `notLast1` -/

/-- General per-launch outer-loop ordering hypothesis:
at every valid launch under `Safe`, either `tr0` executes at most 1 iteration (`≤ 1`), or whenever
the outer body condition `gBody` holds at outer iteration `k₀`, the leading barrier guard `gLead`
holds at `k₀`. -/
def OuterLeadOrderValid (S : DrfSummary) (ms : MemSpec 𝕜) (params : List Param) (binding : Binding)
    (Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop) (gBody tr0 gLead : SymTerm) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz)
    (cuts : CutVal) (cid : Dim3),
    Safe L M₀ sz → S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
    (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
    S.sync.CutValSatisfies L M₀ cuts →
    cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
    ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0).getD (0 : ℤ)).toNat ≤ 1 ∨
    ∀ k₀, evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ gBody = some 1 →
      evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ gLead = some 1

/-- Check that `tr0 = mkGridStrideTrips lkOff sh` and `gLead = gBody ∧ mkNotParamBoolZero detOff`. -/
def checkOuterLeadIsGridStride (detOff lkOff sh : Nat) (gBody tr0 gLead : SymTerm) : Bool :=
  decide (1 ≤ sh ∧ sh ≤ 16) &&
  symTermEq tr0 (DrfSummary.mkGridStrideTrips lkOff sh) &&
  symTermEq gLead (.app2 (.pbin .and) gBody (DrfSummary.mkNotParamBoolZero detOff))

/-- General discharge of `OuterLeadOrderValid` for any grid-stride outer loop gated by a boolean
param `detOff` and tiled length `lkOff` with block shift `sh` (zero kernel specialization). -/
theorem outerLeadOrderValid_of_gridStride {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {detOff lkOff sh : Nat} {gBody tr0 gLead : SymTerm}
    (hchk : checkOuterLeadIsGridStride detOff lkOff sh gBody tr0 gLead = true)
    (hgrid : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz),
      Safe L M₀ sz →
      S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
      (∃ zDet : ℤ, MemRead.load L.param detOff .w8 = some (.int zDet) ∧ zDet % 256 ≠ 0) ∨
      (∃ zLk : ℤ, MemRead.load L.param lkOff .w32 = some (.int zLk) ∧
        0 ≤ toSigned .w32 zLk ∧ toSigned .w32 zLk < 2147483648 ∧
        (L.nctaid.x : ℤ) = (toSigned .w32 zLk + (((2 ^ sh : Nat) : ℤ) - 1)) / ((2 ^ sh : Nat) : ℤ))) :
    OuterLeadOrderValid S ms params binding Safe gBody tr0 gLead := by
  unfold checkOuterLeadIsGridStride at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, symTermEq_iff] at hchk
  obtain ⟨⟨⟨hsh_lo, hsh_hi⟩, rfl⟩, rfl⟩ := hchk
  intro L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
  by_cases hle1 : ((evalInt (cutThreadEnv cuts L cid 0) M₀ (DrfSummary.mkGridStrideTrips lkOff sh)).getD (0 : ℤ)).toNat ≤ 1
  · exact Or.inl hle1
  · right
    have hn2 : 2 ≤ ((evalInt (cutThreadEnv cuts L cid 0) M₀ (DrfSummary.mkGridStrideTrips lkOff sh)).getD (0 : ℤ)).toNat := by omega
    cases htr : evalInt (cutThreadEnv cuts L cid 0) M₀ (DrfSummary.mkGridStrideTrips lkOff sh) with
    | none => simp [htr] at hn2
    | some n =>
      rw [htr] at hn2; simp only [Option.getD_some] at hn2
      let lpDummy : LoopEpochPlacement :=
        { loopId := 0, depth := 0, trips := DrfSummary.mkGridStrideTrips lkOff sh,
          startSubEpoch := 0, doneSubEpoch := 0, totalLoopBars := 0, orderInBody := 0,
          leadingBarGuard? := some (DrfSummary.mkNotParamBoolZero detOff) }
      let dummyAcc : SharedAccessSummary :=
        { id := 0, site := 0, group := 0, write := false, async := false, engine := false,
          atomic := false, morallyStrong := false, guard := .const 1, addr := .const 0,
          bytes := 1, parts := 1, values := [], iters := [],
          epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0,
                     loopChain := [lpDummy], beforeLoops := [], afterLoops := [] },
          syncPath := [], syncOrder := 0 }
      let dummyS : DrfSummary := { S with ntid := 1, sharedAccesses := [dummyAcc] }
      have hchkD : DrfSummary.checkLeadBarIsGridStride detOff lkOff sh dummyS = true := by
        simp [DrfSummary.checkLeadBarIsGridStride, dummyS, dummyAcc, lpDummy, hsh_lo, hsh_hi,
          (symTermEq_iff _ _).mpr rfl]
      have hlv := DrfSummary.leadBarValid_of_gridStride (S := dummyS) (ms := ms)
        (params := params) (binding := binding) (Safe := Safe) hchkD hgrid
      have hdetHolds := hlv L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
        dummyAcc (by simp [dummyS]) 0 [] (by change 0 < 1; decide) (by simp [DrfSummary.ValidIters, dummyAcc]) lpDummy (by simp [dummyAcc])
        (DrfSummary.mkNotParamBoolZero detOff) n rfl
        (by rw [iterListEnv_nil]; exact htr) (by omega)
      intro k₀ hgb
      let env := iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]
      have hdtV : (DrfSummary.mkNotParamBoolZero detOff).evalVal env M₀ = some (.int 1) := by
        have h1 : (DrfSummary.mkNotParamBoolZero detOff).evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int 1) := by
          unfold HoldsIn at hdetHolds
          rw [iterListEnv_nil] at hdetHolds; exact hdetHolds
        have hnoI : noIterVar (DrfSummary.mkNotParamBoolZero detOff) = true := by
          simp [DrfSummary.mkNotParamBoolZero, noIterVar]
        have heq := evalInt_noIterVar (env := cutThreadEnv cuts L cid 0) M₀ [(0, k₀)] hnoI
        unfold evalInt at heq; rw [h1] at heq
        cases hv : (DrfSummary.mkNotParamBoolZero detOff).evalVal env M₀ with
        | none => rw [hv] at heq; cases heq
        | some v =>
          rw [hv] at heq; cases v with
          | int z => simp only [Option.bind_some, Option.some.injEq] at heq; subst heq; rfl
          | _ => simp at heq
      have hgbV : gBody.evalVal env M₀ = some (.int 1) := by
        unfold evalInt at hgb; cases h : gBody.evalVal env M₀ with
        | none => rw [h] at hgb; cases hgb
        | some v => rw [h] at hgb; cases v with | int z => simp at hgb; subst hgb; rfl | _ => cases hgb
      unfold evalInt
      dsimp only [env] at hgbV hdtV
      simp [SymTerm.evalVal, hgbV, hdtV, Fn2.evalVal, Fn2.isData, Fn2.eval]

/-- Match `¬ setp.lt.s32 (add.s32 a (mulLo.s32 (iter 1) (-1))) 1`. -/
def matchNotLtAddMulNeg1Iter1 : SymTerm → Option SymTerm
  | .app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) a
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1)))) (.const 1)) =>
    some a
  | _ => none

/-- Match `¬ setp.eq.s32 (add.s32 a (mulLo.s32 (iter 1) (-1))) 0` or its constant-shifted form
`¬ setp.eq.s32 (add.s32 (add.s32 a (mulLo.s32 (iter 1) (-1))) c₁) c₂` with `toSigned .w32 (c₁ % 2^32) = toSigned .w32 c₂`
(both sound for `iter 1 + 1 < tr1` when `0 ≤ toSigned .w32 a`). -/
def matchNotEq0AddMulNeg1Iter1 : SymTerm → Option SymTerm
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) a
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1)))) (.const 0)) =>
    some a
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) a
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1))))
        (.const c₁)) (.const c₂)) =>
    if toSigned .w32 (c₁ % 4294967296) == toSigned .w32 c₂ then some a else none
  | _ => none

/-- Match inner-loop trip count `add.s64 (max.s64 0 (cvt.s64.s32 a)) 1` and return `a`. -/
def matchInnerTripsBase : SymTerm → Option SymTerm
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
        (.app1 (.cvt true .w32 false .w64 .w64) a))
      (.const 1) =>
    if noIterOrPartVar a && isW32IntRootTerm a then some a else none
  | _ => none

/-- Check that `g` implies `iter 1 + 1 < tr1` where `tr1 = max.s64(0, cvt.s64.s32 a) + 1`.
When `allowNotEq0 = true`, also accepts `a - iter 1 ≠ 0` (justified by `0 ≤ toSigned .w32 a`). -/
def checkInnerNotLastIter (g tr1 : SymTerm) (allowNotEq0 : Bool := false) : Bool :=
  match matchInnerTripsBase tr1 with
  | some a =>
    (guardConjuncts g).any fun c =>
      (match matchNotLtAddMulNeg1Iter1 c with
       | some a' => symTermEq a a'
       | none => false) ||
      (allowNotEq0 &&
       match matchNotEq0AddMulNeg1Iter1 c with
       | some a' => symTermEq a a'
       | none => false)
  | none => false

private theorem toSigned_w32_eq_n (x : ℤ) :
    toSigned .w32 x = if 2147483648 ≤ x then x - 4294967296 else x := rfl

private theorem toSigned_w64_eq_n (x : ℤ) :
    toSigned .w64 x = if 9223372036854775808 ≤ x then x - 18446744073709551616 else x := rfl

private theorem toSigned_w32_mod_self_n (x : ℤ) :
    toSigned .w32 x % 4294967296 = x % 4294967296 := by
  rw [toSigned_w32_eq_n]; split_ifs
  · exact Int.sub_emod_right _ _
  · rfl

private theorem evalVal_isW32IntRootTerm_n {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {e : SymTerm} {v : Val 𝕜} (h : isW32IntRootTerm e = true) (hev : e.evalVal env M₀ = some v) :
    ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 4294967296 :=
  evalVal_isW32IntRootTerm h hev

/-- General proof obligation certifying that whenever `gBody` holds at outer iteration `k₀`,
the inner loop trip-count base term `base` evaluates to an integer (`Val.int`) on thread 0
(and when `needNonneg = true`, satisfies `0 ≤ toSigned .w32 z`).
Since `tr1 = add.s64 (max.s64 0 (cvt.s64.s32 base)) 1`, this immediately implies `tr1 ≥ 1`. -/
def InnerBaseIntValid (S : DrfSummary) (ms : MemSpec 𝕜)
    (params : List Param) (binding : Binding)
    (Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop)
    (gBody base : SymTerm) (needNonneg : Bool := false) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz) (cuts : CutVal) (cid : Dim3),
    Safe L M₀ sz →
    S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
    (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
    S.sync.CutValSatisfies L M₀ cuts →
    cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
    ∀ k₀ : Nat, evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ gBody = some 1 →
      ∃ z : ℤ, base.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int z) ∧
        (needNonneg = true → 0 ≤ toSigned .w32 z)

/-- General soundness lemma: prove `InnerBaseIntValid` (with `needNonneg = false`) by checking `base` is a total integer
expression from `guardSetpIntLeavesWithParams intParams gBody`, given that every `(off, w) ∈ intParams`
is an integer cell in `L.param`. -/
theorem innerBaseIntValid_of_intParams {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {intParams : List (Nat × Width)} {gBody base : SymTerm}
    (hchk : isTotalIntFrom (guardSetpIntLeavesWithParams intParams gBody) base = true)
    (hnoBase : noIterOrPartVar base = true)
    (hParams : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz),
      Safe L M₀ sz → S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
      ∀ p ∈ intParams, ∃ z : ℤ, MemRead.load L.param p.1 p.2 = some (.int z)) :
    InnerBaseIntValid S ms params binding Safe gBody base false := by
  intro L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre _ _ k₀ hgb
  have hp : ∀ p ∈ intParams, ∃ z : ℤ, iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)] (.param p.1 p.2) = some (.int z) :=
    fun p hpM => hParams L M₀ sz s inp hSafe hL hM hSpec hpre p hpM
  have hl := evalVal_guardSetpIntLeavesWithParams hp hgb
  obtain ⟨z, hz⟩ := evalVal_isTotalIntFrom hl hchk
  have heq : base.evalVal (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ =
      base.evalVal (cutThreadEnv cuts L cid 0) M₀ :=
    evalVal_noIterOrPartVar (fun v h1 _ => by
      cases v with
      | iter d => exact absurd rfl (h1 d)
      | _ => rfl) hnoBase
  rw [heq] at hz
  exact ⟨z, hz, fun h => by cases h⟩

/-- Recognize 32-bit signed ceiling-division-by-power-of-two minus one:
`((x + (2^sh - 1)) + ((x + (2^sh - 1)) >>_s 31 >>_u (32 - sh))) >>_s sh + 4294967295`. -/
def matchCdivPow2Sub1 (sh : Nat) (base : SymTerm) : Option SymTerm :=
  if sh == 0 || sh ≥ 31 then none
  else
    let kMinus1 : ℤ := (2 ^ sh : Nat) - 1
    let shrHi : ℤ := (32 - sh : Nat)
    let shZ : ℤ := (sh : Nat)
    match base with
    | .app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) x (.const c1))
            (.app2 (.shr { basic := .u, width := .w32 })
              (.app2 (.shr { basic := .s, width := .w32 })
                (.app2 (.ibin .add { basic := .s, width := .w32 }) x' (.const c2))
                (.const 31))
              (.const c3)))
          (.const c4))
        (.const 4294967295) =>
      if c1 == kMinus1 && c2 == kMinus1 && c3 == shrHi && c4 == shZ && symTermEq x x' then
        some x
      else none
    | _ => none

private theorem evalVal_cdivPow2Sub1_nonneg {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {sh : Nat} {base x : SymTerm} {zx : ℤ}
    (hm : matchCdivPow2Sub1 sh base = some x)
    (hx : x.evalVal env M₀ = some (.int zx))
    (hxr : 0 ≤ zx ∧ zx < 4294967296)
    (hlo : 1 ≤ toSigned .w32 zx)
    (hhi : toSigned .w32 zx + ((2 ^ sh : Nat) - 1) < 2147483648) :
    ∃ zb : ℤ, base.evalVal env M₀ = some (.int zb) ∧ 0 ≤ toSigned .w32 zb := by
  unfold matchCdivPow2Sub1 at hm
  split_ifs at hm with hbad
  dsimp only at hm
  split at hm <;> try cases hm
  rename_i x1 c1 x2 c2 c3 c4
  split_ifs at hm with hcond
  injection hm with hxeq; subst hxeq
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at hbad
  simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_iff] at hcond
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
  have hshPos : 0 < sh := by omega
  have hshLt : sh < 31 := hbad.2
  have hpowPos : (1 : ℤ) ≤ (2 ^ sh : Nat) := by
    have : 1 ≤ 2 ^ sh := Nat.one_le_two_pow; exact_mod_cast this
  have hzxEq : toSigned .w32 zx = zx := by
    unfold toSigned at hlo ⊢; simp only [Width.bits] at hlo ⊢; split_ifs at hlo ⊢ <;> omega
  have hzxLo : 1 ≤ zx := by omega
  have hzxHi : zx + ((2 ^ sh : Nat) - 1) < 2147483648 := by omega
  set s : ℤ := zx + ((2 ^ sh : Nat) - 1)
  have hsRng : (2 ^ sh : Nat) ≤ s ∧ s < 2147483648 := by omega
  have hM32 : (2 ^ Width.w32.bits : ℤ) = 4294967296 := by norm_num [Width.bits]
  have hsMod : s % 4294967296 = s := Int.emod_eq_of_lt (by omega) (by omega)
  have hevS : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) x1 (.const ((2 ^ sh : Nat) - 1))).evalVal env M₀ =
      some (.int s) := by
    have htsK : toSigned .w32 ((2 ^ sh : Nat) - 1) = (2 ^ sh : Nat) - 1 := by
      have hlt2 : (2 ^ sh : Nat) < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) hshLt
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    simp only [SymTerm.evalVal, hx, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq, hzxEq, htsK]
    exact hsMod
  have htsS : toSigned .w32 s = s := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  have hts0 : toSigned .w32 0 = 0 := by decide
  have hshr31 : (SymTerm.app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) x1 (.const ((2 ^ sh : Nat) - 1)))
      (.const 31)).evalVal env M₀ = some (.int 0) := by
    rw [SymTerm.evalVal, hevS]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq, htsS]
    have hdiv : s / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by norm_num; omega)
    have hmin : min ((31 : ℤ).toNat) 32 = 31 := by decide
    rw [hmin, hdiv]; simp
  have hshrU : (SymTerm.app2 (.shr { basic := .u, width := .w32 })
      (.app2 (.shr { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) x1 (.const ((2 ^ sh : Nat) - 1)))
        (.const 31))
      (.const ((32 - sh : Nat) : ℤ))).evalVal env M₀ = some (.int 0) := by
    rw [SymTerm.evalVal, hshr31]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
    simp
  have hadd0 : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) x1 (.const ((2 ^ sh : Nat) - 1)))
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 }) x1 (.const ((2 ^ sh : Nat) - 1)))
          (.const 31))
        (.const ((32 - sh : Nat) : ℤ)))).evalVal env M₀ = some (.int s) := by
    rw [SymTerm.evalVal, hevS, hshrU]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq, htsS, hts0]
    simpa using hsMod
  set q : ℤ := s / (2 ^ sh : ℤ)
  have hpowPos' : (0 : ℤ) < (2 ^ sh : ℤ) := by positivity
  have hqGe1 : 1 ≤ q := by
    have hle : (2 ^ sh : ℤ) ≤ s := by exact_mod_cast hsRng.1
    exact (Int.le_ediv_iff_mul_le hpowPos').mpr (by omega)
  have hqLt : q < 2147483648 := by
    have hle : q ≤ s := Int.ediv_le_self (2 ^ sh) (by omega)
    omega
  have hqMod : q % 4294967296 = q := Int.emod_eq_of_lt (by omega) (by omega)
  have hshrSh : (SymTerm.app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) x1 (.const ((2 ^ sh : Nat) - 1)))
        (.app2 (.shr { basic := .u, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) x1 (.const ((2 ^ sh : Nat) - 1)))
            (.const 31))
          (.const ((32 - sh : Nat) : ℤ))))
      (.const (sh : ℤ))).evalVal env M₀ = some (.int q) := by
    rw [SymTerm.evalVal, hadd0]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq, htsS]
    have hmin : min ((sh : ℤ).toNat) 32 = sh := by omega
    rw [hmin]
    exact hqMod
  have htsQ : toSigned .w32 q = q := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  have htsNeg1 : toSigned .w32 4294967295 = -1 := by decide
  refine ⟨q - 1, ?_, ?_⟩
  · rw [SymTerm.evalVal, hshrSh]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq, htsQ, htsNeg1]
    have hrew : q + -1 = q - 1 := by ring
    rw [hrew]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · unfold toSigned; simp only [Width.bits]; split_ifs <;> omega

/-- General soundness lemma: prove `InnerBaseIntValid` (with `needNonneg = true` or `false`) when
`base = cdiv(param paramOff .w32, 2^sh) - 1` and `Safe`/`Pre` guarantee `1 ≤ param ≤ 2^31 - 2^sh`. -/
theorem innerBaseIntValid_of_posParamCdivSub1 {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {sh paramOff : Nat} {gBody base : SymTerm} {needNonneg : Bool}
    (hchk : matchCdivPow2Sub1 sh base = some (.var (.param paramOff .w32)))
    (hcond : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz),
      Safe L M₀ sz → S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
      ∃ z : ℤ, MemRead.load L.param paramOff .w32 = some (.int z) ∧
        1 ≤ toSigned .w32 z ∧ toSigned .w32 z + ((2 ^ sh : Nat) - 1) < 2147483648) :
    InnerBaseIntValid S ms params binding Safe gBody base needNonneg := by
  intro L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre _ _ _ _
  obtain ⟨z, hz_ld, hlo, hhi⟩ := hcond L M₀ sz s inp hSafe hL hM hSpec hpre
  have hzr : 0 ≤ z ∧ z < 4294967296 := by
    have hr := hL.2.2.2.2.2 paramOff .w32 z hz_ld
    simpa [Width.bits] using hr
  obtain ⟨zb, hzb, hzbNn⟩ := evalVal_cdivPow2Sub1_nonneg (env := cutThreadEnv cuts L cid 0) (M₀ := M₀)
    hchk hz_ld hzr hlo hhi
  exact ⟨zb, hzb, fun _ => hzbNn⟩

private theorem evalVal_byteOff4CtaY_n {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {off : SymTerm} {cy : Nat}
    (hoff : DrfSummary.isByteOff4CtaY off = true)
    (hcy : env (.sreg .ctaidY) = some (.int cy))
    (hcy_lt : cy < 4294967296) :
    off.evalVal env M₀ = some (.int (4 * (cy : ℤ))) := by
  unfold DrfSummary.isByteOff4CtaY at hoff
  split at hoff
  · simp only [SymTerm.evalVal, hcy, Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      false_and, ↓reduceIte, Fn1.eval, Width.bits, Fn2.evalVal, Fn2.isData, Fn2.eval,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    have hmod32 : (cy : ℤ) % 2 ^ 32 = (cy : ℤ) := Int.emod_eq_of_lt (by omega) (by norm_num; omega)
    rw [hmod32, show min ((2 : ℤ).toNat) 64 = 2 by decide]
    have hmod64 : ((cy : ℤ) % 2 ^ 64) = (cy : ℤ) := Int.emod_eq_of_lt (by omega) (by norm_num; omega)
    simp only [hmod64]
    rw [show (cy : ℤ) * 2 ^ 2 = 4 * (cy : ℤ) by ring]
    exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
  · simp only [SymTerm.evalVal, hcy, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ↓reduceIte, Fn2.eval, ITy.read, reduceCtorEq, Width.bits, Option.map_some,
      Option.some.injEq, Val.int.injEq]
    rw [show (cy : ℤ) * 4 = 4 * (cy : ℤ) by ring]
    exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
  · simp at hoff

/-- Check `base = cdiv(x, 2^sh) - 1` where `x` is a varlen sequence-length term (`DrfSummary.isVarlenSeqlenQTerm`)
and `gBody` implies `setp.gt.s32 x 0`. -/
def checkBaseIsVarlenCdivSub1 (sh cuOff lqOff : Nat) (bound : ℤ) (gBody base : SymTerm) : Bool :=
  decide (0 ≤ bound ∧ bound + ((2 ^ sh : Nat) - 1) < 2147483648) &&
  match matchCdivPow2Sub1 sh base with
  | some x =>
    DrfSummary.isVarlenSeqlenQTerm cuOff lqOff x &&
    noIterOrPartVar x &&
    guardImplies gBody (.app2 (.setp .gt { basic := .s, width := .w32 }) x (.const 0))
  | none => false

/-- General soundness lemma: prove `InnerBaseIntValid` (with `needNonneg = true` or `false`) when
`base = cdiv(x, 2^sh) - 1` for a varlen/padded sequence-length term `x` with `gBody → (x > 0)`
and `Pre`/`Safe` bounding `x ≤ bound < 2^31 - (2^sh - 1)`. -/
theorem innerBaseIntValid_of_varlenCdivSub1 {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {sh cuOff lqOff : Nat} {bound : ℤ} {gBody base : SymTerm} {needNonneg : Bool}
    (hchk : checkBaseIsVarlenCdivSub1 sh cuOff lqOff bound gBody base = true)
    (hcond : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz) (cid : Dim3),
      Safe L M₀ sz →
      S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
      cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
      ∃ zCu : ℤ, MemRead.load L.param cuOff .w64 = some (.int zCu) ∧
        (if zCu = 0 then
          ∃ zLq : ℤ, MemRead.load L.param lqOff .w32 = some (.int zLq) ∧ toSigned .w32 zLq ≤ bound
        else
          zCu + 4 * (cid.y : ℤ) + 4 < 18446744073709551616 ∧
          ∃ z0 z1 : ℤ,
            MemRead.load M₀ (zCu + 4 * (cid.y : ℤ)).toNat .w32 = some (.int z0) ∧
            MemRead.load M₀ (zCu + 4 * (cid.y : ℤ) + 4).toNat .w32 = some (.int z1) ∧
            0 ≤ toSigned .w32 z1 - toSigned .w32 z0 ∧
            toSigned .w32 z1 - toSigned .w32 z0 ≤ bound)) :
    InnerBaseIntValid S ms params binding Safe gBody base needNonneg := by
  unfold checkBaseIsVarlenCdivSub1 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hb0, hbHi⟩, hmatch⟩ := hchk
  cases hm : matchCdivPow2Sub1 sh base with
  | none => rw [hm] at hmatch; cases hmatch
  | some x =>
    rw [hm] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨⟨hvarlen, hnoX⟩, himpGt⟩ := hmatch
    intro L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre _ hcid k₀ hgb
    obtain ⟨zCu, hcu_ld, hbranch⟩ := hcond L M₀ sz s inp cid hSafe hL hM hSpec hpre hcid
    have hcu_rng : 0 ≤ zCu ∧ zCu < 18446744073709551616 := by
      have hr := hL.2.2.2.2.2 cuOff .w64 zCu hcu_ld
      simpa [Width.bits] using hr
    have hcy_lt : cid.y < 4294967296 := by
      have := hL.2.2.2.1; omega
    set env0 := cutThreadEnv cuts L cid 0
    have henv_cu : env0 (.param cuOff .w64) = some (.int zCu) := hcu_ld
    have henv_cy : env0 (.sreg .ctaidY) = some (.int cid.y) := rfl
    have hM64 : (2 ^ Width.w64.bits : ℤ) = 18446744073709551616 := by norm_num [Width.bits]
    -- Evaluate `x` in `env0` and show `0 ≤ zx < 2^32 ∧ toSigned .w32 zx ≤ bound`
    have hxEval : ∃ zx : ℤ, x.evalVal env0 M₀ = some (.int zx) ∧
        0 ≤ zx ∧ zx < 4294967296 ∧ toSigned .w32 zx ≤ bound := by
      unfold DrfSummary.isVarlenSeqlenQTerm at hvarlen
      split at hvarlen
      swap; · simp at hvarlen
      rename_i cu1 cu2 off1 cu3 cu4 off2 lq
      simp only [Bool.and_eq_true, beq_iff_eq] at hvarlen
      obtain ⟨⟨⟨⟨⟨⟨hcu1, hcu2⟩, hcu3⟩, hcu4⟩, hlq⟩, hoff1⟩, hoff2⟩ := hvarlen
      subst cu1 cu2 cu3 cu4 lq
      have hts0_64 : toSigned .w64 0 = 0 := by decide
      have hne_ev : (SymTerm.app2 (.setp .ne ⟨.s, .w64⟩) (.var (.param cuOff .w64)) (.const 0)).evalVal env0 M₀ =
          some (.int (if zCu = 0 then 0 else 1)) := by
        simp only [SymTerm.evalVal, henv_cu, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
          ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read, decide_eq_true_eq, Option.map_some, Option.some.injEq, Val.int.injEq]
        rw [hts0_64]
        have hts_z0 : toSigned .w64 zCu = 0 ↔ zCu = 0 := by
          unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
        by_cases hz : zCu = 0
        · subst hz; simp [hts0_64]
        · have hne : toSigned .w64 zCu ≠ 0 := mt hts_z0.mp hz
          simp [hz, hne]
      by_cases hz : zCu = 0
      · simp only [hz, ↓reduceIte] at hbranch hne_ev
        obtain ⟨zLq, hlq_ld, hlq_le⟩ := hbranch
        have hlq_rng : 0 ≤ zLq ∧ zLq < 4294967296 := by
          have hr := hL.2.2.2.2.2 lqOff .w32 zLq hlq_ld
          simpa [Width.bits] using hr
        refine ⟨zLq, ?_, hlq_rng.1, hlq_rng.2, hlq_le⟩
        rw [SymTerm.evalVal, hne_ev]
        simp only [Option.bind_eq_bind, Option.bind_some, show (Val.int 0 : Val 𝕜) = Val.int 1 ↔ False by simp, ↓reduceIte]
        exact hlq_ld
      · simp only [hz, ↓reduceIte] at hbranch hne_ev
        obtain ⟨hnoWrap, z0, z1, hz0_ld, hz1_ld, hdiff_nn, hdiff_le⟩ := hbranch
        have hz0_rng : 0 ≤ z0 ∧ z0 < 4294967296 := by
          have hr := hM _ .w32 z0 hz0_ld; simpa [Width.bits] using hr
        have hz1_rng : 0 ≤ z1 ∧ z1 < 4294967296 := by
          have hr := hM _ .w32 z1 hz1_ld; simpa [Width.bits] using hr
        have hoff1_ev := evalVal_byteOff4CtaY_n (M₀ := M₀) hoff1 henv_cy hcy_lt
        have hoff2_ev := evalVal_byteOff4CtaY_n (M₀ := M₀) hoff2 henv_cy hcy_lt
        have hadd64 : ∀ a b : ℤ, (toSigned .w64 a + toSigned .w64 b) % (2 ^ 64 : ℤ) = (a + b) % (2 ^ 64 : ℤ) := fun a b => by
          have ha : toSigned .w64 a % (2 ^ 64 : ℤ) = a % (2 ^ 64 : ℤ) := by
            rw [toSigned_w64_eq_n, show (2 ^ 64 : ℤ) = 18446744073709551616 by norm_num]
            split_ifs
            · exact Int.sub_emod_right _ _
            · rfl
          have hb : toSigned .w64 b % (2 ^ 64 : ℤ) = b % (2 ^ 64 : ℤ) := by
            rw [toSigned_w64_eq_n, show (2 ^ 64 : ℤ) = 18446744073709551616 by norm_num]
            split_ifs
            · exact Int.sub_emod_right _ _
            · rfl
          rw [Int.add_emod, ha, hb, ← Int.add_emod]
        have hptr1 : (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param cuOff .w64)) off1).evalVal env0 M₀ =
            some (.int (zCu + 4 * (cid.y : ℤ))) := by
          rw [SymTerm.evalVal]; change (env0 (.param cuOff .w64)).bind _ = _
          rw [henv_cu, Option.bind_some, hoff1_ev]
          simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
            Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
          rw [hadd64]
          exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
        have hptr2 : (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param cuOff .w64)) off2).evalVal env0 M₀ =
            some (.int (zCu + 4 * (cid.y : ℤ))) := by
          rw [SymTerm.evalVal]; change (env0 (.param cuOff .w64)).bind _ = _
          rw [henv_cu, Option.bind_some, hoff2_ev]
          simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
            Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
          rw [hadd64]
          exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
        have hptr4 : (SymTerm.app2 (.ibin .add ⟨.b, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param cuOff .w64)) off1) (.const 4)).evalVal env0 M₀ =
            some (.int (zCu + 4 * (cid.y : ℤ) + 4)) := by
          rw [SymTerm.evalVal, hptr1]
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
            Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
          have hnnCu := hcu_rng.1
          exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
        have heq_ev : (SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param cuOff .w64)) (.const 0)).evalVal env0 M₀ =
            some (.int 0) := by
          simp only [SymTerm.evalVal, henv_cu, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
            ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read, decide_eq_true_eq, Option.map_some, Option.some.injEq, Val.int.injEq]
          have hts_ne : toSigned .w64 zCu ≠ 0 := by
            unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
          simp [hts0_64, hts_ne]
        have hld0 : (SymTerm.app1 (.initCell .w32)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param cuOff .w64)) off2)).evalVal env0 M₀ = some (.int z0) := by
          rw [SymTerm.evalVal, hptr2]
          simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal]
          have hnn0 : 0 ≤ zCu + 4 * (cid.y : ℤ) := by omega
          simp only [hnn0, ↓reduceIte]
          exact hz0_ld
        have hld1 : (SymTerm.app1 (.initCell .w32)
            (.app2 (.ibin .add ⟨.b, .w64⟩)
              (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param cuOff .w64)) off1) (.const 4))).evalVal env0 M₀ = some (.int z1) := by
          rw [SymTerm.evalVal, hptr4]
          simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal]
          have hnn1 : 0 ≤ zCu + 4 * (cid.y : ℤ) + 4 := by omega
          simp only [hnn1, ↓reduceIte]
          exact hz1_ld
        have hdiff_mod : (toSigned .w32 z1 - toSigned .w32 z0) % (2 ^ 32 : ℤ) = toSigned .w32 z1 - toSigned .w32 z0 := by
          have hpow : (1 : ℤ) ≤ (2 ^ sh : Nat) := by exact_mod_cast Nat.one_le_two_pow
          exact Int.emod_eq_of_lt hdiff_nn (by omega)
        set d : ℤ := toSigned .w32 z1 - toSigned .w32 z0
        have hpow : (1 : ℤ) ≤ (2 ^ sh : Nat) := by exact_mod_cast Nat.one_le_two_pow
        refine ⟨d, ?_, hdiff_nn, by omega, ?_⟩
        · rw [SymTerm.evalVal, hne_ev]
          simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
          rw [SymTerm.evalVal, hld1, Option.bind_eq_bind, Option.bind_some]
          rw [SymTerm.evalVal, heq_ev]
          simp only [Option.bind_eq_bind, Option.bind_some, show (Val.int 0 : Val 𝕜) = Val.int 1 ↔ False by simp, ↓reduceIte]
          rw [hld0, Option.bind_some]
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
            Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
          exact hdiff_mod
        · unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    obtain ⟨zx, hzxEv, hzxLo0, hzxHi0, hzxLe⟩ := hxEval
    -- Extract `1 ≤ toSigned .w32 zx` from `gBody → (x > 0)`
    have hgt1 := evalInt_guardImplies himpGt hgb
    have hxIter : x.evalVal (iterListEnv env0 [(0, k₀)]) M₀ = some (.int zx) := by
      rw [evalVal_noIterOrPartVar (env₂ := env0) (fun v h1 _ => by
        cases v with | iter d => exact absurd rfl (h1 d) | _ => rfl) hnoX]
      exact hzxEv
    have hzxPos : 1 ≤ toSigned .w32 zx := by
      unfold evalInt at hgt1
      rw [SymTerm.evalVal, hxIter] at hgt1
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
        Fn2.eval, Cmp.eval, ITy.read, Option.map_some, Option.some.injEq] at hgt1
      have hts0 : toSigned .w32 0 = 0 := by decide
      split_ifs at hgt1 with hc
      · simp only [decide_eq_true_eq, hts0] at hc; omega
      · cases hgt1
    obtain ⟨zb, hzb, hzbNn⟩ := evalVal_cdivPow2Sub1_nonneg (env := env0) (M₀ := M₀)
      hm hzxEv ⟨hzxLo0, hzxHi0⟩ hzxPos (by omega)
    exact ⟨zb, hzb, fun _ => hzbNn⟩

private theorem tripsPos_of_matchInnerTripsBase {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tr1 base : SymTerm} {z : ℤ}
    (hmb : matchInnerTripsBase tr1 = some base)
    (hb : base.evalVal env M₀ = some (.int z)) :
    0 < ((evalInt env M₀ tr1).getD (0 : ℤ)).toNat := by
  unfold matchInnerTripsBase at hmb
  split at hmb <;> try cases hmb
  rename_i a
  split_ifs at hmb with hcond
  injection hmb with h1; subst h1
  have hcvt : (SymTerm.app1 (.cvt true .w32 false .w64 .w64) a).evalVal env M₀ =
      some (.int (toSigned .w32 (z % 4294967296) % (2 : ℤ) ^ 64)) := by
    simp [SymTerm.evalVal, hb, Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits]
  set zc : ℤ := toSigned .w32 (z % 4294967296) % (2 : ℤ) ^ 64
  have hzcGe : 0 ≤ zc := Int.emod_nonneg _ (by decide)
  have hzcLt : zc < (2 : ℤ) ^ 64 := Int.emod_lt_of_pos _ (by decide)
  have hm : (SymTerm.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
      (.app1 (.cvt true .w32 false .w64 .w64) a)).evalVal env M₀ =
      some (.int (Max.max (0 : ℤ) (toSigned .w64 zc) % (2 : ℤ) ^ 64)) := by
    rw [SymTerm.evalVal, hcvt]
    simp [SymTerm.evalVal, Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits]
  have hts : toSigned .w64 zc < (2 : ℤ) ^ 63 := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  set m0 : ℤ := Max.max (0 : ℤ) (toSigned .w64 zc)
  have hm0Range : 0 ≤ m0 ∧ m0 < (2 : ℤ) ^ 63 := ⟨le_max_left _ _, max_lt (by decide) hts⟩
  have hmMod : m0 % (2 : ℤ) ^ 64 = m0 := Int.emod_eq_of_lt hm0Range.1 (by omega)
  have hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
        (.app1 (.cvt true .w32 false .w64 .w64) a)) (.const 1)).evalVal env M₀ =
      some (.int ((m0 + 1) % (2 : ℤ) ^ 64)) := by
    rw [SymTerm.evalVal, hm, hmMod]
    simp [SymTerm.evalVal, Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits]
    split_ifs <;> omega
  have haddMod : (m0 + 1) % (2 : ℤ) ^ 64 = m0 + 1 := Int.emod_eq_of_lt (by omega) (by omega)
  unfold evalInt; rw [hadd, haddMod]; simp only [Option.getD_some]; omega

/-- Soundness of `checkInnerNotLastIter`: proves BOTH `k₁ + 1 < nTr1` AND `1 ≤ toSigned .w32 base`
(the latter automatically justifying parity double-buffer intervals with zero extra `hpre`!). -/
private theorem iter1SuccLt_and_basePos_of_checkInnerNotLastIter
    {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p k₀ k₁ : Nat} {g tr1 base : SymTerm} {allowNotEq0 : Bool}
    (hg : evalInt (accessValEnv cuts L cid t p [(1, k₁), (0, k₀)]) M₀ g = some 1)
    (hbase : matchInnerTripsBase tr1 = some base)
    (hchk : checkInnerNotLastIter g tr1 allowNotEq0 = true)
    (hnn : allowNotEq0 = true → ∀ z : ℤ, base.evalVal (cutThreadEnv cuts L cid t) M₀ = some (.int z) → 0 ≤ toSigned .w32 z)
    (hk : k₁ < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat) :
    k₁ + 1 < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1).getD (0 : ℤ)).toNat ∧
    ∃ za : ℤ, base.evalVal (cutThreadEnv cuts L cid t) M₀ = some (.int za) ∧
      0 ≤ za ∧ za < 4294967296 ∧ 1 ≤ toSigned .w32 za := by
  unfold checkInnerNotLastIter at hchk
  rw [hbase] at hchk
  obtain ⟨c, hcM, hcOk⟩ := List.any_eq_true.mp hchk
  have htrShape : tr1 = .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
        (.app1 (.cvt true .w32 false .w64 .w64) base)) (.const 1) ∧
      noIterOrPartVar base = true ∧ isW32IntRootTerm base = true := by
    unfold matchInnerTripsBase at hbase
    split at hbase
    · split_ifs at hbase with hok
      injection hbase with heq; subst heq
      simp only [Bool.and_eq_true] at hok
      exact ⟨rfl, hok.1, hok.2⟩
    · cases hbase
  obtain ⟨rfl, hnoA, hra⟩ := htrShape
  have hc1 := evalInt_guardConjuncts hg _ hcM
  unfold evalInt at hc1
  set env₁ := accessValEnv cuts L cid t p [(1, k₁), (0, k₀)]
  set env₀ := cutThreadEnv cuts L cid t
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hcOk
  have hshape : (c = .app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) base
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1)))) (.const 1))) ∨
      (allowNotEq0 = true ∧
        (c = .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 }) base
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1)))) (.const 0)) ∨
         ∃ c₁ c₂ : ℤ, toSigned .w32 (c₁ % 4294967296) = toSigned .w32 c₂ ∧
          c = .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 })
              (.app2 (.ibin .add { basic := .s, width := .w32 }) base
                (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1))))
              (.const c₁)) (.const c₂)))) := by
    rcases hcOk with h1 | ⟨hallow, h2⟩
    · cases hm : matchNotLtAddMulNeg1Iter1 c with
      | none => rw [hm] at h1; cases h1
      | some a' =>
        rw [hm] at h1; have haE := (symTermEq_iff _ _).mp h1; subst haE
        left; unfold matchNotLtAddMulNeg1Iter1 at hm; split at hm <;> cases hm; rfl
    · cases hm : matchNotEq0AddMulNeg1Iter1 c with
      | none => rw [hm] at h2; cases h2
      | some a' =>
        rw [hm] at h2; have haE := (symTermEq_iff _ _).mp h2; subst haE
        right; refine ⟨hallow, ?_⟩
        unfold matchNotEq0AddMulNeg1Iter1 at hm
        split at hm
        · injection hm with hm; subst hm; exact Or.inl rfl
        · rename_i a₁ c₁ c₂
          split at hm
          · rename_i hce
            injection hm with hm; subst hm
            exact Or.inr ⟨c₁, c₂, beq_iff_eq.mp hce, rfl⟩
          · cases hm
        · cases hm
  have hbaseSome : ∃ va, base.evalVal env₁ M₀ = some va := by
    cases hva : base.evalVal env₁ M₀ with
    | some va => exact ⟨va, rfl⟩
    | none =>
      rcases hshape with rfl | ⟨_, rfl | ⟨_, _, _, rfl⟩⟩ <;> simp [SymTerm.evalVal, hva] at hc1
  obtain ⟨va, hva⟩ := hbaseSome
  obtain ⟨za, rfl, hza0, hza1⟩ := evalVal_isW32IntRootTerm_n hra hva
  have hva₀ : base.evalVal env₀ M₀ = some (.int za) := by
    rw [← hva]; symm
    exact evalVal_noIterOrPartVar (M₀ := M₀) (fun v h1 h2 => by
      cases v with | iter d => exact absurd rfl (h1 d) | accessPart => exact absurd rfl h2 | _ => rfl) hnoA
  set sA : ℤ := toSigned .w32 za
  have hsAR : -(2147483648 : ℤ) ≤ sA ∧ sA < 2147483648 := by
    dsimp only [sA]; rw [toSigned_w32_eq_n]; split_ifs <;> omega
  have hzaMod : za % 4294967296 = za := Int.emod_eq_of_lt hza0 hza1
  have hcvtA : (SymTerm.app1 (.cvt true .w32 false .w64 .w64) base).evalVal env₀ M₀ =
      some (.int (sA % 18446744073709551616)) := by
    simp only [SymTerm.evalVal, hva₀, Option.bind_eq_bind, Option.bind_some,
      Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      Option.map_some, Width.bits, Option.some.injEq, Val.int.injEq]
    change (toSigned .w32 (za % 4294967296) % 18446744073709551616) % 18446744073709551616 = sA % 18446744073709551616
    rw [hzaMod, Int.emod_emod]
  have htsA : toSigned .w64 (sA % 18446744073709551616) = sA := by
    rw [toSigned_w64_eq_n]
    by_cases h0 : 0 ≤ sA
    · rw [Int.emod_eq_of_lt h0 (by omega)]; split_ifs <;> omega
    · rw [show sA % 18446744073709551616 = sA + 18446744073709551616 by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]]
      split_ifs <;> omega
  set m0 : ℤ := Max.max (0 : ℤ) sA
  have hm0R : 0 ≤ m0 ∧ m0 < 2147483648 := ⟨le_max_left _ _, max_lt (by decide) hsAR.2⟩
  have hmaxEv : (SymTerm.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
      (.app1 (.cvt true .w32 false .w64 .w64) base)).evalVal env₀ M₀ = some (.int m0) := by
    rw [SymTerm.evalVal, hcvtA]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
      Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, htsA, Width.bits]
    rw [show toSigned .w64 0 = 0 by decide]
    exact congrArg (some ∘ Val.int) (Int.emod_eq_of_lt hm0R.1 (by omega))
  have htrEv : evalInt env₀ M₀
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
          (.app1 (.cvt true .w32 false .w64 .w64) base))
        (.const 1)) = some (m0 + 1) := by
    unfold evalInt; rw [SymTerm.evalVal, hmaxEv]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
      Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits]
    rw [show toSigned .w64 m0 = m0 by rw [toSigned_w64_eq_n]; split_ifs <;> omega,
        show toSigned .w64 1 = 1 by decide]
    exact congrArg some (Int.emod_eq_of_lt (by omega) (by omega))
  rw [htrEv] at hk ⊢; simp only [Option.getD_some] at hk ⊢
  have hiterEv : (SymTerm.var (.iter 1)).evalVal env₁ M₀ = some (.int (k₁ : ℤ)) := by
    simp [SymTerm.evalVal, env₁, accessValEnv]
  have hmulEv : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w32 })
      (.var (.iter 1)) (.const (-1))).evalVal env₁ M₀ =
      some (.int ((toSigned .w32 (k₁ : ℤ) * (-1)) % 4294967296)) := by
    rw [SymTerm.evalVal, hiterEv]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
      Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits]
    rw [show toSigned .w32 (-1) = -1 by decide]; rfl
  set mval : ℤ := (toSigned .w32 (k₁ : ℤ) * (-1)) % 4294967296
  set w : ℤ := (sA + toSigned .w32 mval) % 4294967296
  have haddEv : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) base
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
        (.var (.iter 1)) (.const (-1)))).evalVal env₁ M₀ = some (.int w) := by
    rw [SymTerm.evalVal, hva, hmulEv]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
      Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits]; rfl
  have hwMod : w % 4294967296 = (sA - (k₁ : ℤ)) % 4294967296 := by
    dsimp only [w]
    rw [Int.emod_emod, Int.add_emod, toSigned_w32_mod_self_n mval]
    dsimp only [mval]
    rw [Int.emod_emod, Int.mul_emod, toSigned_w32_mod_self_n (k₁ : ℤ), ← Int.mul_emod, ← Int.add_emod]
    congr 1; ring
  have hsuccLt : k₁ + 1 < (m0 + 1).toNat := by
    rcases hshape with rfl | ⟨hallow, hEqForm⟩
    · have hwGe1 : 1 ≤ toSigned .w32 w := by
        rw [SymTerm.evalVal, SymTerm.evalVal, haddEv] at hc1
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
          Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read,
          Fn1.evalVal, Fn1.isData, Fn1.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
          decide_eq_true_eq] at hc1
        rw [show toSigned .w32 1 = 1 by decide] at hc1
        split_ifs at hc1 <;> omega
      by_contra hge
      have hkEq : (k₁ : ℤ) = m0 := by omega
      by_cases hsA_pos : 0 < sA
      · have hkm : (k₁ : ℤ) = sA := by rw [hkEq]; exact max_eq_right (by omega)
        have hw0 : w = 0 := by
          have h1 : w % 4294967296 = 0 := by rw [hwMod, hkm, sub_self]; simp
          have h2 : w % 4294967296 = w := Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide))
            (Int.emod_lt_of_pos _ (by decide))
          rw [← h2]; exact h1
        rw [hw0, show toSigned .w32 0 = 0 by decide] at hwGe1; omega
      · have hk0 : (k₁ : ℤ) = 0 := by rw [hkEq]; exact max_eq_left (by omega)
        have hweq : w = za := by
          have h1 : w % 4294967296 = za % 4294967296 := by
            rw [hwMod, hk0, sub_zero, toSigned_w32_mod_self_n]
          have h2 : w % 4294967296 = w := Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide))
            (Int.emod_lt_of_pos _ (by decide))
          rw [← h2, h1, hzaMod]
        rw [hweq] at hwGe1; change 1 ≤ sA at hwGe1; omega
    · have hwNe0 : w ≠ 0 := by
        rcases hEqForm with rfl | ⟨c₁, c₂, hce, rfl⟩
        · intro hw0
          rw [SymTerm.evalVal, SymTerm.evalVal, haddEv, hw0] at hc1
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
            Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read,
            Fn1.evalVal, Fn1.isData, Fn1.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
            decide_eq_true_eq] at hc1
          simp at hc1
        · intro hw0
          have hadd1Ev : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 })
              (.app2 (.ibin .add { basic := .s, width := .w32 }) base
                (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1))))
              (.const c₁)).evalVal env₁ M₀ = some (.int (c₁ % 4294967296)) := by
            rw [SymTerm.evalVal, haddEv, hw0]
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
              Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
              ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
            rw [show (2 : ℤ) ^ 32 = 4294967296 by decide, show toSigned .w32 0 = 0 by decide,
                zero_add, toSigned_w32_mod_self_n]
          rw [SymTerm.evalVal, SymTerm.evalVal, hadd1Ev] at hc1
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
            Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval,
            ITy.read, Fn1.evalVal, Fn1.isData, Fn1.eval, Option.map_some,
            Option.some.injEq, Val.int.injEq, decide_eq_true_eq, hce] at hc1
          simp at hc1
      have hsAnn : 0 ≤ sA := hnn hallow za hva₀
      have hm0Eq : m0 = sA := max_eq_right hsAnn
      by_contra hge
      have hkm : (k₁ : ℤ) = sA := by omega
      have hw0 : w = 0 := by
        have h1 : w % 4294967296 = 0 := by rw [hwMod, hkm, sub_self]; simp
        have h2 : w % 4294967296 = w := Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide))
          (Int.emod_lt_of_pos _ (by decide))
        rw [← h2]; exact h1
      exact hwNe0 hw0
  have hsA1 : 1 ≤ sA := by
    have hm1 : 1 ≤ m0 := by omega
    by_contra hle0
    have : m0 = 0 := max_eq_left (by omega)
    omega
  exact ⟨hsuccLt, za, hva₀, hza0, hza1, hsA1⟩

/-! ## 3. General Parity-Aware Double-Buffer Intervals (`ParityIvGuide`) -/

/-- Match C's signed `base % 2 == 1` idiom:
`setp.eq.s32 (sub.s32 base (and.b32 (add.s32 base (shr.u32 base 31)) 4294967294)) 1`. -/
def isSignedMod2Eq1 (base : SymTerm) : SymTerm → Bool
  | .app2 (.setp .eq { basic := .s, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 }) b1
        (.app2 (.ibin .and { basic := .b, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 }) b2
            (.app2 (.shr { basic := .u, width := .w32 }) b3 (.const 31)))
          (.const 4294967294)))
      (.const 1) =>
    symTermEq b1 base && symTermEq b2 base && symTermEq b3 base
  | _ => false

/-- Match double-buffer read offset term `selp p stride 0`, where `p` is either
`selp ((iter 1 & 1) == 1) (!m) m` (with `m = isSignedMod2Eq1 base`, `sm_90`) or
`((base + iter 1 * (-1)) & 1) == 1` (`sm_100`). -/
def isParityBufOffset (base : SymTerm) (stride : Nat) : SymTerm → Bool
  | .app3 .selp
      (.app3 .selp
        (.app2 (.setp .eq { basic := .b, width := .w64 })
          (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.iter 1)) (.const 1))
          (.const 1))
        (.app1 .pnot m1) m2)
      (.const s) (.const 0) =>
    s == Int.ofNat stride && isSignedMod2Eq1 base m1 && isSignedMod2Eq1 base m2
  | .app3 .selp
      (.app2 (.setp .eq { basic := .b, width := .w32 })
        (.app2 (.ibin .and { basic := .b, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 }) b
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1))))
          (.const 1))
        (.const 1))
      (.const s) (.const 0) =>
    s == Int.ofNat stride && symTermEq b base
  | _ => false

/-- Match double-buffer flip offset `selp (((base + iter 1 * (-1)) & 1) == 1) (2^32 - stride) stride`. -/
def isParityFlipDelta (base : SymTerm) (stride : Nat) : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .b, width := .w32 })
        (.app2 (.ibin .and { basic := .b, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 }) b
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1))))
          (.const 1))
        (.const 1))
      (.const negS) (.const posS) =>
    symTermEq b base &&
    posS == Int.ofNat stride &&
    negS == (4294967296 - Int.ofNat stride)
  | _ => false

/-- Parity-aware 32-bit interval guide relative to `(baseTerm, iter 1)`. -/
inductive ParityIvGuide where
  | dag (root : Nat)
  | const
  | selp (a b : ParityIvGuide)
  | add32 (a b : ParityIvGuide)
  | shl32 (a : ParityIvGuide)
  | parBuf (stride : Nat)
  | parBufFlip (baseG : ParityIvGuide) (stride : Nat)
  | add32SplitPar (stride : Nat) (rest : ParityIvGuide)
  deriving Repr

/-- Evaluate `ParityIvGuide` into `((lo0, hi0), (lo1, hi1))` for parity `p = 0` and `p = 1`
(both `< 2^32`, using O(1) `BoundsTree` + `TermMap` lookup at `.dag` leaves). -/
def evalParityGuide32 (base : SymTerm) (dagSize : Nat) (tm : SymDag.TermMap) (bt : BoundsTree) :
    ParityIvGuide → SymTerm → Option ((Nat × Nat) × (Nat × Nat))
  | .dag r, e =>
    match btGet 12 bt r r with
    | some (lo, hi) => if symTermEq e (SymDag.termMapGet dagSize tm r) then some ((lo, hi), (lo, hi)) else none
    | none => none
  | .const, .const z =>
    if decide (0 ≤ z) && decide (z < 4294967296) then let n := z.toNat; some ((n, n), (n, n)) else none
  | .selp ga gb, .app3 .selp _ a b =>
    match evalParityGuide32 base dagSize tm bt ga a, evalParityGuide32 base dagSize tm bt gb b with
    | some ((l0a, h0a), (l1a, h1a)), some ((l0b, h0b), (l1b, h1b)) =>
      some ((min l0a l0b, max h0a h0b), (min l1a l1b, max h1a h1b))
    | _, _ => none
  | .add32 ga gb, .app2 (.ibin .add ty) a b =>
    if ty.width == .w32 then
      match evalParityGuide32 base dagSize tm bt ga a, evalParityGuide32 base dagSize tm bt gb b with
      | some ((l0a, h0a), (l1a, h1a)), some ((l0b, h0b), (l1b, h1b)) =>
        if Nat.ble (h0a + h0b + 1) 4294967296 && Nat.ble (h1a + h1b + 1) 4294967296 then
          some ((l0a + l0b, h0a + h0b), (l1a + l1b, h1a + h1b))
        else none
      | _, _ => none
    else none
  | .shl32 ga, .app2 (.shl ty) a (.const k) =>
    if ty.width == .w32 && decide (0 ≤ k) && decide (k < 32) then
      match evalParityGuide32 base dagSize tm bt ga a with
      | some ((l0, h0), (l1, h1)) =>
        let sc := 2 ^ k.toNat
        if Nat.ble (h0 * sc + 1) 4294967296 && Nat.ble (h1 * sc + 1) 4294967296 then
          some ((l0 * sc, h0 * sc), (l1 * sc, h1 * sc))
        else none
      | none => none
    else none
  | .parBuf stride, e =>
    if Nat.ble (stride + 1) 4294967296 && isParityBufOffset base stride e then
      some ((0, 0), (stride, stride))
    else none
  | .parBufFlip bg stride, .app2 (.ibin .add ty1) (.app2 (.ibin .add ty2) eBase eBuf) eFlip =>
    if ty1.width == .w32 && ty2.width == .w32 && Nat.ble (stride + 1) 4294967296 &&
       isParityBufOffset base stride eBuf && isParityFlipDelta base stride eFlip then
      match evalParityGuide32 base dagSize tm bt bg eBase with
      | some ((l0, h0), (l1, h1)) =>
        if Nat.ble (h0 + stride + 1) 4294967296 && Nat.ble (h1 + stride + 1) 4294967296 then
          some ((l0 + stride, h0 + stride), (l1, h1))
        else none
      | none => none
    else none
  | .add32SplitPar stride gRest, e =>
    if Nat.ble (stride + 1) 4294967296 then
      match extractAdd32Child (isParityBufOffset base stride) e with
      | some (rest, _) =>
        match evalParityGuide32 base dagSize tm bt gRest rest with
        | some ((l0, h0), (l1, h1)) =>
          if Nat.ble (h1 + stride + 1) 4294967296 then
            some ((l0, h0), (l1 + stride, h1 + stride))
          else none
        | none => none
      | none => none
    else none
  | _, _ => none

/-- Check precomputed `parityIvTable` (`Option ((ℤ × ℤ) × (ℤ × ℤ))`) via O(|DAG|) shared vectorized
evaluation over `ivDag` + `BoundsTree` (mirroring `checkPrecompIntervalsDag`). -/
def checkPrecompParityIntervals (S : DrfSummary) (base : SymTerm)
    (ivDag : SymDag) (ivDagEntries : List (Nat × Nat × Nat))
    (guides : List (Option ParityIvGuide))
    (pivs : List (Option ((ℤ × ℤ) × (ℤ × ℤ)))) : Bool :=
  ivDag.wf && decide (ivDag.size ≤ 4096) &&
  ivDag.toList.all isPureTidPartDagNode &&
  guides.length == S.sharedAccesses.length &&
  pivs.length == S.sharedAccesses.length &&
  SymDag.forceTermMapK ivDag.buildTermMap fun tm =>
  SymDag.forceNatListK (List.range S.ntid) fun tidVec =>
  SymDag.evalNDagVecSplitGoK tidVec S.ntid (SymDag.zipIdxDag ivDag.toList 0) .empty .empty [] fun nonPartTr _ =>
  buildBoundsTreeK S ivDag nonPartTr ivDagEntries .empty fun bt =>
    (List.zip S.sharedAccesses (List.zip pivs guides)).all fun (a, (p?, g?)) =>
      match p? with
      | none => true
      | some ((l0, h0), (l1, h1)) =>
        match g? with
        | none => false
        | some g =>
          match evalParityGuide32 base ivDag.size tm bt g a.addr with
          | some ((ln0, hn0), (ln1, hn1)) =>
            Int.ofNat ln0 == l0 && Int.ofNat hn0 == h0 && Int.ofNat ln1 == l1 && Int.ofNat hn1 == h1
          | none => false

private theorem bitsOf_w32_eq (x : ℤ) : bitsOf .w32 x = (x % 4294967296).toNat := by
  unfold bitsOf; simp [Width.bits]

private theorem evalVal_isSignedMod2Eq1 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base e : SymTerm} {zb : ℤ}
    (hb : base.evalVal env M₀ = some (.int zb))
    (h0 : 0 ≤ zb) (hhi : zb < 2147483648)
    (hm : isSignedMod2Eq1 base e = true) :
    e.evalVal env M₀ = some (.int (if zb % 2 = 1 then 1 else 0)) := by
  unfold isSignedMod2Eq1 at hm
  split at hm
  · rename_i b1 b2 b3
    simp only [Bool.and_eq_true, symTermEq_iff] at hm
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hm
    rw [hb1, hb2, hb3]
    have hshr : (SymTerm.app2 (.shr { basic := .u, width := .w32 }) base (.const 31)).evalVal env M₀ = some (.int 0) := by
      simp only [SymTerm.evalVal, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
        Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq,
        show (Basic.u = Basic.s) = False by decide]
      have hmin : min ((31 : ℤ).toNat) 32 = 31 := by decide
      rw [hmin, show (2 : ℤ) ^ 31 = 2147483648 by decide, Int.ediv_eq_zero_of_lt h0 hhi]; rfl
    have hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) base
        (.app2 (.shr { basic := .u, width := .w32 }) base (.const 31))).evalVal env M₀ = some (.int zb) := by
      rw [SymTerm.evalVal, hb, hshr]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
        Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [show toSigned .w32 zb = zb by rw [toSigned_w32_eq_n]; split_ifs <;> omega,
          show toSigned .w32 0 = 0 by decide, add_zero, Int.emod_eq_of_lt h0 (by omega)]
    have hand : (SymTerm.app2 (.ibin .and { basic := .b, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) base
          (.app2 (.shr { basic := .u, width := .w32 }) base (.const 31))) (.const 4294967294)).evalVal env M₀ =
        some (.int (zb - zb % 2)) := by
      rw [SymTerm.evalVal, hadd]
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
        Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq,
        show (Basic.b = Basic.s) = False by decide]
      rw [bitsOf_w32_eq, bitsOf_w32_eq]
      have hnat : (zb % 4294967296).toNat &&& (4294967294 % 4294967296 : ℤ).toNat = zb.toNat - zb.toNat % 2 := by
        rw [Int.emod_eq_of_lt h0 (by omega), show (4294967294 % 4294967296 : ℤ).toNat = 4294967294 by decide]
        have hlt : zb.toNat < 2 ^ 32 := by omega
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        by_cases hi : i = 0
        · subst hi; simp [Nat.testBit_zero]; omega
        · by_cases hi32 : i < 32
          · have hmask : (4294967294 : Nat).testBit i = true := by
              have : ∀ j < 32, j ≠ 0 → (4294967294 : Nat).testBit j = true := by decide
              exact this i hi32 hi
            rw [hmask, Bool.and_true]
            have hsub : zb.toNat - zb.toNat % 2 = 2 * (zb.toNat / 2) := by omega
            rw [hsub]
            cases i with
            | zero => exact absurd rfl hi
            | succ i' =>
              rw [Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          · have hzero1 : zb.toNat.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
            have hzero2 : (zb.toNat - zb.toNat % 2).testBit i = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : zb.toNat - zb.toNat % 2 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hzero1, hzero2]
      rw [hnat, show ((zb.toNat - zb.toNat % 2 : Nat) : ℤ) = zb - zb % 2 by omega, Int.emod_eq_of_lt (by omega) (by omega)]
    have hsub : (SymTerm.app2 (.ibin .sub { basic := .s, width := .w32 }) base
        (.app2 (.ibin .and { basic := .b, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 }) base
            (.app2 (.shr { basic := .u, width := .w32 }) base (.const 31))) (.const 4294967294))).evalVal env M₀ =
        some (.int (zb % 2)) := by
      rw [SymTerm.evalVal, hb, hand]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
        Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [show toSigned .w32 zb = zb by rw [toSigned_w32_eq_n]; split_ifs <;> omega,
          show toSigned .w32 (zb - zb % 2) = zb - zb % 2 by rw [toSigned_w32_eq_n]; split_ifs <;> omega]
      rw [show zb - (zb - zb % 2) = zb % 2 by ring, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [SymTerm.evalVal, hsub]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
      Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read, Option.map_some, Option.some.injEq, Val.int.injEq,
      decide_eq_true_eq]
    rw [show toSigned .w32 (zb % 2) = zb % 2 by rw [toSigned_w32_eq_n]; split_ifs <;> omega,
        show toSigned .w32 1 = 1 by decide]
  · cases hm

private theorem evalVal_directParityPred {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base : SymTerm} {zb : ℤ} {k₁ : Nat}
    (hb : base.evalVal env M₀ = some (.int zb))
    (hk : env (.iter 1) = some (.int (k₁ : ℤ))) :
    (SymTerm.app2 (.setp .eq { basic := .b, width := .w32 })
      (.app2 (.ibin .and { basic := .b, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) base
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1)))) (.const 1))
      (.const 1)).evalVal env M₀ = some (.int (if (zb - (k₁ : ℤ)) % 2 = 1 then 1 else 0)) := by
  have hmul : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1))).evalVal env M₀ =
      some (.int ((toSigned .w32 (k₁ : ℤ) * (-1)) % 4294967296)) := by
    simp only [SymTerm.evalVal, hk, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
      Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
    rw [show toSigned .w32 (-1) = -1 by decide]; rfl
  set mval : ℤ := (toSigned .w32 (k₁ : ℤ) * (-1)) % 4294967296
  set w : ℤ := (toSigned .w32 zb + toSigned .w32 mval) % 4294967296
  have hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) base
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1)))).evalVal env M₀ =
      some (.int w) := by
    rw [SymTerm.evalVal, hb, hmul]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]; rfl
  have hwMod2 : (w % 4294967296).toNat % 2 = ((zb - (k₁ : ℤ)) % 2).toNat := by
    have hwMod : w % 4294967296 = (zb - (k₁ : ℤ)) % 4294967296 := by
      dsimp only [w]
      rw [Int.emod_emod, Int.add_emod, toSigned_w32_mod_self_n zb, toSigned_w32_mod_self_n mval]
      dsimp only [mval]
      rw [Int.emod_emod, Int.mul_emod, toSigned_w32_mod_self_n (k₁ : ℤ), ← Int.mul_emod, ← Int.add_emod]
      congr 1; ring
    have hnn : 0 ≤ (zb - (k₁ : ℤ)) % 4294967296 := Int.emod_nonneg _ (by decide)
    rw [hwMod]
    have h2 := Int.emod_emod_of_dvd (zb - (k₁ : ℤ)) (by decide : (2 : ℤ) ∣ 4294967296)
    omega
  have hand1 : (SymTerm.app2 (.ibin .and { basic := .b, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) base
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const (-1)))) (.const 1)).evalVal env M₀ =
      some (.int ((zb - (k₁ : ℤ)) % 2)) := by
    rw [SymTerm.evalVal, hadd]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
      Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq,
      show (Basic.b = Basic.s) = False by decide]
    rw [bitsOf_w32_eq, bitsOf_w32_eq, show (1 % 4294967296 : ℤ).toNat = 1 by decide, Nat.and_one_is_mod, hwMod2]
    have h02 : 0 ≤ (zb - (k₁ : ℤ)) % 2 := Int.emod_nonneg _ (by decide)
    have hlt2 : (zb - (k₁ : ℤ)) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    rw [Int.toNat_of_nonneg h02, Int.emod_eq_of_lt h02 (by omega)]
  rw [SymTerm.evalVal, hand1]
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read, Width.bits, Option.map_some,
    show (Basic.b = Basic.s) = False by decide, decide_eq_true_eq]

private theorem evalVal_isParityBufOffset {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base e : SymTerm} {zb : ℤ} {k₁ stride : Nat}
    (hb : base.evalVal env M₀ = some (.int zb))
    (hk : env (.iter 1) = some (.int (k₁ : ℤ)))
    (h0 : 0 ≤ zb) (hhi : zb < 2147483648)
    (hm : isParityBufOffset base stride e = true) :
    e.evalVal env M₀ = some (.int (if (zb - (k₁ : ℤ)) % 2 = 1 then (stride : ℤ) else 0)) := by
  unfold isParityBufOffset at hm
  split at hm
  · rename_i m1 m2 s
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨rfl, hm1⟩, hm2⟩ := hm
    have hm1v := evalVal_isSignedMod2Eq1 hb h0 hhi hm1
    have hm2v := evalVal_isSignedMod2Eq1 hb h0 hhi hm2
    have hand1 : (SymTerm.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.iter 1)) (.const 1)).evalVal env M₀ =
        some (.int ((k₁ % 2 : Nat) : ℤ)) := by
      simp only [SymTerm.evalVal, hk, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
        Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq,
        show (Basic.b = Basic.s) = False by decide]
      rw [bitsOf_w32_eq, bitsOf_w32_eq, show (1 % 4294967296 : ℤ).toNat = 1 by decide, Nat.and_one_is_mod]
      have h2 : (((k₁ : ℤ) % 4294967296).toNat % 2 : Nat) = k₁ % 2 := by
        have hdvd := Int.emod_emod_of_dvd (k₁ : ℤ) (by decide : (2 : ℤ) ∣ 4294967296)
        omega
      rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
    have hsetp : (SymTerm.app2 (.setp .eq { basic := .b, width := .w64 })
        (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.iter 1)) (.const 1)) (.const 1)).evalVal env M₀ =
        some (.int (if k₁ % 2 = 1 then 1 else 0)) := by
      rw [SymTerm.evalVal, hand1]
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
        Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read, Width.bits, Option.map_some,
        Option.some.injEq, Val.int.injEq, show (Basic.b = Basic.s) = False by decide, decide_eq_true_eq]
      split_ifs <;> omega
    have hpnot : (SymTerm.app1 .pnot m1).evalVal env M₀ = some (.int (if zb % 2 = 1 then 0 else 1)) := by
      rw [SymTerm.evalVal, hm1v]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte,
        Fn1.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
      split_ifs <;> omega
    have hinner : (SymTerm.app3 .selp
        (.app2 (.setp .eq { basic := .b, width := .w64 })
          (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.iter 1)) (.const 1)) (.const 1))
        (.app1 .pnot m1) m2).evalVal env M₀ =
        some (.int (if (zb - (k₁ : ℤ)) % 2 = 1 then 1 else 0)) := by
      rw [SymTerm.evalVal, hsetp]
      simp only [Option.bind_eq_bind, Option.bind_some]
      by_cases hk1 : k₁ % 2 = 1
      · simp only [hk1, ↓reduceIte, hpnot]
        by_cases hzb1 : zb % 2 = 1
        · simp [hzb1, show (zb - (k₁ : ℤ)) % 2 = 0 by omega]
        · simp [hzb1, show (zb - (k₁ : ℤ)) % 2 = 1 by omega]
      · simp only [hk1, ↓reduceIte, show (Val.int 0 : Val 𝕜) = Val.int 1 ↔ False by simp, hm2v]
        by_cases hzb1 : zb % 2 = 1
        · simp [hzb1, show (zb - (k₁ : ℤ)) % 2 = 1 by omega]
        · simp [hzb1, show (zb - (k₁ : ℤ)) % 2 = 0 by omega]
    rw [SymTerm.evalVal, hinner]
    simp only [Option.bind_eq_bind, Option.bind_some, SymTerm.evalVal]
    by_cases hp : (zb - (k₁ : ℤ)) % 2 = 1
    · simp [hp]
    · simp [hp]
  · rename_i b s
    simp only [Bool.and_eq_true, symTermEq_iff, beq_iff_eq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hsetp := evalVal_directParityPred hb hk
    rw [SymTerm.evalVal, hsetp]
    simp only [Option.bind_eq_bind, Option.bind_some, SymTerm.evalVal]
    by_cases hp : (zb - (k₁ : ℤ)) % 2 = 1
    · simp [hp]
    · simp [hp]
  · cases hm

private theorem evalVal_isParityFlipDelta {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base e : SymTerm} {zb : ℤ} {k₁ stride : Nat}
    (hb : base.evalVal env M₀ = some (.int zb))
    (hk : env (.iter 1) = some (.int (k₁ : ℤ)))
    (h0 : 0 ≤ zb) (hhi : zb < 2147483648)
    (hm : isParityFlipDelta base stride e = true) :
    e.evalVal env M₀ =
      some (.int (if (zb - (k₁ : ℤ)) % 2 = 1 then (4294967296 - (stride : ℤ)) else (stride : ℤ))) := by
  unfold isParityFlipDelta at hm
  split at hm
  · rename_i b negS posS
    simp only [Bool.and_eq_true, symTermEq_iff, beq_iff_eq] at hm
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
    have hsetp := evalVal_directParityPred hb hk
    rw [SymTerm.evalVal, hsetp]
    simp only [Option.bind_eq_bind, Option.bind_some, SymTerm.evalVal]
    by_cases hp : (zb - (k₁ : ℤ)) % 2 = 1
    · simp [hp]
    · simp [hp]
  · cases hm

private theorem evalParityGuide32_sound
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dagSize k₁ : Nat} {tm : SymDag.TermMap} {bt : BoundsTree} {base : SymTerm} {zb : ℤ}
    (hintEnv : ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart → ∀ u, env v = some u → ∃ z, u = .int z)
    (hbtInv : BtInv (fun dagRoot loR hiR =>
      hiR < 4294967296 ∧
      ∃ n : Nat, evalInt env M₀ (SymDag.termMapGet dagSize tm dagRoot) = some (n : ℤ) ∧ loR ≤ n ∧ n ≤ hiR) bt)
    (hb : base.evalVal env M₀ = some (.int zb))
    (hk : env (.iter 1) = some (.int (k₁ : ℤ)))
    (h0 : 0 ≤ zb) (hhi : zb < 2147483648) :
    ∀ {g : ParityIvGuide} {e : SymTerm} {l0 h0b l1 h1b : Nat},
      evalParityGuide32 base dagSize tm bt g e = some ((l0, h0b), (l1, h1b)) →
      ∀ {v : Val 𝕜}, e.evalVal env M₀ = some v →
        ∃ z : ℤ, v = .int z ∧
          (if (zb - (k₁ : ℤ)) % 2 = 1 then (l1 : ℤ) ≤ z % 4294967296 ∧ z % 4294967296 ≤ (h1b : ℤ)
           else (l0 : ℤ) ≤ z % 4294967296 ∧ z % 4294967296 ≤ (h0b : ℤ)) := by
  intro g
  induction g with
  | dag r =>
    intro e l0 h0b l1 h1b hev v hz
    simp only [evalParityGuide32] at hev
    cases hl : btGet 12 bt r r with
    | none => rw [hl] at hev; cases hev
    | some lh =>
      rcases lh with ⟨lo, hi⟩
      rw [hl] at hev; dsimp only at hev; split_ifs at hev with hde
      injection hev with h1; injection h1 with hp0 hp1
      injection hp0 with hl0 hh0; injection hp1 with hl1 hh1
      subst hl0; subst hh0; subst hl1; subst hh1
      have hcoreEq := (symTermEq_iff _ _).mp hde
      obtain ⟨hhiLt, n, hEvInt, hloN, hhiN⟩ := btGet_of_BtInv hbtInv hl
      rw [← hcoreEq] at hEvInt
      unfold evalInt at hEvInt; rw [hz] at hEvInt
      cases v with
      | int z =>
        simp only [Option.some.injEq] at hEvInt; subst hEvInt
        have hm : ((n : ℤ) % 4294967296) = (n : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        exact ⟨n, rfl, by rw [hm]; split_ifs <;> omega⟩
      | _ => simp at hEvInt
  | const =>
    intro e l0 h0b l1 h1b hev v hz
    cases e with
    | const c =>
      simp only [evalParityGuide32] at hev; split_ifs at hev with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection hev with h1; injection h1 with hp0 hp1
      injection hp0 with hl0 hh0; injection hp1 with hl1 hh1
      subst hl0; subst hh0; subst hl1; subst hh1
      simp only [SymTerm.evalVal, Option.some.injEq] at hz; subst hz
      exact ⟨c, rfl, by rw [Int.emod_eq_of_lt hc.1 hc.2]; split_ifs <;> omega⟩
    | _ => simp [evalParityGuide32] at hev
  | selp ga gb iha ihb =>
    intro e l0 h0b l1 h1b hev v hz
    cases e with
    | app3 f c a b =>
      cases f with
      | selp =>
        simp only [evalParityGuide32] at hev
        cases ha : evalParityGuide32 base dagSize tm bt ga a with
        | none => rw [ha] at hev; cases hev
        | some pa =>
          cases hb' : evalParityGuide32 base dagSize tm bt gb b with
          | none => rw [ha, hb'] at hev; cases hev
          | some pb =>
            rcases pa with ⟨⟨l0a, h0a⟩, ⟨l1a, h1a⟩⟩; rcases pb with ⟨⟨l0b, h0b'⟩, ⟨l1b, h1b'⟩⟩
            rw [ha, hb'] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hev
            simp only [SymTerm.evalVal] at hz
            cases hcv : c.evalVal env M₀ with
            | none => rw [hcv] at hz; cases hz
            | some vc =>
              rw [hcv] at hz; simp only [Option.bind_eq_bind, Option.bind_some] at hz
              split_ifs at hz
              · obtain ⟨z, rfl, h1⟩ := iha ha hz
                exact ⟨z, rfl, by split_ifs at h1 ⊢ <;> omega⟩
              · obtain ⟨z, rfl, h1⟩ := ihb hb' hz
                exact ⟨z, rfl, by split_ifs at h1 ⊢ <;> omega⟩
      | _ => simp [evalParityGuide32] at hev
    | _ => simp [evalParityGuide32] at hev
  | add32 ga gb iha ihb =>
    intro e l0 h0b l1 h1b hev v hz
    cases e with
    | app2 f a b =>
      cases f with
      | ibin op ty =>
        cases op with
        | add =>
          simp only [evalParityGuide32] at hev; split_ifs at hev with hw
          cases ha : evalParityGuide32 base dagSize tm bt ga a with
          | none => rw [ha] at hev; cases hev
          | some pa =>
            cases hb' : evalParityGuide32 base dagSize tm bt gb b with
            | none => rw [ha, hb'] at hev; cases hev
            | some pb =>
              rcases pa with ⟨⟨l0a, h0a⟩, ⟨l1a, h1a⟩⟩; rcases pb with ⟨⟨l0b, h0b'⟩, ⟨l1b, h1b'⟩⟩
              rw [ha, hb'] at hev; dsimp only at hev; split_ifs at hev with hsum
              simp only [Bool.and_eq_true] at hsum
              have hs0 : h0a + h0b' < 4294967296 := Nat.le_of_ble_eq_true hsum.1
              have hs1 : h1a + h1b' < 4294967296 := Nat.le_of_ble_eq_true hsum.2
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hev
              have hty : ty.width = .w32 := beq_iff_eq.mp hw
              have hread : ∀ x : ℤ, ty.read x % 4294967296 = x % 4294967296 := fun x => by
                rcases ty with ⟨tb, tw⟩; dsimp only at hty; subst hty
                cases tb <;> simp [ITy.read, toSigned_w32_mod_self_n]
              simp only [SymTerm.evalVal] at hz
              cases hva : a.evalVal env M₀ with
              | none => rw [hva] at hz; cases hz
              | some va =>
                cases hvb : b.evalVal env M₀ with
                | none => rw [hva, hvb] at hz; cases hz
                | some vb =>
                  obtain ⟨za, rfl, hba⟩ := iha ha hva
                  obtain ⟨zb', rfl, hbb⟩ := ihb hb' hvb
                  rw [hva, hvb] at hz; simp only [Option.bind_eq_bind, Option.bind_some,
                    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                    IBin.eval, hty, Width.bits, Option.map_some, Option.some.injEq] at hz
                  subst hz
                  refine ⟨_, rfl, ?_⟩
                  rw [show (2 : ℤ) ^ 32 = 4294967296 by decide, Int.emod_emod, Int.add_emod, hread za, hread zb']
                  split_ifs at hba hbb ⊢
                  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
                  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        | _ => simp [evalParityGuide32] at hev
      | _ => simp [evalParityGuide32] at hev
    | _ => simp [evalParityGuide32] at hev
  | shl32 ga iha =>
    intro e l0 h0b l1 h1b hev v hz
    cases e with
    | app2 f a b =>
      cases f with
      | shl ty =>
        cases b with
        | const k =>
          simp only [evalParityGuide32] at hev; split_ifs at hev with hw
          cases ha : evalParityGuide32 base dagSize tm bt ga a with
          | none => rw [ha] at hev; cases hev
          | some pa =>
            rcases pa with ⟨⟨l0a, h0a⟩, ⟨l1a, h1a⟩⟩
            rw [ha] at hev; dsimp only at hev; split_ifs at hev with hsc
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw hsc
            have hs0 : h0a * 2 ^ k.toNat < 4294967296 := Nat.le_of_ble_eq_true hsc.1
            have hs1 : h1a * 2 ^ k.toNat < 4294967296 := Nat.le_of_ble_eq_true hsc.2
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hev
            simp only [SymTerm.evalVal] at hz
            cases hva : a.evalVal env M₀ with
            | none => rw [hva] at hz; cases hz
            | some va =>
              obtain ⟨za, rfl, hba⟩ := iha ha hva
              rw [hva] at hz; simp only [Option.bind_eq_bind, Option.bind_some,
                Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                hw.1.1, Width.bits, Option.map_some, Option.some.injEq] at hz
              subst hz
              refine ⟨_, rfl, ?_⟩
              have hmin : min k.toNat 32 = k.toNat := by omega
              have hpowPos : (0 : ℤ) < (2 : ℤ) ^ k.toNat := by positivity
              have hmul : (za * (2 : ℤ) ^ k.toNat) % 4294967296 = ((za % 4294967296) * (2 : ℤ) ^ k.toNat) % 4294967296 := by
                simp [Int.mul_emod]
              rw [show (2 : ℤ) ^ 32 = 4294967296 by decide, hmin, Int.emod_emod, hmul]
              split_ifs at hba ⊢
              · have hlo : ((l1a * 2 ^ k.toNat : Nat) : ℤ) ≤ (za % 4294967296) * (2 : ℤ) ^ k.toNat := by
                  push_cast; exact mul_le_mul_of_nonneg_right hba.1 (le_of_lt hpowPos)
                have hhi' : (za % 4294967296) * (2 : ℤ) ^ k.toNat ≤ ((h1a * 2 ^ k.toNat : Nat) : ℤ) := by
                  push_cast; exact mul_le_mul_of_nonneg_right hba.2 (le_of_lt hpowPos)
                rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact ⟨hlo, hhi'⟩
              · have hlo : ((l0a * 2 ^ k.toNat : Nat) : ℤ) ≤ (za % 4294967296) * (2 : ℤ) ^ k.toNat := by
                  push_cast; exact mul_le_mul_of_nonneg_right hba.1 (le_of_lt hpowPos)
                have hhi' : (za % 4294967296) * (2 : ℤ) ^ k.toNat ≤ ((h0a * 2 ^ k.toNat : Nat) : ℤ) := by
                  push_cast; exact mul_le_mul_of_nonneg_right hba.2 (le_of_lt hpowPos)
                rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact ⟨hlo, hhi'⟩
        | _ => simp [evalParityGuide32] at hev
      | _ => simp [evalParityGuide32] at hev
    | _ => simp [evalParityGuide32] at hev
  | parBuf stride =>
    intro e l0 h0b l1 h1b hev v hz
    simp only [evalParityGuide32] at hev; split_ifs at hev with hc
    simp only [Bool.and_eq_true] at hc
    have hstLt : stride < 4294967296 := Nat.le_of_ble_eq_true hc.1
    simp only [Option.some.injEq, Prod.mk.injEq] at hev
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hev
    have hv := evalVal_isParityBufOffset hb hk h0 hhi hc.2
    rw [hv] at hz; simp only [Option.some.injEq] at hz; subst hz
    refine ⟨_, rfl, ?_⟩
    split_ifs
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · simp
  | parBufFlip bg stride ihbg =>
    intro e l0 h0b l1 h1b hev v hz
    cases e with
    | app2 f1 a1 eFlip =>
      cases f1 with
      | ibin op1 ty1 =>
        cases op1 with
        | add =>
          cases a1 with
          | app2 f2 eBase eBuf =>
            cases f2 with
            | ibin op2 ty2 =>
              cases op2 with
              | add =>
                simp only [evalParityGuide32] at hev; split_ifs at hev with hc
                cases ha : evalParityGuide32 base dagSize tm bt bg eBase with
                | none => rw [ha] at hev; cases hev
                | some pa =>
                  rcases pa with ⟨⟨l0a, h0a⟩, ⟨l1a, h1a⟩⟩
                  rw [ha] at hev; dsimp only at hev; split_ifs at hev with hsum
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc hsum
                  have hstLt : stride < 4294967296 := Nat.le_of_ble_eq_true hc.1.1.2
                  have hs0 : h0a + stride < 4294967296 := Nat.le_of_ble_eq_true hsum.1
                  have hs1 : h1a + stride < 4294967296 := Nat.le_of_ble_eq_true hsum.2
                  simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hev
                  have hty1 : ty1.width = .w32 := hc.1.1.1.1
                  have hty2 : ty2.width = .w32 := hc.1.1.1.2
                  have hread1 : ∀ x : ℤ, ty1.read x % 4294967296 = x % 4294967296 := fun x => by
                    rcases ty1 with ⟨tb, tw⟩; dsimp only at hty1; subst hty1
                    cases tb <;> simp [ITy.read, toSigned_w32_mod_self_n]
                  have hread2 : ∀ x : ℤ, ty2.read x % 4294967296 = x % 4294967296 := fun x => by
                    rcases ty2 with ⟨tb, tw⟩; dsimp only at hty2; subst hty2
                    cases tb <;> simp [ITy.read, toSigned_w32_mod_self_n]
                  have hvBuf := evalVal_isParityBufOffset hb hk h0 hhi hc.1.2
                  have hvFlip := evalVal_isParityFlipDelta hb hk h0 hhi hc.2
                  simp only [SymTerm.evalVal] at hz
                  cases hva : eBase.evalVal env M₀ with
                  | none => rw [hva] at hz; cases hz
                  | some va =>
                    obtain ⟨za, rfl, hba⟩ := ihbg ha hva
                    rw [hva, hvBuf, hvFlip] at hz
                    simp only [Option.bind_eq_bind, Option.bind_some,
                      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                      IBin.eval, hty1, hty2, Width.bits, Option.map_some, Option.some.injEq] at hz
                    subst hz
                    refine ⟨_, rfl, ?_⟩
                    rw [show (2 : ℤ) ^ 32 = 4294967296 by decide, Int.emod_emod]
                    have hcomb : ∀ v1 v2 : ℤ,
                        (ty1.read ((ty2.read za + ty2.read v1) % 4294967296) + ty1.read v2) % 4294967296 =
                        (za % 4294967296 + v1 + v2) % 4294967296 := fun v1 v2 => by
                      simp only [Int.add_emod, Int.emod_emod, hread1, hread2]
                    rw [hcomb]
                    by_cases hp : (zb - (k₁ : ℤ)) % 2 = 1
                    · simp only [hp, ↓reduceIte] at hba ⊢
                      rw [show za % 4294967296 + (stride : ℤ) + (4294967296 - (stride : ℤ)) = za % 4294967296 + 4294967296 by ring,
                          Int.add_emod_right, Int.emod_emod]
                      exact hba
                    · simp only [hp, ↓reduceIte] at hba ⊢
                      rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
                      omega
              | _ => simp [evalParityGuide32] at hev
            | _ => simp [evalParityGuide32] at hev
          | _ => simp [evalParityGuide32] at hev
        | _ => simp [evalParityGuide32] at hev
      | _ => simp [evalParityGuide32] at hev
    | _ => simp [evalParityGuide32] at hev
  | add32SplitPar stride gRest ihg =>
    intro e l0 h0b l1 h1b hev v hz
    simp only [evalParityGuide32] at hev
    split_ifs at hev with hst
    cases hex : extractAdd32Child (isParityBufOffset base stride) e with
    | none => rw [hex] at hev; cases hev
    | some rp =>
      rcases rp with ⟨rest, p⟩
      rw [hex] at hev; dsimp only at hev
      cases hr : evalParityGuide32 base dagSize tm bt gRest rest with
      | none => rw [hr] at hev; cases hev
      | some pr =>
        rcases pr with ⟨⟨l0a, h0a⟩, ⟨l1a, h1a⟩⟩
        rw [hr] at hev; dsimp only at hev
        split_ifs at hev with hsum
        injection hev with h1; injection h1 with hp0 hp1
        injection hp0 with hl0 hh0; injection hp1 with hl1 hh1
        subst hl0; subst hh0; subst hl1; subst hh1
        have hstLt : stride < 4294967296 := Nat.le_of_ble_eq_true hst
        have hsumLt : h1a + stride < 4294967296 := Nat.le_of_ble_eq_true hsum
        obtain ⟨hpred, zr, zp, hrestEv, hpEv, hvEq⟩ := extractAdd32Child_sound hintEnv hex hz
        subst hvEq
        obtain ⟨zr', hzrEq, hbd⟩ := ihg hr hrestEv
        injection hzrEq with hzr'; subst hzr'
        have hvBuf := evalVal_isParityBufOffset hb hk h0 hhi hpred
        rw [hvBuf] at hpEv
        injection hpEv with hzpEq; injection hzpEq with hzp'; subst hzp'
        refine ⟨(zr + if (zb - (k₁ : ℤ)) % 2 = 1 then (stride : ℤ) else 0) % 4294967296, rfl, ?_⟩
        by_cases hp : (zb - (k₁ : ℤ)) % 2 = 1
        · simp only [hp, ↓reduceIte] at hbd ⊢
          rw [Int.emod_emod, Int.add_emod,
            Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (stride : ℤ)) (by omega : (stride : ℤ) < 4294967296),
            Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        · simp only [hp, ↓reduceIte] at hbd ⊢
          rw [add_zero, Int.emod_emod]
          exact hbd

/-! ## 4. General 2-Level Nested Loop Rules & Precomputed Table Checker -/

/-- Cross-outer-iteration (`k₀₁ < k₀₂`) HB rule inside outer loop `sIdx`. -/
inductive OuterCrossRule where
  | viaOuterToLead (oIdx : Nat)   -- `a₁` sync before outer bar `oIdx`, `a₂` after leading bar `leadIdx`
  | viaCp0ToLead (iIdx : Nat)     -- `a₁` outer `cpToInner0` waited before inner bar `iIdx`, `a₂` after `leadIdx`
  | viaCp1ToLead (iIdx : Nat)     -- `a₁` inner `d=1 cp` (`notLast1`) waited before inner bar `iIdx`, `a₂` after `leadIdx`
  | viaLeadOnly                   -- `a₁` sync at `k₀₁` directly before `leadIdx` at `k₀₂`, `a₂` after `leadIdx`
  | viaInnerBar (iIdx : Nat)      -- `a₁` sync at `k₀₁` directly before inner bar `iIdx` at `k₀₂`, `a₂` after inner bar `iIdx` (or after inner loop)
  | viaCp0ToInner (iIdx₁ iIdx₂ : Nat) -- `a₁` outer `cpToInner0` → inner bar `iIdx₁` at `k₀₁` < inner bar `iIdx₂` at `k₀₂` → `a₂`
  | viaCp1ToInner (iIdx₁ iIdx₂ : Nat) -- `a₁` inner `d=1 cp` → inner bar `iIdx₁` at `k₀₁` < inner bar `iIdx₂` at `k₀₂` → `a₂`
  | viaCp0ToOuter (iIdx oIdx : Nat)   -- `a₁` outer `cpToInner0` → inner bar `iIdx` at `k₀₁` < outer bar `oIdx` at `k₀₂` → `a₂`
  | viaCp1ToOuter (iIdx oIdx : Nat)   -- `a₁` inner `d=1 cp` → inner bar `iIdx` at `k₀₁` < outer bar `oIdx` at `k₀₂` → `a₂`
  | viaOuterBar (oIdx : Nat)          -- `a₁` sync at `k₀₁` directly before outer bar `oIdx` at `k₀₂`, `a₂` after `oIdx`
  deriving DecidableEq, Repr

/-- Cross-inner-iteration (`k₁₁ < k₁₂` at same `k₀`) HB rule inside inner loop `innerSubIdx`. -/
inductive InnerCrossRule where
  | syncViaBar (iIdx : Nat)        -- `a₁` sync at `k₁₁` directly before inner bar `iIdx` at `k₁₂` → `a₂`
  | cpD1ViaBar (iIdx₁ iIdx₂ : Nat) -- `a₁` inner `d=1 cp` (`notLast1`) → `cpWait` before `iIdx₁` at `k₁₁+1 ≤ k₁₂` → `iIdx₂` → `a₂`
  deriving DecidableEq, Repr

/-- Same-inner-iteration (`k₀₁ = k₀₂, k₁₁ = k₁₂`) rule inside inner loop. -/
inductive SameInnerRule where
  | bar (dir : Bool) (iIdx : Nat)
  | intervalDisj
  | parityIvDisj
  | pureTidAll
  | pureTidSelf
  | splitTid (diff : DiffTidRule) (same : LoopSameTidRule)
  deriving DecidableEq, Repr

/-- Same-outer-iteration (`k₀₁ = k₀₂`) rule inside outer loop. -/
inductive SameOuterRule where
  | outerBar (dir : Bool) (oIdx : Nat)
  | cp0ToOuterBar (dir : Bool) (iIdx oIdx : Nat)
  | cp1ToOuterBar (dir : Bool) (iIdx oIdx : Nat)
  | outerToInnerBar (dir : Bool) (isCp : Bool) (iIdx : Nat)
  | sameInner (fwd bwd : InnerCrossRule) (same : SameInnerRule)
  | intervalDisj
  | pureTidAll
  | pureTidSelf
  | splitTid (diff : DiffTidRule) (same : LoopSameTidRule)
  deriving DecidableEq, Repr

/-- Top-level pair rule for 2-level nested `bar.sync 0` + `cp.async` loop kernels. -/
inductive NestedPairRule where
  | readOnly
  | benignSameAddr
  | sameOuter (fwd bwd : OuterCrossRule) (same : SameOuterRule)
  | intervalDisj
  | pureTidAll
  | pureTidModAll (m : Nat)
  | pureTidSelf
  | splitTid (diff : DiffTidRule) (same : LoopSameTidRule)
  deriving DecidableEq, Repr

/-- Configuration identifying the 2-level nested loop inside every group's `NestedSkelItem` list. -/
structure NestedLoopCfg where
  outerIdx : Nat        -- index of `.loop 0` in top-level skeleton
  leadBarIdx : Nat      -- index of leading `.bar` in outer loop body skeleton (for `OuterLeadOrderValid`)
  innerSubIdx : Nat     -- index of `.loop 1` in outer loop body skeleton
  gBody : SymTerm       -- outer body condition implied by accesses that rely on `leadBarIdx`
  allowNotEq0 : Bool := false -- allow `base - iter 1 ≠ 0` for `notLast1` (requires `InnerBaseIntValid ... true`)
  impLg1FromBody : Bool := false -- derive `lg1 = 1` from `gBody = 1` via `InnerGuardValid`
  lg1 : SymTerm := .const 1      -- inner loop guard matched when `impLg1FromBody = true`
  deriving Repr

/-- General proof obligation certifying that when `cfg.impLg1FromBody = true`, the outer body
condition `cfg.gBody` implies the inner loop guard `cfg.lg1` under `Safe` and `Pre`. -/
def InnerGuardValid (S : DrfSummary) (ms : MemSpec 𝕜)
    (params : List Param) (binding : Binding)
    (Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop)
    (cfg : NestedLoopCfg) : Prop :=
  cfg.impLg1FromBody = true →
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz) (cuts : CutVal) (cid : Dim3),
    Safe L M₀ sz →
    S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
    (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
    S.sync.CutValSatisfies L M₀ cuts →
    cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
    ∀ k₀ : Nat, evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ cfg.gBody = some 1 →
      evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ cfg.lg1 = some 1

/-- Check `lg1 = gBody ∧ ¬ (param paramOff .w32 < 1)` (signed 32-bit). -/
def checkInnerGuardIsAndPosParam (paramOff : Nat) (gBody lg1 : SymTerm) : Bool :=
  match lg1 with
  | .app2 (.pbin .and) gb
      (.app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
        (.var (.param off .w32)) (.const 1))) =>
    (off == paramOff) && symTermEq gb gBody
  | _ => false

/-- General soundness lemma: prove `InnerGuardValid` when `lg1 = gBody ∧ ¬ (param paramOff .w32 < 1)`
and `Safe` guarantees `1 ≤ toSigned .w32 (param paramOff .w32)`. -/
theorem innerGuardValid_of_and_posParam {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {paramOff : Nat} {cfg : NestedLoopCfg}
    (hchk : checkInnerGuardIsAndPosParam paramOff cfg.gBody cfg.lg1 = true)
    (hpos : ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : ms.Sizes) (s : ms.State sz) (inp : ms.In sz),
      Safe L M₀ sz → S.sync.LaunchFits ms.block L → MemIntFits M₀ → ms.Specialized L →
      (LoweredSpec.of (ms.spec sz) params binding L).pre s inp M₀ →
      ∃ z : ℤ, MemRead.load L.param paramOff .w32 = some (.int z) ∧ 1 ≤ toSigned .w32 z) :
    InnerGuardValid S ms params binding Safe cfg := by
  intro _ L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre _ _ k₀ hgb
  have hlgEq : cfg.lg1 = .app2 (.pbin .and) cfg.gBody
      (.app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
        (.var (.param paramOff .w32)) (.const 1))) := by
    unfold checkInnerGuardIsAndPosParam at hchk
    split at hchk
    · rename_i gb off heqLg
      simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_iff] at hchk
      obtain ⟨rfl, rfl⟩ := hchk
      exact heqLg
    · cases hchk
  obtain ⟨z, hz_ld, hz_ge1⟩ := hpos L M₀ sz s inp hSafe hL hM hSpec hpre
  have hgbV : cfg.gBody.evalVal (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ = some (.int 1) := by
    unfold evalInt at hgb
    cases hv : cfg.gBody.evalVal (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ with
    | none => rw [hv] at hgb; cases hgb
    | some v =>
      rw [hv] at hgb; cases v with
      | int zv => simp only [Option.bind_some, Option.some.injEq] at hgb; subst hgb; rfl
      | _ => simp at hgb
  have hts1 : toSigned .w32 1 = 1 := by decide
  have hnotLt : ¬ (toSigned .w32 z < 1) := by omega
  have hltEv : (SymTerm.app2 (.setp .lt { basic := .s, width := .w32 })
      (.var (.param paramOff .w32)) (.const 1)).evalVal (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ =
      some (.int 0) := by
    rw [SymTerm.evalVal]
    change (MemRead.load L.param paramOff .w32).bind _ = _
    rw [hz_ld]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, Cmp.eval, ITy.read, Option.map_some, Option.some.injEq, Val.int.injEq, hts1]
    simp [hnotLt]
  have hpnotEv : (SymTerm.app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
      (.var (.param paramOff .w32)) (.const 1))).evalVal (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ =
      some (.int 1) := by
    rw [SymTerm.evalVal, hltEv]
    simp [Option.bind_eq_bind, Fn1.evalVal, Fn1.isData, Fn1.eval]
  unfold evalInt
  rw [hlgEq, SymTerm.evalVal, hgbV, hpnotEv]
  simp [Option.bind_eq_bind, Fn2.evalVal, Fn2.isData, Fn2.eval]

/-- Pre-verified per-access nested-loop position summary (checked once per access in O(n)). -/
structure NestedAccData where
  isInner : Bool                   -- `false`: outer `[lp0, p]`, `[(0, tr0)]`; `true`: inner `[lp0, lp1, p]`, `[(1, tr1), (0, tr0)]`
  impLg0 : Bool                    -- `guardImplies a.guard lg0`
  impLg1 : Bool                    -- `guardImplies a.guard lg1`
  impBody : Bool                   -- `guardImplies a.guard cfg.gBody`
  notLast1 : Bool                  -- inner only: `checkInnerNotLastIter a.guard tr1`
  afterLead : Bool                 -- outer: `leadBp < p`; inner: `leadIdx < innerSubIdx`
  befOuterBars : List (Nat × Bool) -- `(oIdx, impOgb)` for sync `!a.engine` before outer bar `oIdx`
  aftOuterBars : List (Nat × Bool) -- `(oIdx, impOgb)` for after outer bar `oIdx`
  befInnerLoop : Bool              -- outer sync `!a.engine && p < lp1`
  aftInnerLoop : Bool              -- outer `lp1 < p`
  cp0InnerBars : List (Nat × Bool) -- outer `a.engine`: `(iIdx, impIgb)` waited at `k₁=0` before inner bar `iIdx`
  befInnerBars : List (Nat × Bool) -- inner sync `!a.engine`: `(iIdx, impIgb)` with `p ≤ ibp`
  cp1InnerBars : List (Nat × Bool) -- inner `a.engine`: `(iIdx, impIgb)` waited at `k₁+1` before inner bar `iIdx`
  aftInnerBars : List (Nat × Bool) -- inner: `(iIdx, impIgb)` with `ibp < p`
  deriving Repr

/-- Match `shiftIter1Sub1` (replaces `Var.iter 1` with `Var.iter 1 - 1`). -/
def shiftIter1Sub1 : SymTerm → SymTerm
  | .const z => .const z
  | .var (.iter 1) => .app2 (.zbin .sub .int) (.var (.iter 1)) (.const 1)
  | .var v => .var v
  | .unknown => .unknown
  | .app1 f a => .app1 f (shiftIter1Sub1 a)
  | .app2 f a b => .app2 f (shiftIter1Sub1 a) (shiftIter1Sub1 b)
  | .app3 f a b c => .app3 f (shiftIter1Sub1 a) (shiftIter1Sub1 b) (shiftIter1Sub1 c)

/-- Collect conjuncts of a `pbin .and` tree (structural). -/
def andConjuncts : SymTerm → List SymTerm
  | .app2 (.pbin .and) a b => andConjuncts a ++ andConjuncts b
  | g => [g]

/-- Check `gWt` holds at `[(1, 0), (0, k₀)]` whenever `g` holds at `[(0, k₀)]`:
every conjunct of `gWt` is either `Var.iter 1 == 0` or implied by `g` (and `noIter1Var`). -/
def guardImpliesAtIter1Zero (g : SymTerm) (gWt : SymTerm) : Bool :=
  (andConjuncts gWt).all fun c =>
    symTermEq c (.app2 (.zcmp .eq) (.var (.iter 1)) (.const 0)) ||
    (noIter1Var c && guardImplies g c)

/-- Check `gWt` holds at `[(1, k₁ + 1), (0, k₀)]` whenever `gIss` holds at `[(1, k₁), (0, k₀)]`:
every conjunct of `gWt` is either `1 ≤ Var.iter 1` or `shiftIter1Term (-1) c'` where `guardImplies gIss c'`. -/
def guardImpliesShift1Iter1 (gIss : SymTerm) (gWt : SymTerm) : Bool :=
  (andConjuncts gWt).all fun c =>
    symTermEq c (.app2 (.zcmp .le) (.const 1) (.var (.iter 1))) ||
    (shiftIter0Safe gIss && symTermEq c (shiftIter1Term (-1) gIss)) ||
    (guardConjuncts gIss).any (fun ci => shiftIter0Safe ci && symTermEq c (shiftIter1Term (-1) ci))

/-- Check outer `cpIssue` at `[lp0, pIss]` → outer `cpWait` (same `k₀`) before outer bar `oIdx`. -/
def checkAccOuterCpBeforeBar (body0 : List SyncItemSummary)
    (a : SharedAccessSummary) (pIss oIdx : Nat) : Bool :=
  a.engine &&
  body0.any fun item =>
    match item with
    | .op _ p' gIss (.cpIssue sl sl') _ =>
      p' == pIss && symTermEq sl sl' && noPartVar gIss &&
      guardImplies a.guard gIss &&
      body0.any fun witem =>
        match witem with
        | .op _ pWt gWt (.cpWait gr) _ =>
          symTermEq gr sl && guardImplies gIss gWt &&
          hasBodyCpWaitBeforeBarN pWt gWt sl oIdx body0
        | _ => false
    | _ => false

/-- Check outer `cpIssue` at `[lp0, pIss]` → inner `k₁ = 0` `cpWait` before inner bar `iIdx`. -/
def checkAccOuterCpToInner0 (body0 body1 : List SyncItemSummary)
    (a : SharedAccessSummary) (pIss iIdx : Nat) : Bool :=
  a.engine &&
  body0.any fun item =>
    match item with
    | .op _ p' gIss (.cpIssue sl sl') _ =>
      p' == pIss && symTermEq sl sl' && noPartVar gIss && noIter1Var sl &&
      guardImplies a.guard gIss &&
      body1.any fun witem =>
        match witem with
        | .op _ pWt gWt (.cpWait gr) _ =>
          symTermEq gr sl && guardImpliesAtIter1Zero gIss gWt &&
          hasBodyCpWaitBeforeBarN pWt gWt sl iIdx body1
        | _ => false
    | _ => false

/-- Check inner `d = 1` `cpIssue` at `[lp0, lp1, pIss]` → inner `k₁ + 1` `cpWait` before inner bar `iIdx`. -/
def checkAccInnerCpD1BeforeBar (body1 : List SyncItemSummary)
    (a : SharedAccessSummary) (pIss iIdx : Nat) : Bool :=
  a.engine &&
  body1.any fun item =>
    match item with
    | .op _ p' gIss (.cpIssue sl sl') _ =>
      p' == pIss && symTermEq sl sl' && noPartVar gIss && shiftIter0Safe sl &&
      guardImplies a.guard gIss &&
      body1.any fun witem =>
        match witem with
        | .op _ pWt gWt (.cpWait gr) _ =>
          (symTermEq gr (shiftIter1Sub1 sl) || symTermEq gr (shiftIter1Term (-1) sl)) &&
          guardImpliesShift1Iter1 gIss gWt &&
          hasBodyCpWaitBeforeBarN pWt gWt gr iIdx body1
        | _ => false
    | _ => false

/-- Verify one access's `NestedAccData` against its group's skeleton and `cfg`. -/
def checkNestedAccData (cfg : NestedLoopCfg) (sk : List NestedSkelItem)
    (a : SharedAccessSummary) (d : NestedAccData) : Bool :=
  match sk[cfg.outerIdx]? with
  | some (.loop 0 lp0 lg0 tr0 bSkel0 body0) =>
    match bSkel0[cfg.leadBarIdx]?, bSkel0[cfg.innerSubIdx]? with
    | some (.bar leadBp _), some (.loop 1 lp1 lg1 tr1 bSkel1 body1) =>
      (!d.impLg0 || guardImplies a.guard lg0) &&
      (!d.impLg1 || (if cfg.impLg1FromBody then d.impBody else guardImplies a.guard lg1)) &&
      (!d.impBody || guardImplies a.guard cfg.gBody) &&
      if !d.isInner then
        match a.syncPath, a.iters with
        | [lp0', p], [(0, tr0')] =>
          lp0 == lp0' && symTermEq tr0' tr0 && !d.notLast1 &&
          (!d.afterLead || leadBp < p) &&
          d.befOuterBars.all (fun (oIdx, imp) =>
            match bSkel0[oIdx]? with
            | some (.bar obp ogb) =>
              ((!a.engine && p ≤ obp) || checkAccOuterCpBeforeBar body0 a p oIdx) &&
              (!imp || guardImplies a.guard ogb)
            | _ => false) &&
          d.aftOuterBars.all (fun (oIdx, imp) =>
            match bSkel0[oIdx]? with
            | some (.bar obp ogb) => obp < p && (!imp || guardImplies a.guard ogb)
            | _ => false) &&
          (!d.befInnerLoop || (!a.engine && p < lp1)) &&
          (!d.aftInnerLoop || lp1 < p) &&
          d.cp0InnerBars.all (fun (iIdx, imp) =>
            match bSkel1[iIdx]? with
            | some (.bar _ igb) =>
              d.impBody &&
              (!imp || guardImplies a.guard igb) &&
              checkAccOuterCpToInner0 body0 body1 a p iIdx
            | _ => false) &&
          d.befInnerBars.isEmpty && d.cp1InnerBars.isEmpty && d.aftInnerBars.isEmpty
        | _, _ => false
      else
        match a.syncPath, a.iters with
        | [lp0', lp1', p], [(1, tr1'), (0, tr0')] =>
          lp0 == lp0' && lp1 == lp1' && symTermEq tr0' tr0 && symTermEq tr1' tr1 &&
          (!d.notLast1 || ((!cfg.allowNotEq0 || d.impBody) && checkInnerNotLastIter a.guard tr1 cfg.allowNotEq0)) &&
          (!d.afterLead || leadBp < lp1) &&
          d.befOuterBars.all (fun (oIdx, imp) =>
            match bSkel0[oIdx]? with
            | some (.bar obp ogb) => !a.engine && lp1 < obp && (!imp || guardImplies a.guard ogb)
            | _ => false) &&
          d.aftOuterBars.all (fun (oIdx, imp) =>
            match bSkel0[oIdx]? with
            | some (.bar obp ogb) => obp < lp1 && (!imp || guardImplies a.guard ogb)
            | _ => false) &&
          !d.befInnerLoop && !d.aftInnerLoop && d.cp0InnerBars.isEmpty &&
          d.befInnerBars.all (fun (iIdx, imp) =>
            match bSkel1[iIdx]? with
            | some (.bar ibp igb) => !a.engine && p ≤ ibp && (!imp || guardImplies a.guard igb)
            | _ => false) &&
          d.cp1InnerBars.all (fun (iIdx, imp) =>
            match bSkel1[iIdx]? with
            | some (.bar _ igb) =>
              (!imp || guardImplies a.guard igb) &&
              checkAccInnerCpD1BeforeBar body1 a p iIdx
            | _ => false) &&
          d.aftInnerBars.all (fun (iIdx, imp) =>
            match bSkel1[iIdx]? with
            | some (.bar ibp igb) => ibp < p && (!imp || guardImplies a.guard igb)
            | _ => false)
        | _, _ => false
    | _, _ => false
  | _ => false

/-- Pre-verify all group skeletons match `skel0`, `tr0`/`gLead`/`tr1` match, and every access matches `nestedAccs`. -/
def checkPrecompNestedTable (S : DrfSummary) (cfg : NestedLoopCfg)
    (tr0 gLead base : SymTerm) (nestedAccs : List NestedAccData) : Bool :=
  checkGroupPartition S &&
  nestedAccs.length == S.sharedAccesses.length &&
  isCtaUniformTerm cfg.gBody && noIter1Var cfg.gBody &&
  match S.sync.groups with
  | [] => false
  | g0 :: rest =>
    match extractNestedSkel S.sync.ntid g0.items with
    | none => false
    | some sk0 =>
      (match sk0[cfg.outerIdx]? with
       | some (.loop 0 _ lg0' tr0' bSkel0 _) =>
         noIterVar lg0' && symTermEq tr0' tr0 &&
         bSkel0.all (fun it => match it with | .bar _ ogb => noIter1Var ogb | _ => true) &&
         match bSkel0[cfg.leadBarIdx]?, bSkel0[cfg.innerSubIdx]? with
         | some (.bar _ gLead'), some (.loop 1 _ lg1' tr1' bSkel1 _) =>
           symTermEq gLead' gLead && noIter1Var lg1' &&
           (!cfg.impLg1FromBody || symTermEq lg1' cfg.lg1) &&
           noIterVar tr0' && noIterVar tr1' &&
           bSkel1.all (fun it => match it with | .bar _ igb => noIter1Var igb | _ => true) &&
           match matchInnerTripsBase tr1' with
           | some base' => symTermEq base' base && isCtaUniformTerm base'
           | none => false
         | _, _ => false
       | _ => false) &&
      rest.all (fun g =>
        match extractNestedSkel S.sync.ntid g.items with
        | some sk => nestedSkelEq sk sk0
        | none => false) &&
      (if rest.isEmpty then
         (S.sharedAccesses.zip nestedAccs).all fun (a, d) =>
           (a.group == 0) && checkNestedAccData cfg sk0 a d
       else
         (S.sharedAccesses.zip nestedAccs).all fun (a, d) =>
           match S.sync.groups[a.group]? with
           | some grp =>
             match extractNestedSkel S.sync.ntid grp.items with
             | some sk => checkNestedAccData cfg sk a d
             | none => false
           | none => false)

/-! ## 5. O(1) Pair Row Checker -/

structure NestedRow where
  idx : Nat
  acc : SharedAccessSummary
  nd : NestedAccData
  iv? : Option (ℤ × ℤ)
  piv? : Option ((ℤ × ℤ) × (ℤ × ℤ))
  pureRef? : Option (ℤ × Nat)
  mods : List (Nat × Nat)

def zipNestedRows : List SharedAccessSummary → List NestedAccData →
    List (Option (ℤ × ℤ)) → List (Option ((ℤ × ℤ) × (ℤ × ℤ))) →
    List (Option (ℤ × Nat)) → List (List (Nat × Nat)) → Nat → Option (List NestedRow)
  | [], [], [], [], [], [], _ => some []
  | a :: as, d :: ds, iv :: ivs, piv :: pivs, pr :: prs, ms :: mss, i =>
    (zipNestedRows as ds ivs pivs prs mss (i + 1)).map
      ({ idx := i, acc := a, nd := d, iv? := iv, piv? := piv, pureRef? := pr, mods := ms } :: ·)
  | _, _, _, _, _, _, _ => none

private def checkNestedRow (f : NestedRow → NestedRow → NestedPairRule → Bool) (x : NestedRow) :
    List NestedRow → List NestedPairRule → Bool
  | [], [] => true
  | y :: ys, r :: rs => f x y r && checkNestedRow f x ys rs
  | _, _ => false

private def checkNestedUpperRows (f : Bool → NestedRow → NestedRow → NestedPairRule → Bool) :
    List NestedRow → List (List NestedPairRule) → Bool
  | [], [] => true
  | x :: xs, row :: rows =>
    (match row with
     | r0 :: rs => f true x x r0 && checkNestedRow (f false) x xs rs
     | [] => false) &&
    checkNestedUpperRows f xs rows
  | _, _ => false

private def checkPureTidMode2 (poolMm : List (Option (Nat × Nat)))
    (disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ))
    (row₁ row₂ : NestedRow) (mode : Nat) : Bool :=
  match row₁.pureRef?, row₂.pureRef? with
  | some (o₁, idx₁), some (o₂, idx₂) =>
    let delta := (o₂ - o₁) % 4294967296
    (mode != 1 &&
      match poolMm[idx₁]?, poolMm[idx₂]? with
      | some mm₁, some mm₂ => checkBoundsDisj32N mm₁ mm₂ row₁.acc.bytes row₂.acc.bytes delta
      | _, _ => false) ||
    disjs.contains (mode, idx₁, row₁.acc.parts, row₁.acc.bytes, idx₂, row₂.acc.parts, row₂.acc.bytes, delta)
  | _, _ => false

private def checkNestedSplitTid (S : DrfSummary) (inLoop isSame : Bool)
    (poolMm : List (Option (Nat × Nat)))
    (disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ))
    (row₁ row₂ : NestedRow) (diff : DiffTidRule) (sm : LoopSameTidRule) : Bool :=
  let diffOk := match diff with
    | .pureTid => checkPureTidMode2 poolMm disjs row₁ row₂ 2
    | .pureTidMod m =>
      decide (3 ≤ m) &&
      match row₁.mods.find? (·.1 == m), row₂.mods.find? (·.1 == m) with
      | some (_, idx₁), some (_, idx₂) =>
        disjs.contains (m, idx₁, 1, row₁.acc.bytes, idx₂, 1, row₂.acc.bytes, 0)
      | _, _ => false
  let sameOk := match sm with
    | .diffGroups => (activeTids S.ntid row₁.acc.guard).all (fun t => !pureTidAllowed row₂.acc.guard t)
    | .guardContra =>
      if inLoop then guardsContradictSameTidIter row₁.acc.guard row₂.acc.guard
      else guardsContradictSameTid row₁.acc.guard row₂.acc.guard
    | .progOrder =>
      row₁.acc.group == row₂.acc.group &&
      (inLoop || (row₁.acc.iters.isEmpty && row₂.acc.iters.isEmpty)) &&
      match row₁.acc.syncPath, row₂.acc.syncPath with
      | [lp0a, p₁], [lp0b, p₂] =>
        lp0a == lp0b &&
        ((!row₁.acc.engine && (row₁.acc.async || !row₂.acc.async) && (p₁ < p₂ || (p₁ == p₂ && row₁.acc.syncOrder < row₂.acc.syncOrder))) ||
         (!row₂.acc.engine && (row₂.acc.async || !row₁.acc.async) && (p₂ < p₁ || (p₂ == p₁ && row₂.acc.syncOrder < row₁.acc.syncOrder))))
      | [lp0a, lp1a, p₁], [lp0b, lp1b, p₂] =>
        lp0a == lp0b && lp1a == lp1b &&
        ((!row₁.acc.engine && (row₁.acc.async || !row₂.acc.async) && (p₁ < p₂ || (p₁ == p₂ && row₁.acc.syncOrder < row₂.acc.syncOrder))) ||
         (!row₂.acc.engine && (row₂.acc.async || !row₁.acc.async) && (p₂ < p₁ || (p₂ == p₁ && row₂.acc.syncOrder < row₁.acc.syncOrder))))
      | _, _ => false
    | .selfPartDisj =>
      isSame && (inLoop || row₁.acc.iters.isEmpty) && checkSelfPartDisj row₁.acc
  diffOk && sameOk

private def checkOuterCrossOne (cfg : NestedLoopCfg) (a₁ a₂ : SharedAccessSummary)
    (d₁ d₂ : NestedAccData) : OuterCrossRule → Bool
  | .viaOuterToLead oIdx =>
    d₂.afterLead && d₂.impBody &&
    (d₁.befOuterBars.any (fun (o, imp) => o == oIdx && imp))
  | .viaCp0ToLead iIdx =>
    !d₁.isInner && d₁.impLg1 && d₂.afterLead && d₂.impBody &&
    (d₁.cp0InnerBars.any (fun (i, imp) => i == iIdx && imp))
  | .viaCp1ToLead iIdx =>
    d₁.isInner && d₁.impLg1 && d₁.notLast1 && d₂.afterLead && d₂.impBody &&
    (d₁.cp1InnerBars.any (fun (i, imp) => i == iIdx && imp))
  | .viaLeadOnly =>
    !a₁.engine && d₂.afterLead && d₂.impBody
  | .viaInnerBar iIdx =>
    !a₁.engine && d₂.isInner && d₂.impLg1 &&
    (d₂.aftInnerBars.any (fun (i, imp) => i == iIdx && imp))
  | .viaCp0ToInner iIdx₁ iIdx₂ =>
    !d₁.isInner && d₁.impLg1 && d₂.isInner && d₂.impLg1 &&
    (d₁.cp0InnerBars.any (fun (i, imp) => i == iIdx₁ && imp)) &&
    (d₂.aftInnerBars.any (fun (i, imp) => i == iIdx₂ && imp))
  | .viaCp1ToInner iIdx₁ iIdx₂ =>
    d₁.isInner && d₁.impLg1 && d₁.notLast1 && d₂.isInner && d₂.impLg1 &&
    (d₁.cp1InnerBars.any (fun (i, imp) => i == iIdx₁ && imp)) &&
    (d₂.aftInnerBars.any (fun (i, imp) => i == iIdx₂ && imp))
  | .viaCp0ToOuter iIdx oIdx =>
    !d₁.isInner && d₁.impLg1 &&
    (d₁.cp0InnerBars.any (fun (i, imp) => i == iIdx && imp)) &&
    (d₂.aftOuterBars.any (fun (o, imp) => o == oIdx && imp))
  | .viaCp1ToOuter iIdx oIdx =>
    d₁.isInner && d₁.impLg1 && d₁.notLast1 &&
    (d₁.cp1InnerBars.any (fun (i, imp) => i == iIdx && imp)) &&
    (d₂.aftOuterBars.any (fun (o, imp) => o == oIdx && imp))
  | .viaOuterBar oIdx =>
    !a₁.engine && (d₂.aftOuterBars.any (fun (o, imp) => o == oIdx && imp))

private def checkInnerCrossOne (a₁ a₂ : SharedAccessSummary)
    (d₁ d₂ : NestedAccData) : InnerCrossRule → Bool
  | .syncViaBar iIdx =>
    !a₁.engine && d₂.aftInnerBars.any (fun (i, imp) => i == iIdx && imp)
  | .cpD1ViaBar iIdx₁ iIdx₂ =>
    d₁.notLast1 && iIdx₁ ≤ iIdx₂ &&
    (d₁.cp1InnerBars.any (fun (i, imp) => i == iIdx₁ && imp)) &&
    (d₂.aftInnerBars.any (fun (i, imp) => i == iIdx₂ && imp))

def checkNestedPairRowRule (S : DrfSummary) (cfg : NestedLoopCfg)
    (poolMm : List (Option (Nat × Nat)))
    (disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ))
    (isSame : Bool) (row₁ row₂ : NestedRow) : NestedPairRule → Bool
  | .readOnly => !(row₁.acc.write || row₂.acc.write)
  | .benignSameAddr => checkBenignSameAddr row₁.acc row₂.acc
  | .intervalDisj =>
    checkIntervalDisjCached row₁.iv? row₂.iv? row₁.acc.bytes row₂.acc.bytes
  | .pureTidAll =>
    checkPureTidMode2 poolMm disjs row₁ row₂ 0
  | .pureTidModAll m =>
    decide (3 ≤ m) &&
    match row₁.mods.find? (·.1 == m), row₂.mods.find? (·.1 == m) with
    | some (_, idx₁), some (_, idx₂) =>
      disjs.contains (m, idx₁, 1, row₁.acc.bytes, idx₂, 1, row₂.acc.bytes, 1)
    | _, _ => false
  | .pureTidSelf =>
    isSame && row₁.acc.iters.isEmpty && checkPureTidMode2 poolMm disjs row₁ row₁ 1
  | .splitTid diff sm =>
    checkNestedSplitTid S false isSame poolMm disjs row₁ row₂ diff sm
  | .sameOuter fwd bwd same =>
    (row₁.acc.async == row₂.acc.async) &&
    (row₁.nd.impLg0 || row₂.nd.impLg0) &&
    checkOuterCrossOne cfg row₁.acc row₂.acc row₁.nd row₂.nd fwd &&
    checkOuterCrossOne cfg row₂.acc row₁.acc row₂.nd row₁.nd bwd &&
    match same with
    | .outerBar dir oIdx =>
      let (da, db) := if dir then (row₁.nd, row₂.nd) else (row₂.nd, row₁.nd)
      (da.befOuterBars.any (fun (o, imp) => o == oIdx && imp)) &&
      (db.aftOuterBars.any (fun (o, imp) => o == oIdx && imp))
    | .cp0ToOuterBar dir iIdx oIdx =>
      let (da, db) := if dir then (row₁.nd, row₂.nd) else (row₂.nd, row₁.nd)
      !da.isInner && da.impLg1 && cfg.innerSubIdx < oIdx &&
      (da.cp0InnerBars.any (fun (i, imp) => i == iIdx && imp)) &&
      (db.aftOuterBars.any (fun (o, imp) => o == oIdx && imp))
    | .cp1ToOuterBar dir iIdx oIdx =>
      let (da, db) := if dir then (row₁.nd, row₂.nd) else (row₂.nd, row₁.nd)
      da.isInner && da.impLg1 && da.notLast1 && cfg.innerSubIdx < oIdx &&
      (da.cp1InnerBars.any (fun (i, imp) => i == iIdx && imp)) &&
      (db.aftOuterBars.any (fun (o, imp) => o == oIdx && imp))
    | .outerToInnerBar dir isCp iIdx =>
      let (da, db) := if dir then (row₁.nd, row₂.nd) else (row₂.nd, row₁.nd)
      !da.isInner && db.isInner && db.impLg1 &&
      (db.aftInnerBars.any (fun (i, imp) => i == iIdx && imp)) &&
      (if isCp then da.cp0InnerBars.any (fun (i, imp) => i == iIdx && imp) else da.befInnerLoop)
    | .sameInner fwdIn bwdIn smIn =>
      row₁.nd.isInner && row₂.nd.isInner && (row₁.nd.impLg1 || row₂.nd.impLg1) &&
      checkInnerCrossOne row₁.acc row₂.acc row₁.nd row₂.nd fwdIn &&
      checkInnerCrossOne row₂.acc row₁.acc row₂.nd row₁.nd bwdIn &&
      match smIn with
      | .bar dir iIdx =>
        let (da, db) := if dir then (row₁.nd, row₂.nd) else (row₂.nd, row₁.nd)
        (da.befInnerBars.any (fun (i, imp) => i == iIdx && imp)) &&
        (db.aftInnerBars.any (fun (i, imp) => i == iIdx && imp))
      | .intervalDisj =>
        checkIntervalDisjCached row₁.iv? row₂.iv? row₁.acc.bytes row₂.acc.bytes
      | .parityIvDisj =>
        (row₁.nd.notLast1 || row₂.nd.notLast1) &&
        match row₁.piv?, row₂.piv? with
        | some (p0a, p1a), some (p0b, p1b) =>
          checkIntervalDisjCached (some p0a) (some p0b) row₁.acc.bytes row₂.acc.bytes &&
          checkIntervalDisjCached (some p1a) (some p1b) row₁.acc.bytes row₂.acc.bytes
        | _, _ => false
      | .pureTidAll =>
        checkPureTidMode2 poolMm disjs row₁ row₂ 0
      | .pureTidSelf =>
        isSame && checkPureTidMode2 poolMm disjs row₁ row₁ 1
      | .splitTid diff sm =>
        checkNestedSplitTid S true isSame poolMm disjs row₁ row₂ diff sm
    | .intervalDisj =>
      checkIntervalDisjCached row₁.iv? row₂.iv? row₁.acc.bytes row₂.acc.bytes
    | .pureTidAll =>
      checkPureTidMode2 poolMm disjs row₁ row₂ 0
    | .pureTidSelf =>
      isSame && !row₁.nd.isInner && checkPureTidMode2 poolMm disjs row₁ row₁ 1
    | .splitTid diff sm =>
      !row₁.nd.isInner && !row₂.nd.isInner &&
      checkNestedSplitTid S true isSame poolMm disjs row₁ row₂ diff sm

def DrfSummary.checkNestedPairRows (S : DrfSummary) (cfg : NestedLoopCfg)
    (nestedAccs : List NestedAccData)
    (ivs : List (Option (ℤ × ℤ)))
    (pivs : List (Option ((ℤ × ℤ) × (ℤ × ℤ))))
    (pool : List (List (Nat × ℤ)))
    (pureTable : List (Option (ℤ × Nat)))
    (modTable : List (List (Nat × Nat)))
    (disjTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ))
    (rows : List (List NestedPairRule)) : Bool :=
  S.sync.groups.all (fun g => DlfSummary.itemsNoExplicitWaitRound (barObjId 0) g.items) &&
  forceOptNatPairListRevK (pool.map fun vs => poolMinMaxN (poolToNat vs)) [] fun poolMm =>
  match zipNestedRows S.sharedAccesses nestedAccs ivs pivs pureTable modTable 0 with
  | some nrows =>
    checkNestedUpperRows (checkNestedPairRowRule S cfg poolMm disjTable) nrows rows
  | none => false

/-! ## 6. Soundness Proofs & Master Theorem -/

private theorem validIters_single0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tr0 : SymTerm}
    {it : List (Nat × Nat)} (hv : DrfSummary.ValidIters env M₀ [(0, tr0)] it) :
    ∃ k₀, it = [(0, k₀)] ∧ k₀ < ((evalInt (iterListEnv env it) M₀ tr0).getD (0 : ℤ)).toNat := by
  obtain ⟨hmap, hbd⟩ := hv
  cases it with
  | nil => simp at hmap
  | cons p rest =>
    cases rest with
    | cons _ _ => simp at hmap
    | nil =>
      rcases p with ⟨d, k₀⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      subst hmap
      obtain ⟨n, hn, hlt⟩ := hbd 0 tr0 k₀ (List.mem_cons_self ..) (List.mem_cons_self ..)
      refine ⟨k₀, rfl, ?_⟩
      rw [hn]; simp only [Option.getD_some]; omega

private theorem validIters_pair10 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tr0 tr1 : SymTerm}
    {it : List (Nat × Nat)} (hv : DrfSummary.ValidIters env M₀ [(1, tr1), (0, tr0)] it) :
    ∃ k₀ k₁, it = [(1, k₁), (0, k₀)] ∧
      k₀ < ((evalInt (iterListEnv env it) M₀ tr0).getD (0 : ℤ)).toNat ∧
      k₁ < ((evalInt (iterListEnv env it) M₀ tr1).getD (0 : ℤ)).toNat := by
  obtain ⟨hmap, hbd⟩ := hv
  cases it with
  | nil => simp at hmap
  | cons p1 rest =>
    cases rest with
    | nil => simp at hmap
    | cons p0 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hmap
      | nil =>
        rcases p1 with ⟨d1, k1⟩; rcases p0 with ⟨d0, k0⟩
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        obtain ⟨n0, hn0, hlt0⟩ := hbd 0 tr0 k0 (by simp) (by simp)
        obtain ⟨n1, hn1, hlt1⟩ := hbd 1 tr1 k1 (by simp) (by simp)
        refine ⟨k0, k1, rfl, ?_, ?_⟩
        · rw [hn0]; simp only [Option.getD_some]; omega
        · rw [hn1]; simp only [Option.getD_some]; omega

private theorem progPosLt_outer_lt {lp0 p1 p2 k01 k02 : Nat} {r1 r2 : List Nat}
    {it1 it2 : List (Nat × Nat)}
    (hl1 : it1.lookup 0 = some k01) (hl2 : it2.lookup 0 = some k02) (hlt : k01 < k02) :
    ProgramPosLt (lp0 :: p1 :: r1) it1 (lp0 :: p2 :: r2) it2 := by
  unfold ProgramPosLt programPosCmp
  simp [hl1, hl2, hlt]

private theorem progPosLe_outer_lt {lp0 p1 p2 k01 k02 : Nat} {r1 r2 : List Nat}
    {it1 it2 : List (Nat × Nat)}
    (hl1 : it1.lookup 0 = some k01) (hl2 : it2.lookup 0 = some k02) (hlt : k01 < k02) :
    ProgramPosLe (lp0 :: p1 :: r1) it1 (lp0 :: p2 :: r2) it2 :=
  Or.inl (progPosLt_outer_lt hl1 hl2 hlt)

private theorem progPosLt_outer_same_p {lp0 p1 p2 k0 : Nat} {r1 r2 : List Nat}
    {it1 it2 : List (Nat × Nat)}
    (hl1 : it1.lookup 0 = some k0) (hl2 : it2.lookup 0 = some k0) (hlt : p1 < p2) :
    ProgramPosLt (lp0 :: p1 :: r1) it1 (lp0 :: p2 :: r2) it2 := by
  unfold ProgramPosLt programPosCmp
  simp [hl1, hl2, programPosCmp, hlt]

private theorem progPosLe_outer_same_p {lp0 p1 p2 k0 : Nat} {it1 it2 : List (Nat × Nat)}
    (hl1 : it1.lookup 0 = some k0) (hl2 : it2.lookup 0 = some k0) (hle : p1 ≤ p2) :
    ProgramPosLe [lp0, p1] it1 [lp0, p2] it2 := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · right; unfold programPosCmp; simp [hl1, hl2, programPosCmp]
  · left; exact progPosLt_outer_same_p hl1 hl2 hlt

private theorem progPosLt_inner_lt {lp0 lp1 p1 p2 k0 k11 k12 : Nat} (hlt : k11 < k12) :
    ProgramPosLt [lp0, lp1, p1] [(1, k11), (0, k0)] [lp0, lp1, p2] [(1, k12), (0, k0)] := by
  unfold ProgramPosLt programPosCmp; simp [List.lookup, programPosCmp, hlt]

private theorem progPosLe_inner_lt {lp0 lp1 p1 p2 k0 k11 k12 : Nat} (hlt : k11 < k12) :
    ProgramPosLe [lp0, lp1, p1] [(1, k11), (0, k0)] [lp0, lp1, p2] [(1, k12), (0, k0)] :=
  Or.inl (progPosLt_inner_lt hlt)

private theorem progPosLt_inner_same_p {lp0 lp1 p1 p2 k0 k1 : Nat} (hlt : p1 < p2) :
    ProgramPosLt [lp0, lp1, p1] [(1, k1), (0, k0)] [lp0, lp1, p2] [(1, k1), (0, k0)] := by
  unfold ProgramPosLt programPosCmp; simp [List.lookup, programPosCmp, hlt]

private theorem progPosLe_inner_same_p {lp0 lp1 p1 p2 k0 k1 : Nat} (hle : p1 ≤ p2) :
    ProgramPosLe [lp0, lp1, p1] [(1, k1), (0, k0)] [lp0, lp1, p2] [(1, k1), (0, k0)] := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · right; unfold programPosCmp; simp [List.lookup, programPosCmp]
  · left; exact progPosLt_inner_same_p hlt

private theorem evalInt_of_andConjuncts_n {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {g : SymTerm}, (∀ c ∈ andConjuncts g, evalInt env M₀ c = some 1) → evalInt env M₀ g = some 1
  | .const z, h => h _ (by simp [andConjuncts])
  | .var v, h => h _ (by simp [andConjuncts])
  | .unknown, h => h _ (by simp [andConjuncts])
  | .app1 f a, h => h _ (by simp [andConjuncts])
  | .app2 f a b, h => by
    cases f with
    | pbin op =>
      cases op with
      | and =>
        have ha := evalInt_of_andConjuncts_n (g := a) (fun c hc => h c (by simp [andConjuncts, hc]))
        have hb := evalInt_of_andConjuncts_n (g := b) (fun c hc => h c (by simp [andConjuncts, hc]))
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
              | _ => simp at hb
            | _ => simp at ha
      | _ => exact h _ (by simp [andConjuncts])
    | _ => exact h _ (by simp [andConjuncts])
  | .app3 f a b c, h => h _ (by simp [andConjuncts])

private theorem evalInt_guardImpliesAtIter1Zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {k₀ : Nat} {g gWt : SymTerm}
    (hg : evalInt (iterListEnv env [(0, k₀)]) M₀ g = some 1)
    (hchk : guardImpliesAtIter1Zero g gWt = true) :
    evalInt (iterListEnv env [(1, 0), (0, k₀)]) M₀ gWt = some 1 := by
  apply evalInt_of_andConjuncts_n
  intro c hc
  have h1 := List.all_eq_true.mp hchk c hc
  rcases Bool.or_eq_true_iff.mp h1 with heq | hand
  · rw [(symTermEq_iff _ _).mp heq]
    simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, Fn2.evalVal, Cmp.eval]
  · simp only [Bool.and_eq_true] at hand
    rw [evalInt_noIter1Var M₀ 0 k₀ hand.1]
    exact evalInt_guardImplies hand.2 hg

private theorem evalInt_guardImpliesShift1Iter1 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {k₀ k₁ : Nat} {gIss gWt : SymTerm}
    (hg : evalInt (iterListEnv env [(1, k₁), (0, k₀)]) M₀ gIss = some 1)
    (hchk : guardImpliesShift1Iter1 gIss gWt = true) :
    evalInt (iterListEnv env [(1, k₁ + 1), (0, k₀)]) M₀ gWt = some 1 := by
  apply evalInt_of_andConjuncts_n
  intro c hc
  have h1 := List.all_eq_true.mp hchk c hc
  rcases Bool.or_eq_true_iff.mp h1 with h12 | hany
  · rcases Bool.or_eq_true_iff.mp h12 with hle | hfull
    · rw [(symTermEq_iff _ _).mp hle]
      simp [evalInt, SymTerm.evalVal, iterListEnv, List.lookup, Fn2.evalVal, Cmp.eval]
    · simp only [Bool.and_eq_true] at hfull
      rw [(symTermEq_iff _ _).mp hfull.2]
      have hs := evalInt_shiftIter1Term env M₀ [(0, k₀)] (by omega : 1 ≤ k₁ + 1) hfull.1
      simpa [Nat.add_sub_cancel, hg] using hs
  · obtain ⟨ci, hciM, hciOk⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true] at hciOk
    rw [(symTermEq_iff _ _).mp hciOk.2]
    have hs := evalInt_shiftIter1Term env M₀ [(0, k₀)] (by omega : 1 ≤ k₁ + 1) hciOk.1
    simpa [Nat.add_sub_cancel, evalInt_guardConjuncts hg ci hciM] using hs

private theorem evalVal_shiftIter1Sub1 (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {k₁ : Nat} :
    ∀ {x : SymTerm}, shiftIter0Safe x = true →
      (shiftIter1Sub1 x).evalVal (iterListEnv env ((1, k₁ + 1) :: iters)) M₀ =
        x.evalVal (iterListEnv env ((1, k₁) :: iters)) M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, _ => by
    cases v with
    | iter d =>
      cases d with
      | zero => rfl
      | succ d' =>
        cases d' with
        | zero =>
          change (shiftIter1Sub1 (.var (.iter 1))).evalVal (iterListEnv env ((1, k₁ + 1) :: iters)) M₀ =
            (SymTerm.var (.iter 1)).evalVal (iterListEnv env ((1, k₁) :: iters)) M₀
          simp only [shiftIter1Sub1, SymTerm.evalVal, iterListEnv, List.lookup, beq_self_eq_true,
            Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, ZBin.evalInt, ZTy.holds,
            Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
            Option.some.injEq, Val.int.injEq]
          omega
        | succ _ => rfl
    | _ => rfl
  | .app1 f a, h => by
    simp only [shiftIter0Safe] at h
    simp only [shiftIter1Sub1, SymTerm.evalVal, evalVal_shiftIter1Sub1 env M₀ iters h]
  | .app2 f a b, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    simp only [shiftIter1Sub1, SymTerm.evalVal,
      evalVal_shiftIter1Sub1 env M₀ iters h.1, evalVal_shiftIter1Sub1 env M₀ iters h.2]
    cases a.evalVal (iterListEnv env ((1, k₁) :: iters)) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (iterListEnv env ((1, k₁) :: iters)) M₀ with
      | none => rfl
      | some vb =>
        cases f with
        | initElem tr w => cases va <;> cases vb <;> rfl
        | carried _ _ _ | cutValue _ _ | readOf _ _ _ => cases va <;> cases vb <;> rfl
        | _ => cases va <;> cases vb <;> rfl
  | .app3 f a b c, h => by
    simp only [shiftIter0Safe, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    cases f <;> try (simp [isNoEnvFn3] at hf; done)
    all_goals
      simp only [shiftIter1Sub1, SymTerm.evalVal,
        evalVal_shiftIter1Sub1 env M₀ iters ha,
        evalVal_shiftIter1Sub1 env M₀ iters hb,
        evalVal_shiftIter1Sub1 env M₀ iters hc]

private theorem intMod32Nat_eq_n (z : ℤ) : intMod32Nat z = (z % 4294967296).toNat := by
  cases z with
  | ofNat n =>
    dsimp only [intMod32Nat]
    split_ifs with hb
    · have := Nat.le_of_ble_eq_true hb
      change n = ((n : ℤ) % 4294967296).toNat; omega
    · have : ¬(n ≤ 4294967295) := fun h => hb (Nat.ble_eq.mpr h)
      change n % 4294967296 = ((n : ℤ) % 4294967296).toNat; omega
  | negSucc _ => rfl

private theorem precompDisjMode_get_n {pool : List (List (Nat × ℤ))}
    {disjs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    (h : checkPrecompDisjMode pool disjs = true) :
    (∀ {idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat} {delta : ℤ} {vs₁ vs₂ : List (Nat × ℤ)},
      (0, idx₁, p₁, b₁, idx₂, p₂, b₂, delta) ∈ disjs →
      pool[idx₁]? = some vs₁ → pool[idx₂]? = some vs₂ →
      ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (false = true → k₁ ≠ k₂) →
        DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂) ∧
    (∀ {idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat} {delta : ℤ} {vs₁ vs₂ : List (Nat × ℤ)},
      (1, idx₁, p₁, b₁, idx₂, p₂, b₂, delta) ∈ disjs →
      pool[idx₁]? = some vs₁ → pool[idx₂]? = some vs₂ →
      ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (true = true → k₁ ≠ k₂) →
        DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂) ∧
    (∀ {idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat} {delta : ℤ} {vs₁ vs₂ : List (Nat × ℤ)},
      (2, idx₁, p₁, b₁, idx₂, p₂, b₂, delta) ∈ disjs →
      pool[idx₁]? = some vs₁ → pool[idx₂]? = some vs₂ →
      ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → k₁ / p₁ ≠ k₂ / p₂ →
        DisjointMod 4294967296 x₁ b₁ (if delta == 0 then x₂ else (x₂ + delta) % 4294967296) b₂) ∧
    (∀ {m idx₁ p₁ b₁ idx₂ p₂ b₂ : Nat} {vs₁ vs₂ : List (Nat × ℤ)},
      m ≥ 3 → (m, idx₁, p₁, b₁, idx₂, p₂, b₂, 0) ∈ disjs →
      pool[idx₁]? = some vs₁ → pool[idx₂]? = some vs₂ →
      ∀ t₁ r₁ t₂ r₂, (t₁, r₁) ∈ vs₁ → (t₂, r₂) ∈ vs₂ → (true = true → t₁ ≠ t₂) →
        ∀ a b : ℤ, a % (m : ℤ) = r₁ → b % (m : ℤ) = r₂ →
        DisjointMod 4294967296 a b₁ b b₂) := by
  unfold checkPrecompDisjMode at h
  rw [forceNatPoolRevK_eq, forceOptNatPairListRevK_eq, forceNatPoolRevK_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx₁ p₁ b₁ idx₂ p₂ b₂ delta vs₁ vs₂ hmem hp₁ hp₂
    have hm := List.all_eq_true.mp h _ hmem
    simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_map, hp₁, hp₂, Option.map_some] at hm
    split_ifs at hm with hbb
    · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
    · exact checkPureTidN_sound hm
  · intro idx₁ p₁ b₁ idx₂ p₂ b₂ delta vs₁ vs₂ hmem hp₁ hp₂
    have hm := List.all_eq_true.mp h _ hmem
    simp only [show (1 == 0) = false by decide, show (1 == 1) = true by decide, Bool.false_eq_true,
      ↓reduceIte, List.getElem?_map, hp₁, hp₂, Option.map_some] at hm
    split_ifs at hm with hbb
    · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
    · exact checkPureTidN_sound hm
  · intro idx₁ p₁ b₁ idx₂ p₂ b₂ delta vs₁ vs₂ hmem hp₁ hp₂
    have hm := List.all_eq_true.mp h _ hmem
    simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, show (2 == 2) = true by decide,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_map, hp₁, hp₂, Option.map_some, Bool.and_eq_true] at hm
    obtain ⟨_, hm⟩ := hm
    by_cases hbb : checkBoundsDisj32N (poolMinMaxN (poolToNat vs₁)) (poolMinMaxN (poolToNat vs₂)) b₁ b₂ delta = true
    · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
    · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hm
      intro k₁ x₁ k₂ x₂ hm₁ hm₂ hdiv
      have hmem1 : (k₁, intMod32Nat x₁) ∈ sortPoolEntryN (poolToNat vs₁) :=
        mem_sortPoolEntryN (List.mem_map.mpr ⟨(k₁, x₁), hm₁, rfl⟩)
      have hmem2 : (k₂, intMod32Nat x₂) ∈ sortPoolEntryN (poolToNat vs₂) :=
        mem_sortPoolEntryN (List.mem_map.mpr ⟨(k₂, x₂), hm₂, rfl⟩)
      have hy1 : (k₁ / p₁, intMod32Nat x₁) ∈
          (if Nat.beq p₁ 1 then sortPoolEntryN (poolToNat vs₁)
           else (sortPoolEntryN (poolToNat vs₁)).map fun (k, a) => (k / p₁, a)) := by
        cases hbeq1 : Nat.beq p₁ 1 with
        | true =>
          have hp1 : p₁ = 1 := Nat.eq_of_beq_eq_true hbeq1
          subst hp1; simp only [↓reduceIte, Nat.div_one]; exact hmem1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.mem_map.mpr ⟨(k₁, intMod32Nat x₁), hmem1, rfl⟩
      have hy2 : (k₂ / p₂, intMod32Nat x₂) ∈
          (if Nat.beq p₂ 1 then sortPoolEntryN (poolToNat vs₂)
           else (sortPoolEntryN (poolToNat vs₂)).map fun (k, a) => (k / p₂, a)) := by
        cases hbeq2 : Nat.beq p₂ 1 with
        | true =>
          have hp2 : p₂ = 1 := Nat.eq_of_beq_eq_true hbeq2
          subst hp2; simp only [↓reduceIte, Nat.div_one]; exact hmem2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.mem_map.mpr ⟨(k₂, intMod32Nat x₂), hmem2, rfl⟩
      exact checkPureTidN_sound_gen hm hy1 hy2 (fun _ => hdiv)
  · intro m idx₁ p₁ b₁ idx₂ p₂ b₂ vs₁ vs₂ hm3 hmem hp₁ hp₂
    have hm := List.all_eq_true.mp h _ hmem
    have hne0 : (m == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (m == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (m == 2) = false := beq_false_of_ne (by omega)
    simp only [hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      List.getElem?_map, hp₁, hp₂, Option.map_some, Bool.or_eq_true] at hm
    rcases hm with hfast | hslow
    · intro t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b ha hb
      exact checkPureTidModN_sound hfast t₁ r₁ t₂ r₂ hm₁ hm₂ hne a b
        (by rw [← ha, Int.emod_emod]) (by rw [← hb, Int.emod_emod])
    · exact checkPureTidModCached_sound hslow

private theorem checkNestedUpperRows_get {f : Bool → NestedRow → NestedRow → NestedPairRule → Bool} :
    ∀ {xs : List NestedRow} {rows : List (List NestedPairRule)},
      checkNestedUpperRows f xs rows = true →
      ∀ {i j : Nat} {x y : NestedRow},
        i ≤ j → xs[i]? = some x → xs[j]? = some y →
        ∃ r, f (decide (i = j)) x y r = true
  | [], [], _, _, _, _, _, _, hi, _ => by simp at hi
  | x :: xs, row :: rows, h, 0, j, x', y', _, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    simp only [checkNestedUpperRows, Bool.and_eq_true] at h
    cases row with
    | nil => cases h.1
    | cons r0 rs =>
      simp only [Bool.and_eq_true] at h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy
        exact ⟨r0, h.1.1⟩
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hy
        have go : ∀ {ys : List NestedRow} {rs' : List NestedPairRule},
            checkNestedRow (f false) x ys rs' = true →
            ∀ {k : Nat} {z : NestedRow}, ys[k]? = some z → ∃ r, f false x z r = true := by
          intro ys
          induction ys with
          | nil => intro rs' _ k z hz; simp at hz
          | cons u us ihu =>
            intro rs' hr k z hz
            cases rs' with
            | nil => cases hr
            | cons r' rt =>
              simp only [checkNestedRow, Bool.and_eq_true] at hr
              cases k with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hz; subst hz
                exact ⟨r', hr.1⟩
              | succ k' =>
                simp only [List.getElem?_cons_succ] at hz
                exact ihu hr.2 hz
        exact go h.1.2 hy
  | x :: xs, row :: rows, h, i + 1, j, x', y', hle, hx, hy => by
    cases j with
    | zero => omega
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hx hy
      simp only [checkNestedUpperRows, Bool.and_eq_true] at h
      obtain ⟨r, hr⟩ := checkNestedUpperRows_get h.2 (by omega : i ≤ j') hx hy
      refine ⟨r, ?_⟩
      simpa [show decide (i + 1 = j' + 1) = decide (i = j') by
        by_cases h1 : i = j' <;> simp [h1]] using hr
  | [], _ :: _, h, _, _, _, _, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _, _, _, _, _ => by cases h

private theorem zipNestedRows_get {as : List SharedAccessSummary} {ds : List NestedAccData}
    {ivs : List (Option (ℤ × ℤ))} {pivs : List (Option ((ℤ × ℤ) × (ℤ × ℤ)))}
    {prs : List (Option (ℤ × Nat))} {mss : List (List (Nat × Nat))} {base : Nat} {rs : List NestedRow}
    (h : zipNestedRows as ds ivs pivs prs mss base = some rs) :
    ∀ {i : Nat} {a : SharedAccessSummary}, as[i]? = some a →
      ∃ row, rs[i]? = some row ∧ row.idx = base + i ∧ row.acc = a ∧
        ds[i]? = some row.nd ∧ ivs[i]? = some row.iv? ∧ pivs[i]? = some row.piv? ∧
        prs[i]? = some row.pureRef? ∧ mss[i]? = some row.mods := by
  induction as generalizing ds ivs pivs prs mss base rs with
  | nil => intro i a ha; simp at ha
  | cons a' as' ih =>
    cases ds with | nil => cases h | cons d' ds' =>
    cases ivs with | nil => cases h | cons iv' ivs' =>
    cases pivs with | nil => cases h | cons piv' pivs' =>
    cases prs with | nil => cases h | cons pr' prs' =>
    cases mss with | nil => cases h | cons ms' mss' =>
    simp only [zipNestedRows, Option.map_eq_some_iff] at h
    obtain ⟨rs', hrs', rfl⟩ := h
    intro i a ha
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
      exact ⟨_, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ] at ha
      obtain ⟨row, hget, hidx, hacc, hd, hiv, hpiv, hpr, hms⟩ := ih hrs' ha
      exact ⟨row, by simpa using hget, by omega, hacc, hd, hiv, hpiv, hpr, hms⟩

private theorem checkPrecompParityIntervals_sound {S : DrfSummary} {base : SymTerm}
    {ivDag : SymDag} {ivDagEntries : List (Nat × Nat × Nat)}
    {guides : List (Option ParityIvGuide)} {pivs : List (Option ((ℤ × ℤ) × (ℤ × ℤ)))}
    (h : checkPrecompParityIntervals S base ivDag ivDagEntries guides pivs = true) :
    ∀ {i : Nat} {a : SharedAccessSummary} {p0 p1 : ℤ × ℤ},
      S.sharedAccesses[i]? = some a → pivs[i]? = some (some (p0, p1)) →
      ∀ {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {t p k₁ : Nat} {it : List (Nat × Nat)} {zb addr : ℤ},
        t < S.ntid →
        base.evalVal (accessValEnv cuts L cid t p it) M₀ = some (.int zb) →
        accessValEnv cuts L cid t p it (.iter 1) = some (.int (k₁ : ℤ)) →
        0 ≤ zb → zb < 2147483648 →
        evalInt (accessValEnv cuts L cid t p it) M₀ a.addr = some addr →
        (if (zb - (k₁ : ℤ)) % 2 = 1 then p1.1 ≤ addr % 4294967296 ∧ addr % 4294967296 ≤ p1.2
         else p0.1 ≤ addr % 4294967296 ∧ addr % 4294967296 ≤ p0.2) := by
  unfold checkPrecompParityIntervals at h
  rw [SymDag.forceTermMapK_eq, SymDag.forceNatListK_eq, SymDag.evalNDagVecSplitGoK_eq] at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hwf, hsz⟩, hpureDag⟩, hglen⟩, hplen⟩, hbtRun⟩ := h
  have hzipMem : ∀ p ∈ SymDag.zipIdxDag ivDag.toList 0, p.1 < 4096 ∧ ivDag[p.1]? = some p.2 :=
    SymDag.zipIdxDag_mem ivDag ivDag.toList 0 (fun k _ => by simp [Array.getElem?_toList]) (by simpa using hsz)
  have hsplitS := SymDag.evalNDagVecSplitGo_sound (ntid := S.ntid) hwf (SymDag.zipIdxDag ivDag.toList 0)
    .empty .empty [] hzipMem (fun _ hm => by cases hm)
    (fun r _ => by show (SymDag.NVecVal.none).wfLen S.ntid; trivial)
    (fun _ _ _ _ r _ => by show (SymDag.NVecVal.none).validAt _ _; trivial)
  intro i a p0 p1 ha hp L cid M₀ cuts t p k₁ it zb addr ht hbase hk h0 hhi hev
  refine buildBoundsTreeK_sound ivDagEntries .empty _ trivial ?_ hbtRun
  intro bt hbtInv hall
  have hiLt : i < S.sharedAccesses.length := (List.getElem?_eq_some_iff.mp ha).1
  have hgLt : i < guides.length := by omega
  have hzipPG : (List.zip pivs guides)[i]? = some (some (p0, p1), guides[i]'hgLt) :=
    getElem?_zip_eq pivs guides i hp (List.getElem?_eq_getElem hgLt)
  have hm := List.all_eq_true.mp hall (a, (some (p0, p1), guides[i]'hgLt)) (zip_mem_of_getElem? ha hzipPG)
  cases hg : guides[i]'hgLt with
  | none => rw [hg] at hm; cases hm
  | some g =>
    rw [hg] at hm; dsimp only at hm
    cases hevg : evalParityGuide32 base ivDag.size ivDag.buildTermMap bt g a.addr with
    | none => rw [hevg] at hm; cases hm
    | some pp =>
      rcases pp with ⟨⟨ln0, hn0⟩, ⟨ln1, hn1⟩⟩
      rw [hevg] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨hl0, hh0⟩, hl1⟩, hh1⟩ := hm
      have hvalAddr : a.addr.evalVal (accessValEnv cuts L cid t p it) M₀ = some (.int addr) := by
        unfold evalInt at hev
        cases hval : a.addr.evalVal (accessValEnv cuts L cid t p it) M₀ with
        | none => rw [hval] at hev; cases hev
        | some v => rw [hval] at hev; cases v with | int z => simp at hev; subst hev; rfl | _ => cases hev
      have hbtEval : BtInv (fun dagRoot loR hiR =>
          hiR < 4294967296 ∧
          ∃ n : Nat, evalInt (accessValEnv cuts L cid t p it) M₀ (SymDag.termMapGet ivDag.size ivDag.buildTermMap dagRoot) = some (n : ℤ) ∧
            loR ≤ n ∧ n ≤ hiR) bt := by
        refine hbtInv.mono fun dagRoot loR hiR ⟨hrootLt, hhiRLt, hbd⟩ => ?_
        obtain ⟨n, hatN, hloN, hhiN⟩ := checkNVecValBounds_atIdx hbd ht
        have hvalid := hsplitS.2.2 p none t ht dagRoot (by omega)
        have hdagEval := (SymDag.NVecVal.validAt_atIdx hvalid hatN).2
        have hdagEval' : (ivDag.eval (tpIntEnv t p))[dagRoot]?.join = some (n : ℤ) := by
          convert hdagEval using 3
          congr 1; funext v; cases v <;> rfl
        rw [SymDag.eval_eq_symTerm_eval hwf (tpIntEnv t p) dagRoot hrootLt] at hdagEval'
        rw [SymDag.termMapGet_eq_termAt ivDag dagRoot]
        have hpureT := isPureTidPartTerm_of_dag hwf hpureDag hrootLt
        exact ⟨hhiRLt, n, evalInt_of_symTerm_eval_pure rfl rfl hpureT hdagEval', hloN, hhiN⟩
      have hintE : ∀ v, v = .tid ∨ (∃ d, v = .iter d) ∨ v = .accessPart →
          ∀ u, accessValEnv cuts L cid t p it v = some u → ∃ z, u = .int z := by
        intro v hv u hu
        rcases hv with rfl | ⟨d, rfl⟩ | rfl
        · simp only [accessValEnv, iterListEnv, cutThreadEnv] at hu; injection hu with hu; exact ⟨_, hu.symm⟩
        · simp only [accessValEnv, iterListEnv] at hu
          cases hl : it.lookup d with
          | none => rw [hl] at hu; cases hu
          | some k => rw [hl] at hu; injection hu with hu; exact ⟨_, hu.symm⟩
        · simp only [accessValEnv] at hu; injection hu with hu; exact ⟨_, hu.symm⟩
      obtain ⟨_, hzeq, hbd⟩ := evalParityGuide32_sound hintE hbtEval hbase hk h0 hhi hevg hvalAddr
      cases hzeq
      rcases p0 with ⟨p0l, p0h⟩; rcases p1 with ⟨p1l, p1h⟩
      dsimp only at hl0 hh0 hl1 hh1 ⊢
      rw [← hl0, ← hh0, ← hl1, ← hh1]
      exact hbd

private theorem disjointMod_of_intervalDisjCached_n {lo₁ hi₁ lo₂ hi₂ addr₁ addr₂ : ℤ} {b₁ b₂ : Nat}
    (hchk : checkIntervalDisjCached (some (lo₁, hi₁)) (some (lo₂, hi₂)) b₁ b₂ = true)
    (h1l : lo₁ ≤ addr₁ % 4294967296) (h1h : addr₁ % 4294967296 ≤ hi₁)
    (h2l : lo₂ ≤ addr₂ % 4294967296) (h2h : addr₂ % 4294967296 ≤ hi₂) :
    DisjointMod 4294967296 addr₁ b₁ addr₂ b₂ := by
  unfold checkIntervalDisjCached at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hl1, hb1⟩, hh1⟩, hl2⟩, hb2⟩, hh2⟩, hsep⟩ := hchk
  unfold DisjointMod
  set a₁ := addr₁ % 4294967296
  set a₂ := addr₂ % 4294967296
  have hd1 : (addr₂ - addr₁) % 4294967296 = (a₂ - a₁) % 4294967296 := by rw [Int.sub_emod]
  have hd2 : (addr₁ - addr₂) % 4294967296 = (a₁ - a₂) % 4294967296 := by rw [Int.sub_emod]
  rw [hd1, hd2]
  rcases hsep with h | h
  · constructor
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [show (a₁ - a₂) % 4294967296 = (a₁ - a₂ + 4294967296) % 4294967296 by rw [Int.add_emod_right],
          Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · constructor
    · rw [show (a₂ - a₁) % 4294967296 = (a₂ - a₁ + 4294967296) % 4294967296 by rw [Int.add_emod_right],
          Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem evalVal_shiftIter1_eq (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iters : List (Nat × Nat)) {k₁ : Nat} {sl gr : SymTerm}
    (hsafe : shiftIter0Safe sl = true)
    (hgr : (symTermEq gr (shiftIter1Sub1 sl) || symTermEq gr (shiftIter1Term (-1) sl)) = true) :
    evalInt (iterListEnv env ((1, k₁ + 1) :: iters)) M₀ gr =
      evalInt (iterListEnv env ((1, k₁) :: iters)) M₀ sl := by
  rcases Bool.or_eq_true_iff.mp hgr with h1 | h2
  · rw [(symTermEq_iff _ _).mp h1]; unfold evalInt; rw [evalVal_shiftIter1Sub1 env M₀ iters hsafe]
  · rw [(symTermEq_iff _ _).mp h2]
    have hs := evalInt_shiftIter1Term env M₀ iters (by omega : 1 ≤ k₁ + 1) hsafe
    simpa [Nat.add_sub_cancel] using hs

private theorem evalInt_noIter1_to_outer {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p k₀ : Nat} {it : List (Nat × Nat)} {e : SymTerm}
    (huni : isCtaUniformTerm e = true) (hno1 : noIter1Var e = true)
    (hit : it = [(0, k₀)] ∨ ∃ k₁, it = [(1, k₁), (0, k₀)]) :
    evalInt (accessValEnv cuts L cid t p it) M₀ e =
      evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ e := by
  rw [evalInt_ctaUniform_access_to_thread (t₂ := 0) huni]
  rcases hit with rfl | ⟨k₁, rfl⟩
  · rfl
  · exact evalInt_noIter1Var M₀ k₁ k₀ hno1

private theorem evalInt_noIter_access_to_0 {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p : Nat} {it : List (Nat × Nat)} {e : SymTerm}
    (huni : isCtaUniformTerm e = true) (hno : noIterVar e = true) :
    evalInt (accessValEnv cuts L cid t p it) M₀ e =
      evalInt (cutThreadEnv cuts L cid 0) M₀ e := by
  rw [evalInt_ctaUniform_access_to_thread (t₂ := 0) huni]
  exact evalInt_noIterVar M₀ it hno

private theorem evalInt_noIter_iter_to_0 {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t : Nat} {it : List (Nat × Nat)} {e : SymTerm}
    (huni : isCtaUniformTerm e = true) (hno : noIterVar e = true) :
    evalInt (iterListEnv (cutThreadEnv cuts L cid t) it) M₀ e =
      evalInt (cutThreadEnv cuts L cid 0) M₀ e := by
  rw [evalInt_ctaUniform_eq cuts L cid M₀ t 0 it huni]
  exact evalInt_noIterVar M₀ it hno

private theorem evalInt_noIter1_access_to_inner {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {t p k₀ k₁' : Nat} {it : List (Nat × Nat)} {e : SymTerm}
    (huni : isCtaUniformTerm e = true) (hno1 : noIter1Var e = true)
    (hit : it = [(0, k₀)] ∨ ∃ k₁, it = [(1, k₁), (0, k₀)]) :
    evalInt (accessValEnv cuts L cid t p it) M₀ e =
      evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁'), (0, k₀)]) M₀ e := by
  rw [evalInt_noIter1_to_outer huni hno1 hit, ← evalInt_noIter1Var M₀ k₁' k₀ hno1]

private theorem validIters_nil_eq_n {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {it : List (Nat × Nat)} (hv : DrfSummary.ValidIters env M₀ [] it) : it = [] := by
  have h := hv.1; cases it with | nil => rfl | cons _ _ => simp at h

private theorem getElem?_append_left_eq {α : Type} {xs ys : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : (xs ++ ys)[i]? = some v := by
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hlt]; exact h

set_option maxHeartbeats 1600000 in
/-- Master `ProofCore` soundness theorem for 2-level nested `bar.sync 0` + `cp.async` loop kernels
(supports both unconditional and conditional `Safe` DRF, zero SMT, zero kernel specialization). -/
theorem DrfSummary.trackedSharedDRF_of_nestedRows {S : DrfSummary} {ms : MemSpec 𝕜}
    {params : List Param} {binding : Binding}
    {Safe : Launch 𝕜 → Mem 𝕜 → ms.Sizes → Prop}
    {cfg : NestedLoopCfg} {tr0 gLead base : SymTerm}
    {nestedAccs : List NestedAccData}
    {ivDag : SymDag} {ivDagEntries : List (Nat × Nat × Nat)} {ivGuides : List (Option IvGuide)}
    {ivs : List (Option (ℤ × ℤ))}
    {pivGuides : List (Option ParityIvGuide)} {pivs : List (Option ((ℤ × ℤ) × (ℤ × ℤ)))}
    {pureDag : SymDag} {pool : List (List (Nat × ℤ))}
    {dagGroups : List (Nat × List (Nat × Nat × Nat))}
    {pureReps : List (Nat × Nat)} {pureTable : List (Option (ℤ × Nat))}
    {modReps : List (Nat × ℤ × Nat × Nat)} {modTable : List (List (Nat × Nat))}
    {disjTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ)}
    {rows : List (List NestedPairRule)}
    (hdlf : S.sync.AllCtasDeadlockFree ms params binding Safe)
    (hOuterLead : OuterLeadOrderValid S ms params binding Safe cfg.gBody tr0 gLead)
    (hInnerBase : InnerBaseIntValid S ms params binding Safe cfg.gBody base cfg.allowNotEq0)
    (hnested : checkPrecompNestedTable S cfg tr0 gLead base nestedAccs = true)
    (hiv : checkPrecompIntervalsDag S ivDag ivDagEntries ivGuides ivs = true)
    (hpiv : checkPrecompParityIntervals S base ivDag ivDagEntries pivGuides pivs = true)
    (hpure : checkPrecompPureAddrsDag S pureDag pool dagGroups pureReps pureTable = true)
    (hmod : checkPrecompModAddrs S pool modReps modTable = true)
    (hdisj : checkPrecompDisjMode pool disjTable = true)
    (hrows : S.checkNestedPairRows cfg nestedAccs ivs pivs pool pureTable modTable disjTable rows = true)
    (hInnerGuard : InnerGuardValid S ms params binding Safe cfg := by intro h; cases h) :
    S.TrackedSharedDRF ms params binding Safe := by
  have hivSpec := intervalsSpec_of_checkDag (𝕜 := 𝕜) hiv
  have hpureSpec := pureAddrsSpec_of_checkDag (𝕜 := 𝕜) hpure
  have hdisjSpec := precompDisjMode_get_n hdisj
  have hnested' := hnested
  unfold checkPrecompNestedTable at hnested'
  simp only [Bool.and_eq_true, beq_iff_eq] at hnested'
  obtain ⟨⟨⟨⟨hpart, haccLen⟩, huniBody⟩, hno1Body⟩, hgrpsBody⟩ := hnested'
  have hdyn := dynamicCopyWg_false_of_checkGroupPartition hpart
  have hntid : S.ntid = S.sync.ntid := by
    unfold checkGroupPartition at hpart; simp only [Bool.and_eq_true, beq_iff_eq] at hpart; exact hpart.1.1.1
  cases hgrps : S.sync.groups with
  | nil => rw [hgrps] at hgrpsBody; cases hgrpsBody
  | cons g0 restGrps =>
    rw [hgrps] at hgrpsBody; dsimp only at hgrpsBody
    cases hsk0 : extractNestedSkel S.sync.ntid g0.items with
    | none => rw [hsk0] at hgrpsBody; cases hgrpsBody
    | some sk0 =>
      rw [hsk0] at hgrpsBody; dsimp only at hgrpsBody
      simp only [Bool.and_eq_true] at hgrpsBody
      obtain ⟨⟨hcfg0, hrestEq⟩, haccZip⟩ := hgrpsBody
      cases hout0 : sk0[cfg.outerIdx]? with
      | none => rw [hout0] at hcfg0; cases hcfg0
      | some oit0 =>
        cases oit0 with
        | bar _ _ => rw [hout0] at hcfg0; cases hcfg0
        | loop d0 lp0_0 lg0_0 tr0_0 bSkel0_0 body0_0 =>
          cases d0 with
          | succ _ => rw [hout0] at hcfg0; cases hcfg0
          | zero =>
            rw [hout0] at hcfg0
            simp only [Bool.and_eq_true, symTermEq_iff] at hcfg0
            obtain ⟨⟨⟨hnoLg0, htr0Eq⟩, hno1Ogb0⟩, hcfg0b⟩ := hcfg0; subst htr0Eq
            cases hlead0 : bSkel0_0[cfg.leadBarIdx]? with
            | none => rw [hlead0] at hcfg0b; cases hcfg0b
            | some lit0 =>
              cases lit0 with
              | loop _ _ _ _ _ _ => rw [hlead0] at hcfg0b; cases hcfg0b
              | bar leadBp0 gLead0 =>
                cases hinn0 : bSkel0_0[cfg.innerSubIdx]? with
                | none => rw [hlead0, hinn0] at hcfg0b; cases hcfg0b
                | some iit0 =>
                  cases iit0 with
                  | bar _ _ => rw [hlead0, hinn0] at hcfg0b; cases hcfg0b
                  | loop d1 lp1_0 lg1_0 tr1_0 bSkel1_0 body1_0 =>
                    cases d1 with
                    | zero => rw [hlead0, hinn0] at hcfg0b; cases hcfg0b
                    | succ d1' =>
                      cases d1' with
                      | succ _ => rw [hlead0, hinn0] at hcfg0b; cases hcfg0b
                      | zero =>
                        rw [hlead0, hinn0] at hcfg0b
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', symTermEq_iff] at hcfg0b
                        obtain ⟨⟨⟨⟨⟨⟨hgLeadEq, hno1Lg1⟩, hlg1CfgEq⟩, hnoTr0⟩, hnoTr1⟩, hno1Igb0⟩, hbase0⟩ := hcfg0b
                        subst hgLeadEq
                        cases hmb0 : matchInnerTripsBase tr1_0 with
                        | none => rw [hmb0] at hbase0; cases hbase0
                        | some base0 =>
                          rw [hmb0] at hbase0
                          simp only [Bool.and_eq_true, symTermEq_iff] at hbase0
                          obtain ⟨hbaseEq, huniBase⟩ := hbase0
                          subst hbaseEq
                          have hnoBase : noIterOrPartVar base0 = true := by
                            unfold matchInnerTripsBase at hmb0
                            split at hmb0 <;> try cases hmb0
                            split_ifs at hmb0 with hb'
                            injection hmb0 with h1; subst h1
                            exact (Bool.and_eq_true_iff.mp hb').1
                          -- Unpack `hrows`
                          unfold DrfSummary.checkNestedPairRows at hrows
                          rw [forceOptNatPairListRevK_eq] at hrows
                          simp only [List.reverse_nil, List.nil_append, Bool.and_eq_true] at hrows
                          obtain ⟨hno, hrows⟩ := hrows
                          cases hzip : zipNestedRows S.sharedAccesses nestedAccs ivs pivs pureTable modTable 0 with
                          | none => rw [hzip] at hrows; cases hrows
                          | some nrows =>
                            rw [hzip] at hrows
                            apply DrfSummary.trackedSharedDRF_of_upper
                            intro i hi j hj hle
                            unfold DrfSummary.TrackedPairSafe
                            simp only [hdyn.2.1, Bool.false_eq_true, ↓reduceIte]
                            cases ha₁ : S.sharedAccesses[i]? with
                            | none => trivial
                            | some a₁ =>
                              cases ha₂ : S.sharedAccesses[j]? with
                              | none => trivial
                              | some a₂ =>
                                intro hw L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
                                  t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
                                obtain ⟨row₁, hr₁, _, hacc₁, hd₁, hiv₁g, hpiv₁g, hp₁g, hm₁g⟩ := zipNestedRows_get hzip ha₁
                                obtain ⟨row₂, hr₂, _, hacc₂, hd₂, hiv₂g, hpiv₂g, hp₂g, hm₂g⟩ := zipNestedRows_get hzip ha₂
                                obtain ⟨rule, hrule⟩ := checkNestedUpperRows_get hrows hle hr₁ hr₂
                                have hsame : i = j → a₁ = a₂ := fun heq => by
                                  subst heq; rw [ha₁] at ha₂; exact Option.some.inj ha₂
                                obtain ⟨hE, hN, hG1, _, _, _, _⟩ := hdlf L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
                                have hOL := hOuterLead L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
                                -- Uniformity of `sk0`
                                have huniSk0 : NestedSkelUniform sk0 :=
                                  (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := 0) 256 [] [] hsk0).1
                                obtain ⟨huniLg0, huniTr0, huniB0⟩ := nestedSkelUniform_getElem_loop huniSk0 hout0
                                obtain ⟨huniLg1, huniTr1, huniB1⟩ := nestedSkelUniform_getElem_loop huniB0 hinn0
                                -- Canonical outer & inner round numbers (all groups have `nestedSkelEq sk sk0 = true`)
                                let R_out (k₀ oIdx : Nat) : Nat :=
                                  nestedSkelRounds cuts L cid M₀ [] (sk0.take cfg.outerIdx) +
                                  nestedLoopPfxRounds cuts L cid M₀ 0 [] bSkel0_0 k₀ +
                                  nestedSkelRounds cuts L cid M₀ [(0, k₀)] (bSkel0_0.take oIdx)
                                let R_in (k₀ k₁ iIdx : Nat) : Nat :=
                                  R_out k₀ cfg.innerSubIdx +
                                  nestedLoopPfxRounds cuts L cid M₀ 1 [(0, k₀)] bSkel1_0 k₁ +
                                  nestedSkelRounds cuts L cid M₀ [(1, k₁), (0, k₀)] (bSkel1_0.take iIdx)
                                -- Round monotonicity facts
                                have hR_in_le_out_same : ∀ k₀ k₁ iIdx oIdx,
                                    cfg.innerSubIdx < oIdx →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ lg1_0 = some 1 →
                                    k₁ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat →
                                    R_in k₀ k₁ iIdx ≤ R_out k₀ oIdx := by
                                  intro k₀ k₁ iIdx oIdx hltO hlg1 hk1
                                  have htr1Eq : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ tr1_0 =
                                      evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0 := evalInt_noIterVar M₀ [(0, k₀)] hnoTr1
                                  have htake1 : nestedSkelRounds cuts L cid M₀ [(1, k₁), (0, k₀)] (bSkel1_0.take iIdx) ≤
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁), (0, k₀)] bSkel1_0 := by
                                    have h1 := nestedSkelRounds_take_mono cuts L cid M₀ [(1, k₁), (0, k₀)] bSkel1_0
                                      (Nat.le_max_left iIdx bSkel1_0.length)
                                    rw [List.take_of_length_le (Nat.le_max_right iIdx bSkel1_0.length)] at h1
                                    exact h1
                                  have hstep1 : nestedLoopPfxRounds cuts L cid M₀ 1 [(0, k₀)] bSkel1_0 k₁ +
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁), (0, k₀)] (bSkel1_0.take iIdx) ≤
                                      nestedSkelItemRounds cuts L cid M₀ [(0, k₀)] (.loop 1 lp1_0 lg1_0 tr1_0 bSkel1_0 body1_0) := by
                                    have hne1 : (evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ lg1_0 != some 1) = false := by
                                      simp [hlg1]
                                    simp only [nestedSkelItemRounds, hne1, Bool.false_eq_true, ↓reduceIte, htr1Eq]
                                    have hm := nestedLoopPfxRounds_mono cuts L cid M₀ 1 [(0, k₀)] bSkel1_0 (Nat.succ_le_of_lt hk1)
                                    rw [nestedLoopPfxRounds_succ] at hm
                                    change nestedLoopPfxRounds cuts L cid M₀ 1 [(0, k₀)] bSkel1_0 k₁ +
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁), (0, k₀)] (bSkel1_0.take iIdx) ≤
                                      nestedLoopPfxRounds cuts L cid M₀ 1 [(0, k₀)] bSkel1_0
                                        ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat
                                    omega
                                  have houtLt := nestedSkelRounds_take_lt_of_lt cuts L cid M₀ [(0, k₀)] hinn0 hltO
                                  simp only [Nat.zero_add] at houtLt
                                  dsimp only [R_in, R_out]; omega
                                have hR_out_le_out_lt : ∀ k₀₁ k₀₂ oIdx₁ oIdx₂, k₀₁ < k₀₂ →
                                    R_out k₀₁ oIdx₁ ≤ R_out k₀₂ oIdx₂ := by
                                  intro k₀₁ k₀₂ oIdx₁ oIdx₂ hlt0
                                  have htake0 : nestedSkelRounds cuts L cid M₀ [(0, k₀₁)] (bSkel0_0.take oIdx₁) ≤
                                      nestedSkelRounds cuts L cid M₀ [(0, k₀₁)] bSkel0_0 := by
                                    have h1 := nestedSkelRounds_take_mono cuts L cid M₀ [(0, k₀₁)] bSkel0_0
                                      (Nat.le_max_left oIdx₁ bSkel0_0.length)
                                    rw [List.take_of_length_le (Nat.le_max_right oIdx₁ bSkel0_0.length)] at h1
                                    exact h1
                                  have hm := nestedLoopPfxRounds_mono cuts L cid M₀ 0 [] bSkel0_0 (Nat.succ_le_of_lt hlt0)
                                  rw [nestedLoopPfxRounds_succ] at hm
                                  dsimp only [R_out]; omega
                                have hR_in_le_out_lt : ∀ k₀₁ k₁₁ iIdx₁ k₀₂ oIdx₂,
                                    k₀₁ < k₀₂ →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀₁)]) M₀ lg1_0 = some 1 →
                                    k₁₁ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat →
                                    R_in k₀₁ k₁₁ iIdx₁ ≤ R_out k₀₂ oIdx₂ := by
                                  intro k₀₁ k₁₁ iIdx₁ k₀₂ oIdx₂ hlt0 hlg1 hk1
                                  have htr1Eq : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀₁)]) M₀ tr1_0 =
                                      evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0 := evalInt_noIterVar M₀ [(0, k₀₁)] hnoTr1
                                  have htake1 : nestedSkelRounds cuts L cid M₀ [(1, k₁₁), (0, k₀₁)] (bSkel1_0.take iIdx₁) ≤
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁₁), (0, k₀₁)] bSkel1_0 := by
                                    have h1 := nestedSkelRounds_take_mono cuts L cid M₀ [(1, k₁₁), (0, k₀₁)] bSkel1_0
                                      (Nat.le_max_left iIdx₁ bSkel1_0.length)
                                    rw [List.take_of_length_le (Nat.le_max_right iIdx₁ bSkel1_0.length)] at h1
                                    exact h1
                                  have hstep1 : nestedLoopPfxRounds cuts L cid M₀ 1 [(0, k₀₁)] bSkel1_0 k₁₁ +
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁₁), (0, k₀₁)] (bSkel1_0.take iIdx₁) ≤
                                      nestedSkelItemRounds cuts L cid M₀ [(0, k₀₁)] (.loop 1 lp1_0 lg1_0 tr1_0 bSkel1_0 body1_0) := by
                                    have hne1 : (evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀₁)]) M₀ lg1_0 != some 1) = false := by
                                      simp [hlg1]
                                    simp only [nestedSkelItemRounds, hne1, Bool.false_eq_true, ↓reduceIte, htr1Eq]
                                    have hm := nestedLoopPfxRounds_mono cuts L cid M₀ 1 [(0, k₀₁)] bSkel1_0 (Nat.succ_le_of_lt hk1)
                                    rw [nestedLoopPfxRounds_succ] at hm
                                    change nestedLoopPfxRounds cuts L cid M₀ 1 [(0, k₀₁)] bSkel1_0 k₁₁ +
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁₁), (0, k₀₁)] (bSkel1_0.take iIdx₁) ≤
                                      nestedLoopPfxRounds cuts L cid M₀ 1 [(0, k₀₁)] bSkel1_0
                                        ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat
                                    omega
                                  have houtAdd := nestedSkelRounds_take_add_item cuts L cid M₀ [(0, k₀₁)] hinn0
                                  simp only [Nat.zero_add] at houtAdd
                                  have hm0 := nestedLoopPfxRounds_mono cuts L cid M₀ 0 [] bSkel0_0 (Nat.succ_le_of_lt hlt0)
                                  rw [nestedLoopPfxRounds_succ] at hm0
                                  dsimp only [R_in, R_out]; omega
                                have hR_in_le_in_lt : ∀ k₀ k₁₁ iIdx₁ k₁₂ iIdx₂,
                                    k₁₁ < k₁₂ → R_in k₀ k₁₁ iIdx₁ ≤ R_in k₀ k₁₂ iIdx₂ := by
                                  intro k₀ k₁₁ iIdx₁ k₁₂ iIdx₂ hlt1
                                  have htake1 : nestedSkelRounds cuts L cid M₀ [(1, k₁₁), (0, k₀)] (bSkel1_0.take iIdx₁) ≤
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁₁), (0, k₀)] bSkel1_0 := by
                                    have h1 := nestedSkelRounds_take_mono cuts L cid M₀ [(1, k₁₁), (0, k₀)] bSkel1_0
                                      (Nat.le_max_left iIdx₁ bSkel1_0.length)
                                    rw [List.take_of_length_le (Nat.le_max_right iIdx₁ bSkel1_0.length)] at h1
                                    exact h1
                                  have hm := nestedLoopPfxRounds_mono cuts L cid M₀ 1 [(0, k₀)] bSkel1_0 (Nat.succ_le_of_lt hlt1)
                                  rw [nestedLoopPfxRounds_succ] at hm
                                  dsimp only [R_in]; omega
                                have hR_in_le_in_le : ∀ k₀ k₁₁ iIdx₁ k₁₂ iIdx₂,
                                    k₁₁ ≤ k₁₂ → (k₁₁ = k₁₂ → iIdx₁ ≤ iIdx₂) → R_in k₀ k₁₁ iIdx₁ ≤ R_in k₀ k₁₂ iIdx₂ := by
                                  intro k₀ k₁₁ iIdx₁ k₁₂ iIdx₂ hle1 hidx
                                  rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt1
                                  · have h1 := nestedSkelRounds_take_mono cuts L cid M₀ [(1, k₁₁), (0, k₀)] bSkel1_0 (hidx rfl)
                                    dsimp only [R_in]; omega
                                  · exact hR_in_le_in_lt k₀ k₁₁ iIdx₁ k₁₂ iIdx₂ hlt1
                                -- Helper to unpack group + skeleton + outer/inner loop items for any active access
                                have getGrpSkel : ∀ {idx : Nat} {a : SharedAccessSummary} {d : NestedAccData} {t p : Nat} {it : List (Nat × Nat)},
                                    S.sharedAccesses[idx]? = some a → nestedAccs[idx]? = some d →
                                    S.ActiveSharedOcc L cid M₀ cuts a t p it →
                                    ∃ grp sk lp0 bSkel0 body0 f0 lp1 bSkel1 body1 f1,
                                      t < S.sync.ntid ∧
                                      S.sync.groups[a.group]? = some grp ∧
                                      S.sync.groups.find? (fun g => g.threads.contains t) = some grp ∧
                                      extractNestedSkel S.sync.ntid grp.items = some sk ∧
                                      nestedSkelEq sk sk0 = true ∧
                                      sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) ∧
                                      nestedSkelEqGo f0 bSkel0 bSkel0_0 = true ∧
                                      bSkel0[cfg.innerSubIdx]? = some (.loop 1 lp1 lg1_0 tr1_0 bSkel1 body1) ∧
                                      nestedSkelEqGo f1 bSkel1 bSkel1_0 = true ∧
                                      checkNestedAccData cfg sk a d = true := by
                                  intro idx a d t p it haI hdI hocc
                                  have htLt : t < S.sync.ntid := by rw [← hntid]; exact hocc.1
                                  have hmemZ : (a, d) ∈ S.sharedAccesses.zip nestedAccs := by
                                    have hgetZ : (S.sharedAccesses.zip nestedAccs)[idx]? = some (a, d) :=
                                      getElem?_zip_eq S.sharedAccesses nestedAccs idx haI hdI
                                    exact List.mem_of_getElem? hgetZ
                                  obtain ⟨_, grp, hget, hfind⟩ := find?_group_of_active hpart (List.mem_of_getElem? haI) hocc
                                  have hget' : (g0 :: restGrps)[a.group]? = some grp := by rw [← hgrps]; exact hget
                                  cases restGrps with
                                  | nil =>
                                    simp only [List.isEmpty_nil, ↓reduceIte] at haccZip
                                    have haccOk := List.all_eq_true.mp haccZip (a, d) hmemZ
                                    simp only [Bool.and_eq_true, beq_iff_eq] at haccOk
                                    have hgrpEq : grp = g0 := by
                                      rw [haccOk.1] at hget'; exact (Option.some.inj hget').symm
                                    subst hgrpEq
                                    have hskEq : nestedSkelEq sk0 sk0 = true := nestedSkelEqGo_refl_of_extract 256 hsk0
                                    obtain ⟨lp0, bSkel0, body0, f0, hout, hb0Eq⟩ := nestedSkelEqGo_getElem_loop_rev hskEq hout0
                                    obtain ⟨lp1, bSkel1, body1, f1, hinn, hb1Eq⟩ := nestedSkelEqGo_getElem_loop_rev hb0Eq hinn0
                                    exact ⟨grp, sk0, lp0, bSkel0, body0, f0, lp1, bSkel1, body1, f1,
                                      htLt, hget, hfind, hsk0, hskEq, hout, hb0Eq, hinn, hb1Eq, haccOk.2⟩
                                  | cons _ _ =>
                                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at haccZip
                                    have haccOk := List.all_eq_true.mp haccZip (a, d) hmemZ
                                    dsimp only at haccOk; rw [hget'] at haccOk; dsimp only at haccOk
                                    cases hsk : extractNestedSkel S.sync.ntid grp.items with
                                    | none => rw [hsk] at haccOk; cases haccOk
                                    | some sk =>
                                      rw [hsk] at haccOk
                                      have hgrpMem : grp ∈ S.sync.groups := List.mem_of_getElem? hget
                                      rw [hgrps, List.mem_cons] at hgrpMem
                                      have hskEq : nestedSkelEq sk sk0 = true := by
                                        rcases hgrpMem with rfl | hrestM
                                        · rw [hsk0] at hsk; injection hsk with h1; subst h1
                                          exact nestedSkelEqGo_refl_of_extract 256 hsk0
                                        · have h1 := List.all_eq_true.mp hrestEq grp hrestM
                                          rw [hsk] at h1; exact h1
                                      obtain ⟨lp0, bSkel0, body0, f0, hout, hb0Eq⟩ := nestedSkelEqGo_getElem_loop_rev hskEq hout0
                                      obtain ⟨lp1, bSkel1, body1, f1, hinn, hb1Eq⟩ := nestedSkelEqGo_getElem_loop_rev hb0Eq hinn0
                                      exact ⟨grp, sk, lp0, bSkel0, body0, f0, lp1, bSkel1, body1, f1,
                                        htLt, hget, hfind, hsk, hskEq, hout, hb0Eq, hinn, hb1Eq, haccOk⟩
                                -- Helper: extract outer barrier contrib & wait events at canonical round `R_out k₀ oIdx`
                                have mkOuterBar : ∀ {t lp0 oIdx obp k₀ : Nat} {ogb : SymTerm}
                                    {grp : SyncGroupSummary} {sk bSkel0 : List NestedSkelItem} {body0 : List SyncItemSummary} {f0 : Nat},
                                    t < S.sync.ntid →
                                    S.sync.groups.find? (fun g => g.threads.contains t) = some grp →
                                    extractNestedSkel S.sync.ntid grp.items = some sk →
                                    nestedSkelEq sk sk0 = true →
                                    sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) →
                                    nestedSkelEqGo f0 bSkel0 bSkel0_0 = true →
                                    bSkel0[oIdx]? = some (.bar obp ogb) →
                                    evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1 →
                                    k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ ogb = some 1 →
                                    ∃ xs idx,
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? = some xs ∧
                                      xs[idx]? = some ({ issuerTid := t, path := [lp0, obp], iters := [(0, k₀)], isCopy := false },
                                        .contrib (barObjId 0) 1, ((R_out k₀ oIdx : Nat) : ℤ)) ∧
                                      xs[idx + 1]? = some ({ issuerTid := t, path := [lp0, obp], iters := [(0, k₀)], isCopy := false },
                                        .waitRound (barObjId 0), ((R_out k₀ oIdx : Nat) : ℤ)) := by
                                  intro t lp0 oIdx obp k₀ ogb grp sk bSkel0 body0 f0 ht hfind hsk hskEq hout hb0Eq hbar hlg0 hk0 hogb
                                  have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                                  have htop := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) 256 [] [] hsk).2 [] []
                                  obtain ⟨acc0, cnts0, tail0, _, hcnt0, hres0, _, _, _⟩ :=
                                    htop.2.2 cfg.outerIdx 0 lp0 k₀ lg0_0 tr0_0 bSkel0 body0 hout (by rw [iterListEnv_nil]; exact hlg0) (by rw [iterListEnv_nil]; exact hk0)
                                  obtain ⟨fBody0, hskB0⟩ := extractNestedSkelGo_sub_loop hsk hout
                                  have hsub0 := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) fBody0 [lp0] [(0, k₀)] hskB0).2 acc0 cnts0
                                  obtain ⟨idx, _, hc, hw'⟩ := hsub0.2.1 oIdx obp ogb hbar hogb
                                  have hround : (cnts0.lookup (barObjId 0)).getD 0 +
                                      nestedSkelRounds cuts L cid M₀ [(0, k₀)] (bSkel0.take oIdx) = R_out k₀ oIdx := by
                                    rw [hcnt0, show (([] : List (Nat × Nat)).lookup (barObjId 0)).getD 0 = 0 from rfl, Nat.zero_add,
                                      nestedSkelEq_rounds_go cuts L cid M₀ 256 [] (nestedSkelEq_take_go 256 cfg.outerIdx hskEq),
                                      nestedSkelEq_pfxRounds_go cuts L cid M₀ hb0Eq k₀,
                                      nestedSkelEq_rounds_go cuts L cid M₀ f0 [(0, k₀)] (nestedSkelEq_take_go f0 oIdx hb0Eq)]
                                  rw [hround] at hc hw'
                                  simp only [List.nil_append] at hres0
                                  refine ⟨_, idx, hcta, ?_, ?_⟩
                                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1.foldl
                                      numRawStep ([], [])).1[idx]? = _
                                    rw [hres0]; exact getElem?_append_left_eq hc
                                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1.foldl
                                      numRawStep ([], [])).1[idx + 1]? = _
                                    rw [hres0]; exact getElem?_append_left_eq hw'
                                -- Helper: extract inner barrier contrib & wait events at canonical round `R_in k₀ k₁ iIdx`
                                have mkInnerBar : ∀ {t lp0 lp1 iIdx ibp k₀ k₁ : Nat} {igb : SymTerm}
                                    {grp : SyncGroupSummary} {sk bSkel0 bSkel1 : List NestedSkelItem}
                                    {body0 body1 : List SyncItemSummary} {f0 f1 : Nat},
                                    t < S.sync.ntid →
                                    S.sync.groups.find? (fun g => g.threads.contains t) = some grp →
                                    extractNestedSkel S.sync.ntid grp.items = some sk →
                                    nestedSkelEq sk sk0 = true →
                                    sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) →
                                    nestedSkelEqGo f0 bSkel0 bSkel0_0 = true →
                                    bSkel0[cfg.innerSubIdx]? = some (.loop 1 lp1 lg1_0 tr1_0 bSkel1 body1) →
                                    nestedSkelEqGo f1 bSkel1 bSkel1_0 = true →
                                    bSkel1[iIdx]? = some (.bar ibp igb) →
                                    evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1 →
                                    k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ lg1_0 = some 1 →
                                    k₁ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁), (0, k₀)]) M₀ igb = some 1 →
                                    ∃ xs idx,
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? = some xs ∧
                                      xs[idx]? = some ({ issuerTid := t, path := [lp0, lp1, ibp], iters := [(1, k₁), (0, k₀)], isCopy := false },
                                        .contrib (barObjId 0) 1, ((R_in k₀ k₁ iIdx : Nat) : ℤ)) ∧
                                      xs[idx + 1]? = some ({ issuerTid := t, path := [lp0, lp1, ibp], iters := [(1, k₁), (0, k₀)], isCopy := false },
                                        .waitRound (barObjId 0), ((R_in k₀ k₁ iIdx : Nat) : ℤ)) := by
                                  intro t lp0 lp1 iIdx ibp k₀ k₁ igb grp sk bSkel0 bSkel1 body0 body1 f0 f1
                                    ht hfind hsk hskEq hout hb0Eq hinn hb1Eq hbar hlg0 hk0 hlg1 hk1 higb
                                  have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                                  have htop := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) 256 [] [] hsk).2 [] []
                                  obtain ⟨acc0, cnts0, tail0, _, hcnt0, hres0, _, _, _⟩ :=
                                    htop.2.2 cfg.outerIdx 0 lp0 k₀ lg0_0 tr0_0 bSkel0 body0 hout (by rw [iterListEnv_nil]; exact hlg0) (by rw [iterListEnv_nil]; exact hk0)
                                  obtain ⟨fBody0, hskB0⟩ := extractNestedSkelGo_sub_loop hsk hout
                                  have hsub0 := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) fBody0 [lp0] [(0, k₀)] hskB0).2 acc0 cnts0
                                  have hk1' : k₁ < ((evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ tr1_0).getD (0 : ℤ)).toNat := by
                                    rw [evalInt_noIterVar M₀ [(0, k₀)] hnoTr1]; exact hk1
                                  obtain ⟨acc1, cnts1, tail1, _, hcnt1, hres1, _, _, _⟩ :=
                                    hsub0.2.2 cfg.innerSubIdx 1 lp1 k₁ lg1_0 tr1_0 bSkel1 body1 hinn hlg1 hk1'
                                  obtain ⟨fBody1, hskB1⟩ := extractNestedSkelGo_sub_loop hskB0 hinn
                                  have hsub1 := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) fBody1 [lp0, lp1] [(1, k₁), (0, k₀)] hskB1).2 acc1 cnts1
                                  obtain ⟨idx, _, hc, hw'⟩ := hsub1.2.1 iIdx ibp igb hbar higb
                                  have hround : (cnts1.lookup (barObjId 0)).getD 0 +
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁), (0, k₀)] (bSkel1.take iIdx) = R_in k₀ k₁ iIdx := by
                                    rw [hcnt1, hcnt0, show (([] : List (Nat × Nat)).lookup (barObjId 0)).getD 0 = 0 from rfl, Nat.zero_add,
                                      nestedSkelEq_rounds_go cuts L cid M₀ 256 [] (nestedSkelEq_take_go 256 cfg.outerIdx hskEq),
                                      nestedSkelEq_pfxRounds_go cuts L cid M₀ hb0Eq k₀,
                                      nestedSkelEq_rounds_go cuts L cid M₀ f0 [(0, k₀)] (nestedSkelEq_take_go f0 cfg.innerSubIdx hb0Eq),
                                      nestedSkelEq_pfxRounds_go cuts L cid M₀ hb1Eq k₁,
                                      nestedSkelEq_rounds_go cuts L cid M₀ f1 [(1, k₁), (0, k₀)] (nestedSkelEq_take_go f1 iIdx hb1Eq)]
                                  rw [hround] at hc hw'
                                  simp only [List.nil_append] at hres0
                                  refine ⟨_, idx, hcta, ?_, ?_⟩
                                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1.foldl
                                      numRawStep ([], [])).1[idx]? = _
                                    rw [hres0, hres1, List.append_assoc]; exact getElem?_append_left_eq hc
                                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1.foldl
                                      numRawStep ([], [])).1[idx + 1]? = _
                                    rw [hres0, hres1, List.append_assoc]; exact getElem?_append_left_eq hw'
                                -- Helper: extract inner `cpWait` before inner barrier `iIdx` at `(k₀, k₁)`
                                have mkInnerCpWaitBar : ∀ {t lp0 lp1 pWt iIdx ibp k₀ k₁ : Nat} {gWt gr igb : SymTerm}
                                    {grp : SyncGroupSummary} {sk bSkel0 bSkel1 : List NestedSkelItem}
                                    {body0 body1 : List SyncItemSummary} {f0 f1 : Nat},
                                    t < S.sync.ntid →
                                    S.sync.groups.find? (fun g => g.threads.contains t) = some grp →
                                    extractNestedSkel S.sync.ntid grp.items = some sk →
                                    nestedSkelEq sk sk0 = true →
                                    sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) →
                                    nestedSkelEqGo f0 bSkel0 bSkel0_0 = true →
                                    bSkel0[cfg.innerSubIdx]? = some (.loop 1 lp1 lg1_0 tr1_0 bSkel1 body1) →
                                    nestedSkelEqGo f1 bSkel1 bSkel1_0 = true →
                                    bSkel1[iIdx]? = some (.bar ibp igb) →
                                    hasBodyCpWaitBeforeBarN pWt gWt gr iIdx body1 = true →
                                    evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1 →
                                    k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ lg1_0 = some 1 →
                                    k₁ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁), (0, k₀)]) M₀ igb = some 1 →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ gWt = some 1 →
                                    let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ gr).getD (0 : ℤ)).toNat
                                    ∃ (xs : List (SyncActTag × SyncAct × ℤ)) (idxW idxB : Nat), idxW < idxB ∧
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? = some xs ∧
                                      xs[idxW]? = some ({ issuerTid := t, path := [lp0, lp1, pWt], iters := [(1, k₁), (0, k₀)], isCopy := false },
                                        .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ)) ∧
                                      xs[idxB]? = some ({ issuerTid := t, path := [lp0, lp1, ibp], iters := [(1, k₁), (0, k₀)], isCopy := false },
                                        .contrib (barObjId 0) 1, ((R_in k₀ k₁ iIdx : Nat) : ℤ)) := by
                                  intro t lp0 lp1 pWt iIdx ibp k₀ k₁ gWt gr igb grp sk bSkel0 bSkel1 body0 body1 f0 f1
                                    ht hfind hsk hskEq hout hb0Eq hinn hb1Eq hbar hwb hlg0 hk0 hlg1 hk1 higb hgWt
                                  have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                                  have htop := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) 256 [] [] hsk).2 [] []
                                  obtain ⟨acc0, cnts0, tail0, _, hcnt0, hres0, _, _, _⟩ :=
                                    htop.2.2 cfg.outerIdx 0 lp0 k₀ lg0_0 tr0_0 bSkel0 body0 hout (by rw [iterListEnv_nil]; exact hlg0) (by rw [iterListEnv_nil]; exact hk0)
                                  obtain ⟨fBody0, hskB0⟩ := extractNestedSkelGo_sub_loop hsk hout
                                  have hsub0 := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) fBody0 [lp0] [(0, k₀)] hskB0).2 acc0 cnts0
                                  have hk1' : k₁ < ((evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ tr1_0).getD (0 : ℤ)).toNat := by
                                    rw [evalInt_noIterVar M₀ [(0, k₀)] hnoTr1]; exact hk1
                                  obtain ⟨acc1, cnts1, tail1, _, hcnt1, hres1, _, _, _⟩ :=
                                    hsub0.2.2 cfg.innerSubIdx 1 lp1 k₁ lg1_0 tr1_0 bSkel1 body1 hinn hlg1 hk1'
                                  obtain ⟨fBody1, hskB1⟩ := extractNestedSkelGo_sub_loop hskB0 hinn
                                  obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
                                    evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ [lp0, lp1] [(1, k₁), (0, k₀)]
                                      fBody1 hskB1 hwb hbar higb hgWt acc1 cnts1
                                  have hround : (cnts1.lookup (barObjId 0)).getD 0 +
                                      nestedSkelRounds cuts L cid M₀ [(1, k₁), (0, k₀)] (bSkel1.take iIdx) = R_in k₀ k₁ iIdx := by
                                    rw [hcnt1, hcnt0, show (([] : List (Nat × Nat)).lookup (barObjId 0)).getD 0 = 0 from rfl, Nat.zero_add,
                                      nestedSkelEq_rounds_go cuts L cid M₀ 256 [] (nestedSkelEq_take_go 256 cfg.outerIdx hskEq),
                                      nestedSkelEq_pfxRounds_go cuts L cid M₀ hb0Eq k₀,
                                      nestedSkelEq_rounds_go cuts L cid M₀ f0 [(0, k₀)] (nestedSkelEq_take_go f0 cfg.innerSubIdx hb0Eq),
                                      nestedSkelEq_pfxRounds_go cuts L cid M₀ hb1Eq k₁,
                                      nestedSkelEq_rounds_go cuts L cid M₀ f1 [(1, k₁), (0, k₀)] (nestedSkelEq_take_go f1 iIdx hb1Eq)]
                                  rw [hround] at hB
                                  simp only [List.nil_append] at hres0
                                  refine ⟨_, idxW, idxB, hltWB, hcta, ?_, ?_⟩
                                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1.foldl
                                      numRawStep ([], [])).1[idxW]? = _
                                    rw [hres0, hres1, List.append_assoc]; exact getElem?_append_left_eq hW
                                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1.foldl
                                      numRawStep ([], [])).1[idxB]? = _
                                    rw [hres0, hres1, List.append_assoc]; exact getElem?_append_left_eq hB
                                -- Helper: outer `cp0` access → copy-thread contrib & CTA wait + inner bar `iIdx` at `(k₀, 0)`
                                have mkCp0Mid : ∀ {a : SharedAccessSummary} {t p k₀ lp0 lp1 pIss iIdx ibp : Nat} {igb : SymTerm}
                                    {grp : SyncGroupSummary} {sk bSkel0 bSkel1 : List NestedSkelItem}
                                    {body0 body1 : List SyncItemSummary} {f0 f1 : Nat},
                                    t < S.sync.ntid →
                                    S.sync.groups.find? (fun g => g.threads.contains t) = some grp →
                                    extractNestedSkel S.sync.ntid grp.items = some sk →
                                    nestedSkelEq sk sk0 = true →
                                    sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) →
                                    nestedSkelEqGo f0 bSkel0 bSkel0_0 = true →
                                    bSkel0[cfg.innerSubIdx]? = some (.loop 1 lp1 lg1_0 tr1_0 bSkel1 body1) →
                                    nestedSkelEqGo f1 bSkel1 bSkel1_0 = true →
                                    bSkel1[iIdx]? = some (.bar ibp igb) →
                                    a.syncPath = [lp0, pIss] →
                                    S.ActiveSharedOcc L cid M₀ cuts a t p [(0, k₀)] →
                                    checkAccOuterCpToInner0 body0 body1 a pIss iIdx = true →
                                    evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1 →
                                    k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ lg1_0 = some 1 →
                                    0 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, 0), (0, k₀)]) M₀ igb = some 1 →
                                    ∃ (tidC : Nat) (xsC : List (SyncActTag × SyncAct × ℤ)) (tagC : SyncActTag)
                                      (xsM : List (SyncActTag × SyncAct × ℤ)) (idxW idxB o₁ : Nat),
                                      a.engine = true ∧ idxW ≤ idxB ∧
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tidC]? = some xsC ∧
                                      xsC[1]? = some (tagC, .contrib o₁ 1, (0 : ℤ)) ∧
                                      tagC.issuerTid = t ∧ tagC.isCopy = true ∧ tagC.releasing = true ∧ tagC.path = a.syncPath ∧ tagC.iters = [(0, k₀)] ∧
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? = some xsM ∧
                                      (∃ tagW, tagW.isCopy = false ∧ xsM[idxW]? = some (tagW, .waitParity o₁ 0, (0 : ℤ))) ∧
                                      (∃ tagB, tagB.releasing = true ∧ xsM[idxB]? = some (tagB, .contrib (barObjId 0) 1, ((R_in k₀ 0 iIdx : Nat) : ℤ))) := by
                                  intro a t p k₀ lp0 lp1 pIss iIdx ibp igb grp sk bSkel0 bSkel1 body0 body1 f0 f1
                                    ht hfind hsk hskEq hout hb0Eq hinn hb1Eq hbar hsp hocc hcp hlg0 hk0 hlg1 h0lt higb
                                  unfold checkAccOuterCpToInner0 at hcp
                                  simp only [Bool.and_eq_true] at hcp
                                  obtain ⟨heA, hissAny⟩ := hcp
                                  obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
                                  cases item with
                                  | loop _ _ _ _ _ _ _ => cases hitemOk
                                  | op _ p' gIss opIss _ =>
                                    cases opIss with
                                    | cpIssue sl sl' =>
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
                                      obtain ⟨⟨⟨⟨⟨hpEq, hslEq⟩, hnoP⟩, hno1Sl⟩, himpIss⟩, hwtAny⟩ := hitemOk
                                      subst hpEq; have hslE := (symTermEq_iff _ _).mp hslEq; subst hslE
                                      obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
                                      cases witem with
                                      | loop _ _ _ _ _ _ _ => cases hwOk
                                      | op _ pWt gWt opWt _ =>
                                        cases opWt with
                                        | cpWait gr =>
                                          simp only [Bool.and_eq_true] at hwOk
                                          obtain ⟨⟨hgrEq, himpWt⟩, hwb⟩ := hwOk
                                          have hgrE := (symTermEq_iff _ _).mp hgrEq; subst hgrE
                                          have htop := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) 256 [] [] hsk).2 [] []
                                          obtain ⟨_, _, _, _, _, _, lsite0, th0, hloopMem0⟩ :=
                                            htop.2.2 cfg.outerIdx 0 lp0 k₀ lg0_0 tr0_0 bSkel0 body0 hout (by rw [iterListEnv_nil]; exact hlg0) (by rw [iterListEnv_nil]; exact hk0)
                                          have hlg0t : evalInt (cutThreadEnv cuts L cid t) M₀ lg0_0 = some 1 := by
                                            rw [← iterListEnv_nil (cutThreadEnv cuts L cid t), evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniLg0, iterListEnv_nil]; exact hlg0
                                          have hk0t : k₀ < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr0_0).getD (0 : ℤ)).toNat := by
                                            rw [← iterListEnv_nil (cutThreadEnv cuts L cid t), evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniTr0, iterListEnv_nil]; exact hk0
                                          have haG : evalInt (accessValEnv cuts L cid t p [(0, k₀)]) M₀ a.guard = some 1 := by
                                            unfold evalInt; rw [hocc.2.2.2]
                                          have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀)]) M₀ gIss = some 1 := by
                                            rw [← evalInt_accessValEnv_noPartVar (p := p) hnoP]
                                            exact evalInt_guardImplies himpIss haG
                                          have hgWt : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, 0), (0, k₀)]) M₀ gWt = some 1 :=
                                            evalInt_guardImpliesAtIter1Zero hgIss himpWt
                                          have hcpBody := evalItemsTagged_mem_body_cpIssue_gen (t := t) (env := cutThreadEnv cuts L cid t)
                                            (M₀ := M₀) (pathPfx := [lp0]) (iters := [(0, k₀)]) hitemMem hgIss
                                          have hcpMem := evalItemsTagged_mem_loop_copies (pathPfx := []) (iters := [])
                                            hloopMem0 (by rw [iterListEnv_nil]; exact hlg0t) (by rw [iterListEnv_nil]; exact hk0t) hcpBody
                                          obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht hfind hcpMem
                                          obtain ⟨xsM, idxW, idxB, hltWB, hctaM, hW, hB⟩ :=
                                            mkInnerCpWaitBar ht hfind hsk hskEq hout hb0Eq hinn hb1Eq hbar hwb hlg0 hk0 hlg1 h0lt higb hgWt
                                          rw [evalInt_noIter1Var M₀ 0 k₀ hno1Sl] at hW
                                          exact ⟨tidC, _, _, xsM, idxW, idxB, _, heA, Nat.le_of_lt hltWB,
                                            htidC, rfl, rfl, rfl, rfl, by simp [hsp], rfl, hctaM, ⟨_, rfl, hW⟩, ⟨_, rfl, hB⟩⟩
                                        | _ => cases hwOk
                                    | _ => cases hitemOk
                                -- Helper: outer `cpWait` before outer bar `oIdx` at outer iter `k₀`
                                have mkOuterCpWaitBar : ∀ {t lp0 pWt oIdx obp k₀ : Nat} {gWt gr ogb : SymTerm}
                                    {grp : SyncGroupSummary} {sk bSkel0 : List NestedSkelItem} {body0 : List SyncItemSummary} {f0 : Nat},
                                    t < S.sync.ntid →
                                    S.sync.groups.find? (fun g => g.threads.contains t) = some grp →
                                    extractNestedSkel S.sync.ntid grp.items = some sk →
                                    nestedSkelEq sk sk0 = true →
                                    sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) →
                                    nestedSkelEqGo f0 bSkel0 bSkel0_0 = true →
                                    bSkel0[oIdx]? = some (.bar obp ogb) →
                                    hasBodyCpWaitBeforeBarN pWt gWt gr oIdx body0 = true →
                                    evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1 →
                                    k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ ogb = some 1 →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀)]) M₀ gWt = some 1 →
                                    let grVal := ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀)]) M₀ gr).getD (0 : ℤ)).toNat
                                    ∃ (xs : List (SyncActTag × SyncAct × ℤ)) (idxW idxB : Nat), idxW < idxB ∧
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? = some xs ∧
                                      xs[idxW]? = some ({ issuerTid := t, path := [lp0, pWt], iters := [(0, k₀)], isCopy := false },
                                        .waitParity (copyObjId (2 * grVal + 1)) 0, (0 : ℤ)) ∧
                                      xs[idxB]? = some ({ issuerTid := t, path := [lp0, obp], iters := [(0, k₀)], isCopy := false },
                                        .contrib (barObjId 0) 1, ((R_out k₀ oIdx : Nat) : ℤ)) := by
                                  intro t lp0 pWt oIdx obp k₀ gWt gr ogb grp sk bSkel0 body0 f0
                                    ht hfind hsk hskEq hout hb0Eq hbar hwb hlg0 hk0 hogb hgWt
                                  have hcta := allEvaluatedThreadsTagged_cta_get S.sync L cid M₀ cuts hdyn ht hfind
                                  have htop := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) 256 [] [] hsk).2 [] []
                                  obtain ⟨acc0, cnts0, tail0, _, hcnt0, hres0, _, _, _⟩ :=
                                    htop.2.2 cfg.outerIdx 0 lp0 k₀ lg0_0 tr0_0 bSkel0 body0 hout (by rw [iterListEnv_nil]; exact hlg0) (by rw [iterListEnv_nil]; exact hk0)
                                  obtain ⟨fBody0, hskB0⟩ := extractNestedSkelGo_sub_loop hsk hout
                                  obtain ⟨idxW, idxB, _, hltWB, hW, hB⟩ :=
                                    evalItemsTagged_bodyCpWait_before_barN cuts L cid M₀ [lp0] [(0, k₀)]
                                      fBody0 hskB0 hwb hbar hogb hgWt acc0 cnts0
                                  have hround : (cnts0.lookup (barObjId 0)).getD 0 +
                                      nestedSkelRounds cuts L cid M₀ [(0, k₀)] (bSkel0.take oIdx) = R_out k₀ oIdx := by
                                    rw [hcnt0, show (([] : List (Nat × Nat)).lookup (barObjId 0)).getD 0 = 0 from rfl, Nat.zero_add,
                                      nestedSkelEq_rounds_go cuts L cid M₀ 256 [] (nestedSkelEq_take_go 256 cfg.outerIdx hskEq),
                                      nestedSkelEq_pfxRounds_go cuts L cid M₀ hb0Eq k₀,
                                      nestedSkelEq_rounds_go cuts L cid M₀ f0 [(0, k₀)] (nestedSkelEq_take_go f0 oIdx hb0Eq)]
                                  rw [hround] at hB
                                  simp only [List.nil_append] at hres0
                                  refine ⟨_, idxW, idxB, hltWB, hcta, ?_, ?_⟩
                                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1.foldl
                                      numRawStep ([], [])).1[idxW]? = _
                                    rw [hres0]; exact getElem?_append_left_eq hW
                                  · change ((DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] grp.items).1.foldl
                                      numRawStep ([], [])).1[idxB]? = _
                                    rw [hres0]; exact getElem?_append_left_eq hB
                                -- Helper: outer `cp` access waited at depth 0 before outer bar `oIdx`
                                have mkCp0OuterMid : ∀ {a : SharedAccessSummary} {t p k₀ lp0 pIss oIdx obp : Nat} {ogb : SymTerm}
                                    {grp : SyncGroupSummary} {sk bSkel0 : List NestedSkelItem} {body0 : List SyncItemSummary} {f0 : Nat},
                                    t < S.sync.ntid →
                                    S.sync.groups.find? (fun g => g.threads.contains t) = some grp →
                                    extractNestedSkel S.sync.ntid grp.items = some sk →
                                    nestedSkelEq sk sk0 = true →
                                    sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) →
                                    nestedSkelEqGo f0 bSkel0 bSkel0_0 = true →
                                    bSkel0[oIdx]? = some (.bar obp ogb) →
                                    a.syncPath = [lp0, pIss] →
                                    S.ActiveSharedOcc L cid M₀ cuts a t p [(0, k₀)] →
                                    checkAccOuterCpBeforeBar body0 a pIss oIdx = true →
                                    evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1 →
                                    k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ ogb = some 1 →
                                    ∃ (tidC : Nat) (xsC : List (SyncActTag × SyncAct × ℤ)) (tagC : SyncActTag)
                                      (xsM : List (SyncActTag × SyncAct × ℤ)) (idxW idxB o₁ : Nat),
                                      a.engine = true ∧ idxW ≤ idxB ∧
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tidC]? = some xsC ∧
                                      xsC[1]? = some (tagC, .contrib o₁ 1, (0 : ℤ)) ∧
                                      tagC.issuerTid = t ∧ tagC.isCopy = true ∧ tagC.releasing = true ∧ tagC.path = a.syncPath ∧ tagC.iters = [(0, k₀)] ∧
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? = some xsM ∧
                                      (∃ tagW, tagW.isCopy = false ∧ xsM[idxW]? = some (tagW, .waitParity o₁ 0, (0 : ℤ))) ∧
                                      (∃ tagB, tagB.releasing = true ∧ xsM[idxB]? = some (tagB, .contrib (barObjId 0) 1, ((R_out k₀ oIdx : Nat) : ℤ))) := by
                                  intro a t p k₀ lp0 pIss oIdx obp ogb grp sk bSkel0 body0 f0
                                    ht hfind hsk hskEq hout hb0Eq hbar hsp hocc hcp hlg0 hk0 hogb
                                  unfold checkAccOuterCpBeforeBar at hcp
                                  simp only [Bool.and_eq_true] at hcp
                                  obtain ⟨heA, hissAny⟩ := hcp
                                  obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
                                  cases item with
                                  | loop _ _ _ _ _ _ _ => cases hitemOk
                                  | op _ p' gIss opIss _ =>
                                    cases opIss with
                                    | cpIssue sl sl' =>
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
                                      obtain ⟨⟨⟨⟨hpEq, hslEq⟩, hnoP⟩, himpIss⟩, hwtAny⟩ := hitemOk
                                      subst hpEq; have hslE := (symTermEq_iff _ _).mp hslEq; subst hslE
                                      obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
                                      cases witem with
                                      | loop _ _ _ _ _ _ _ => cases hwOk
                                      | op _ pWt gWt opWt _ =>
                                        cases opWt with
                                        | cpWait gr =>
                                          simp only [Bool.and_eq_true] at hwOk
                                          obtain ⟨⟨hgrEq, himpWt⟩, hwb⟩ := hwOk
                                          have hgrE := (symTermEq_iff _ _).mp hgrEq; subst hgrE
                                          have htop := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) 256 [] [] hsk).2 [] []
                                          obtain ⟨_, _, _, _, _, _, lsite0, th0, hloopMem0⟩ :=
                                            htop.2.2 cfg.outerIdx 0 lp0 k₀ lg0_0 tr0_0 bSkel0 body0 hout (by rw [iterListEnv_nil]; exact hlg0) (by rw [iterListEnv_nil]; exact hk0)
                                          have hlg0t : evalInt (cutThreadEnv cuts L cid t) M₀ lg0_0 = some 1 := by
                                            rw [← iterListEnv_nil (cutThreadEnv cuts L cid t), evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniLg0, iterListEnv_nil]; exact hlg0
                                          have hk0t : k₀ < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr0_0).getD (0 : ℤ)).toNat := by
                                            rw [← iterListEnv_nil (cutThreadEnv cuts L cid t), evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniTr0, iterListEnv_nil]; exact hk0
                                          have haG : evalInt (accessValEnv cuts L cid t p [(0, k₀)]) M₀ a.guard = some 1 := by
                                            unfold evalInt; rw [hocc.2.2.2]
                                          have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀)]) M₀ gIss = some 1 := by
                                            rw [← evalInt_accessValEnv_noPartVar (p := p) hnoP]
                                            exact evalInt_guardImplies himpIss haG
                                          have hgWt : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀)]) M₀ gWt = some 1 :=
                                            evalInt_guardImplies himpWt hgIss
                                          have hcpBody := evalItemsTagged_mem_body_cpIssue_gen (t := t) (env := cutThreadEnv cuts L cid t)
                                            (M₀ := M₀) (pathPfx := [lp0]) (iters := [(0, k₀)]) hitemMem hgIss
                                          have hcpMem := evalItemsTagged_mem_loop_copies (pathPfx := []) (iters := [])
                                            hloopMem0 (by rw [iterListEnv_nil]; exact hlg0t) (by rw [iterListEnv_nil]; exact hk0t) hcpBody
                                          obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht hfind hcpMem
                                          obtain ⟨xsM, idxW, idxB, hltWB, hctaM, hW, hB⟩ :=
                                            mkOuterCpWaitBar ht hfind hsk hskEq hout hb0Eq hbar hwb hlg0 hk0 hogb hgWt
                                          exact ⟨tidC, _, _, xsM, idxW, idxB, _, heA, Nat.le_of_lt hltWB,
                                            htidC, rfl, rfl, rfl, rfl, by simp [hsp], rfl, hctaM, ⟨_, rfl, hW⟩, ⟨_, rfl, hB⟩⟩
                                        | _ => cases hwOk
                                    | _ => cases hitemOk
                                -- Helper: inner `cp1` access (`k₁ + 1 < nTr1`) → copy-thread contrib & CTA wait + inner bar `iIdx` at `(k₀, k₁ + 1)`
                                have mkCp1Mid : ∀ {a : SharedAccessSummary} {t p k₀ k₁ lp0 lp1 pIss iIdx ibp : Nat} {igb : SymTerm}
                                    {grp : SyncGroupSummary} {sk bSkel0 bSkel1 : List NestedSkelItem}
                                    {body0 body1 : List SyncItemSummary} {f0 f1 : Nat},
                                    t < S.sync.ntid →
                                    S.sync.groups.find? (fun g => g.threads.contains t) = some grp →
                                    extractNestedSkel S.sync.ntid grp.items = some sk →
                                    nestedSkelEq sk sk0 = true →
                                    sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) →
                                    nestedSkelEqGo f0 bSkel0 bSkel0_0 = true →
                                    bSkel0[cfg.innerSubIdx]? = some (.loop 1 lp1 lg1_0 tr1_0 bSkel1 body1) →
                                    nestedSkelEqGo f1 bSkel1 bSkel1_0 = true →
                                    bSkel1[iIdx]? = some (.bar ibp igb) →
                                    a.syncPath = [lp0, lp1, pIss] →
                                    S.ActiveSharedOcc L cid M₀ cuts a t p [(1, k₁), (0, k₀)] →
                                    checkAccInnerCpD1BeforeBar body1 a pIss iIdx = true →
                                    evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1 →
                                    k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ lg1_0 = some 1 →
                                    k₁ + 1 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat →
                                    evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁ + 1), (0, k₀)]) M₀ igb = some 1 →
                                    ∃ (tidC : Nat) (xsC : List (SyncActTag × SyncAct × ℤ)) (tagC : SyncActTag)
                                      (xsM : List (SyncActTag × SyncAct × ℤ)) (idxW idxB o₁ : Nat),
                                      a.engine = true ∧ idxW ≤ idxB ∧
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[tidC]? = some xsC ∧
                                      xsC[1]? = some (tagC, .contrib o₁ 1, (0 : ℤ)) ∧
                                      tagC.issuerTid = t ∧ tagC.isCopy = true ∧ tagC.releasing = true ∧ tagC.path = a.syncPath ∧ tagC.iters = [(1, k₁), (0, k₀)] ∧
                                      (S.sync.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? = some xsM ∧
                                      (∃ tagW, tagW.isCopy = false ∧ xsM[idxW]? = some (tagW, .waitParity o₁ 0, (0 : ℤ))) ∧
                                      (∃ tagB, tagB.releasing = true ∧ xsM[idxB]? = some (tagB, .contrib (barObjId 0) 1, ((R_in k₀ (k₁ + 1) iIdx : Nat) : ℤ))) := by
                                  intro a t p k₀ k₁ lp0 lp1 pIss iIdx ibp igb grp sk bSkel0 bSkel1 body0 body1 f0 f1
                                    ht hfind hsk hskEq hout hb0Eq hinn hb1Eq hbar hsp hocc hcp hlg0 hk0 hlg1 hk1s higb
                                  unfold checkAccInnerCpD1BeforeBar at hcp
                                  simp only [Bool.and_eq_true] at hcp
                                  obtain ⟨heA, hissAny⟩ := hcp
                                  obtain ⟨item, hitemMem, hitemOk⟩ := List.any_eq_true.mp hissAny
                                  cases item with
                                  | loop _ _ _ _ _ _ _ => cases hitemOk
                                  | op _ p' gIss opIss _ =>
                                    cases opIss with
                                    | cpIssue sl sl' =>
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hitemOk
                                      obtain ⟨⟨⟨⟨⟨hpEq, hslEq⟩, hnoP⟩, hsafe⟩, himpIss⟩, hwtAny⟩ := hitemOk
                                      subst hpEq; have hslE := (symTermEq_iff _ _).mp hslEq; subst hslE
                                      obtain ⟨witem, _, hwOk⟩ := List.any_eq_true.mp hwtAny
                                      cases witem with
                                      | loop _ _ _ _ _ _ _ => cases hwOk
                                      | op _ pWt gWt opWt _ =>
                                        cases opWt with
                                        | cpWait gr =>
                                          simp only [Bool.and_eq_true] at hwOk
                                          obtain ⟨⟨hgrEq, himpWt⟩, hwb⟩ := hwOk
                                          have htop := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) 256 [] [] hsk).2 [] []
                                          obtain ⟨_, _, _, _, _, _, lsite0, th0, hloopMem0⟩ :=
                                            htop.2.2 cfg.outerIdx 0 lp0 k₀ lg0_0 tr0_0 bSkel0 body0 hout (by rw [iterListEnv_nil]; exact hlg0) (by rw [iterListEnv_nil]; exact hk0)
                                          obtain ⟨fBody0, hskB0⟩ := extractNestedSkelGo_sub_loop hsk hout
                                          have hsub0 := (evalItemsTagged_nestedSkel_foldl_go cuts L cid M₀ (t := t) fBody0 [lp0] [(0, k₀)] hskB0).2 [] []
                                          have hk10 : k₁ < ((evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ tr1_0).getD (0 : ℤ)).toNat := by
                                            rw [evalInt_noIterVar M₀ [(0, k₀)] hnoTr1]; omega
                                          obtain ⟨_, _, _, _, _, _, lsite1, th1, hloopMem1⟩ :=
                                            hsub0.2.2 cfg.innerSubIdx 1 lp1 k₁ lg1_0 tr1_0 bSkel1 body1 hinn hlg1 hk10
                                          have hlg0t : evalInt (cutThreadEnv cuts L cid t) M₀ lg0_0 = some 1 := by
                                            rw [← iterListEnv_nil (cutThreadEnv cuts L cid t), evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniLg0, iterListEnv_nil]; exact hlg0
                                          have hk0t : k₀ < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr0_0).getD (0 : ℤ)).toNat := by
                                            rw [← iterListEnv_nil (cutThreadEnv cuts L cid t), evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniTr0, iterListEnv_nil]; exact hk0
                                          have hlg1t : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀)]) M₀ lg1_0 = some 1 := by
                                            rw [evalInt_ctaUniform_eq cuts L cid M₀ t 0 [(0, k₀)] huniLg1]; exact hlg1
                                          have hk1t : k₁ < ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₀)]) M₀ tr1_0).getD (0 : ℤ)).toNat := by
                                            rw [evalInt_ctaUniform_eq cuts L cid M₀ t 0 [(0, k₀)] huniTr1]; exact hk10
                                          have haG : evalInt (accessValEnv cuts L cid t p [(1, k₁), (0, k₀)]) M₀ a.guard = some 1 := by
                                            unfold evalInt; rw [hocc.2.2.2]
                                          have hgIss : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁), (0, k₀)]) M₀ gIss = some 1 := by
                                            rw [← evalInt_accessValEnv_noPartVar (p := p) hnoP]
                                            exact evalInt_guardImplies himpIss haG
                                          have hgWt : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(1, k₁ + 1), (0, k₀)]) M₀ gWt = some 1 :=
                                            evalInt_guardImpliesShift1Iter1 hgIss himpWt
                                          have hcpBody1 := evalItemsTagged_mem_body_cpIssue_gen (t := t) (env := cutThreadEnv cuts L cid t)
                                            (M₀ := M₀) (pathPfx := [lp0, lp1]) (iters := [(1, k₁), (0, k₀)]) hitemMem hgIss
                                          have hcpBody0 := evalItemsTagged_mem_loop_copies (pathPfx := [lp0]) (iters := [(0, k₀)])
                                            hloopMem1 hlg1t hk1t hcpBody1
                                          have hcpMem := evalItemsTagged_mem_loop_copies (pathPfx := []) (iters := [])
                                            hloopMem0 (by rw [iterListEnv_nil]; exact hlg0t) (by rw [iterListEnv_nil]; exact hk0t) hcpBody0
                                          obtain ⟨tidC, htidC⟩ := allEvaluatedThreadsTagged_copy_mem S.sync L cid M₀ cuts hdyn ht hfind hcpMem
                                          obtain ⟨xsM, idxW, idxB, hltWB, hctaM, hW, hB⟩ :=
                                            mkInnerCpWaitBar ht hfind hsk hskEq hout hb0Eq hinn hb1Eq hbar hwb hlg0 hk0 hlg1 hk1s higb hgWt
                                          rw [evalVal_shiftIter1_eq (cutThreadEnv cuts L cid t) M₀ [(0, k₀)] hsafe hgrEq] at hW
                                          exact ⟨tidC, _, _, xsM, idxW, idxB, _, heA, Nat.le_of_lt hltWB,
                                            htidC, rfl, rfl, rfl, rfl, by simp [hsp], rfl, hctaM, ⟨_, rfl, hW⟩, ⟨_, rfl, hB⟩⟩
                                        | _ => cases hwOk
                                    | _ => cases hitemOk
                                -- Helper for `splitTid` (used at top-level, `sameOuter`, and `sameInner`)
                                have handleSplit : ∀ (inLoop : Bool) (diff : DiffTidRule) (sm : LoopSameTidRule),
                                    (inLoop = true → it₁ = it₂) →
                                    checkNestedSplitTid S inLoop (decide (i = j))
                                      (pool.map fun vs => poolMinMaxN (poolToNat vs)) disjTable row₁ row₂ diff sm = true →
                                    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ ∨
                                    ∀ addr₁ addr₂,
                                      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
                                      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
                                      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
                                      BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
                                        (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
                                  intro inLoop diff sm hitEq hsp
                                  unfold checkNestedSplitTid at hsp
                                  simp only [Bool.and_eq_true] at hsp
                                  obtain ⟨hdiff, hsm⟩ := hsp
                                  by_cases hteq : t₁ = t₂
                                  · subst hteq
                                    cases sm with
                                    | diffGroups =>
                                      have hm₁ := mem_activeTids_of_active hocc₁
                                      have ha₂p : pureTidAllowed a₂.guard t₁ = true := (List.mem_filter.mp (mem_activeTids_of_active hocc₂)).2
                                      rw [hacc₁] at hsm
                                      have hnot := List.all_eq_true.mp hsm t₁ hm₁
                                      simp [hacc₂, ha₂p] at hnot
                                    | guardContra =>
                                      cases inLoop with
                                      | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte, hacc₁, hacc₂] at hsm
                                        exact absurd (guardsContradictSameTid_sound hsm hocc₁.2.2.2 hocc₂.2.2.2) id
                                      | true =>
                                        simp only [↓reduceIte, hacc₁, hacc₂] at hsm
                                        have heqIt := hitEq rfl; subst heqIt
                                        exact absurd (guardsContradictSameTidIter_sound hsm hocc₁.2.2.2 hocc₂.2.2.2) id
                                    | progOrder =>
                                      simp only [Bool.and_eq_true, beq_iff_eq, hacc₁, hacc₂] at hsm
                                      obtain ⟨⟨hgrpEq, hitOk⟩, hpathOk⟩ := hsm
                                      have hitE : it₁ = it₂ := by
                                        cases inLoop with
                                        | true => exact hitEq rfl
                                        | false =>
                                          simp only [Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at hitOk
                                          have hv₁ := hocc₁.2.2.1; rw [hitOk.1] at hv₁
                                          have hv₂ := hocc₂.2.2.1; rw [hitOk.2] at hv₂
                                          rw [validIters_nil_eq_n hv₁, validIters_nil_eq_n hv₂]
                                      subst hitE
                                      have mkPO : ∀ {x y : SharedAccessSummary},
                                          x.engine = false → x.group = y.group →
                                          (x.async = true ∨ y.async = false) →
                                          ProgramPosLt x.syncPath it₁ y.syncPath it₁ ∨
                                            (programPosCmp 0 x.syncPath it₁ y.syncPath it₁ = .eq ∧ x.syncOrder < y.syncOrder) →
                                          S.SyncBefore L cid M₀ cuts x t₁ it₁ y t₁ it₁ := by
                                        intro x y he hgr hp hpo
                                        refine DrfSummary.syncBefore_of_progOrder he hgr rfl ?_
                                          (fun h₁ h₂ => by rcases hp with h | h <;> simp [h₁, h₂] at h)
                                        rcases hpo with hlt | ⟨heq, hord⟩
                                        · left; exact hlt
                                        · right; exact ⟨heq, hord⟩
                                      cases hsp1 : a₁.syncPath with
                                      | nil => rw [hsp1] at hpathOk; cases hpathOk
                                      | cons u1 r1 =>
                                        cases r1 with
                                        | nil => rw [hsp1] at hpathOk; cases hpathOk
                                        | cons v1 r1' =>
                                          cases r1' with
                                          | nil =>
                                            cases hsp2 : a₂.syncPath with
                                            | nil => rw [hsp1, hsp2] at hpathOk; cases hpathOk
                                            | cons u2 r2 =>
                                              cases r2 with
                                              | nil => rw [hsp1, hsp2] at hpathOk; cases hpathOk
                                              | cons v2 r2' =>
                                                cases r2' with
                                                | cons _ _ => rw [hsp1, hsp2] at hpathOk; cases hpathOk
                                                | nil =>
                                                  rw [hsp1, hsp2] at hpathOk
                                                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hpathOk
                                                  obtain ⟨huEq, hdir⟩ := hpathOk; subst huEq
                                                  rcases hdir with ⟨⟨he1, hp1⟩, hlt | ⟨hvEq, hord⟩⟩ | ⟨⟨he2, hp2⟩, hlt | ⟨hvEq, hord⟩⟩
                                                  · left; left; exact mkPO he1 hgrpEq hp1 (Or.inl (by unfold ProgramPosLt programPosCmp; rw [hsp1, hsp2]; simp [programPosCmp, hlt]))
                                                  · left; left; subst hvEq; exact mkPO he1 hgrpEq hp1 (Or.inr ⟨by unfold programPosCmp; rw [hsp1, hsp2]; simp [programPosCmp], hord⟩)
                                                  · left; right; exact mkPO he2 hgrpEq.symm hp2 (Or.inl (by unfold ProgramPosLt programPosCmp; rw [hsp1, hsp2]; simp [programPosCmp, hlt]))
                                                  · left; right; subst hvEq; exact mkPO he2 hgrpEq.symm hp2 (Or.inr ⟨by unfold programPosCmp; rw [hsp1, hsp2]; simp [programPosCmp], hord⟩)
                                          | cons w1 r1'' =>
                                            cases r1'' with
                                            | cons _ _ => rw [hsp1] at hpathOk; cases hpathOk
                                            | nil =>
                                              cases hsp2 : a₂.syncPath with
                                              | nil => rw [hsp1, hsp2] at hpathOk; cases hpathOk
                                              | cons u2 r2 =>
                                                cases r2 with
                                                | nil => rw [hsp1, hsp2] at hpathOk; cases hpathOk
                                                | cons v2 r2' =>
                                                  cases r2' with
                                                  | nil => rw [hsp1, hsp2] at hpathOk; cases hpathOk
                                                  | cons w2 r2'' =>
                                                    cases r2'' with
                                                    | cons _ _ => rw [hsp1, hsp2] at hpathOk; cases hpathOk
                                                    | nil =>
                                                      rw [hsp1, hsp2] at hpathOk
                                                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hpathOk
                                                      obtain ⟨⟨huEq, hvEq⟩, hdir⟩ := hpathOk; subst huEq; subst hvEq
                                                      rcases hdir with ⟨⟨he1, hp1⟩, hlt | ⟨hwEq, hord⟩⟩ | ⟨⟨he2, hp2⟩, hlt | ⟨hwEq, hord⟩⟩
                                                      · left; left; exact mkPO he1 hgrpEq hp1 (Or.inl (by unfold ProgramPosLt programPosCmp; rw [hsp1, hsp2]; simp [programPosCmp, hlt]))
                                                      · left; left; subst hwEq; exact mkPO he1 hgrpEq hp1 (Or.inr ⟨by unfold programPosCmp; rw [hsp1, hsp2]; simp [programPosCmp], hord⟩)
                                                      · left; right; exact mkPO he2 hgrpEq.symm hp2 (Or.inl (by unfold ProgramPosLt programPosCmp; rw [hsp1, hsp2]; simp [programPosCmp, hlt]))
                                                      · left; right; subst hwEq; exact mkPO he2 hgrpEq.symm hp2 (Or.inr ⟨by unfold programPosCmp; rw [hsp1, hsp2]; simp [programPosCmp], hord⟩)
                                    | selfPartDisj =>
                                      simp only [Bool.and_eq_true, decide_eq_true_eq, hacc₁] at hsm
                                      obtain ⟨⟨hij, hitOk⟩, hspd⟩ := hsm
                                      have haEq : a₁ = a₂ := hsame hij
                                      subst hij; subst haEq
                                      have hitE : it₁ = it₂ := by
                                        cases inLoop with
                                        | true => exact hitEq rfl
                                        | false =>
                                          simp only [Bool.false_or, List.isEmpty_iff] at hitOk
                                          have hv₁ := hocc₁.2.2.1; rw [hitOk] at hv₁
                                          have hv₂ := hocc₂.2.2.1; rw [hitOk] at hv₂
                                          rw [validIters_nil_eq_n hv₁, validIters_nil_eq_n hv₂]
                                      subst hitE
                                      have hpNe : p₁ ≠ p₂ := fun hp => hne (by simp [hp])
                                      right; intro addr₁ addr₂ he1 he2
                                      exact Or.inl (disjointMod_of_checkSelfPartDisj hspd hocc₁ hocc₂ hpNe he1 he2)
                                  · cases diff with
                                    | pureTid =>
                                      unfold checkPureTidMode2 at hdiff
                                      cases ho₁ : row₁.pureRef? with
                                      | none => rw [ho₁] at hdiff; cases hdiff
                                      | some pr₁ =>
                                        cases ho₂ : row₂.pureRef? with
                                        | none => rw [ho₁, ho₂] at hdiff; cases hdiff
                                        | some pr₂ =>
                                          rcases pr₁ with ⟨o₁, idx₁⟩; rcases pr₂ with ⟨o₂, idx₂⟩
                                          rw [ho₁, ho₂] at hdiff; rw [ho₁] at hp₁g; rw [ho₂] at hp₂g
                                          obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpureSpec.2 ha₁ hp₁g
                                          obtain ⟨core₂, vs₂, hsp₂, hpool₂, hev₂⟩ := hpureSpec.2 ha₂ hp₂g
                                          have hdiv₁ : (t₁ * a₁.parts + p₁) / a₁.parts = t₁ := by
                                            have hp1Lt := hocc₁.2.1; have hpos : 0 < a₁.parts := by omega
                                            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp1Lt, Nat.zero_add]
                                          have hdiv₂ : (t₂ * a₂.parts + p₂) / a₂.parts = t₂ := by
                                            have hp2Lt := hocc₂.2.1; have hpos : 0 < a₂.parts := by omega
                                            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp2Lt, Nat.zero_add]
                                          have hdivNe : (t₁ * a₁.parts + p₁) / a₁.parts ≠ (t₂ * a₂.parts + p₂) / a₂.parts := by
                                            rw [hdiv₁, hdiv₂]; exact hteq
                                          have hcached : ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → k₁ / a₁.parts ≠ k₂ / a₂.parts →
                                              DisjointMod 4294967296 x₁ a₁.bytes
                                                (if ((o₂ - o₁) % 4294967296) == 0 then x₂ else (x₂ + (o₂ - o₁) % 4294967296) % 4294967296) a₂.bytes := by
                                            simp only [Bool.or_eq_true, Bool.and_eq_true, hacc₁, hacc₂,
                                              List.getElem?_map, hpool₁, hpool₂, Option.map_some] at hdiff
                                            rcases hdiff with ⟨_, hbb⟩ | hmem
                                            · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
                                            · exact hdisjSpec.2.2.1 (List.contains_iff_mem.mp hmem) hpool₁ hpool₂
                                          obtain ⟨z₁, hz₁, hm₁⟩ := hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁
                                          obtain ⟨z₂, hz₂, hm₂⟩ := hev₂ L cid M₀ cuts t₂ p₂ it₂ hocc₂
                                          right; intro addr₁ addr₂ he1 he2
                                          refine Or.inl (disj_of_pureTidSplit (diffOnly := false)
                                            (vs₁ := [(t₁ * a₁.parts + p₁, z₁)]) (vs₂ := [(t₂ * a₂.parts + p₂, z₂)])
                                            hocc₁ hocc₂ (fun h => by cases h) hsp₁ hsp₂
                                            ⟨z₁, hz₁, List.mem_singleton.mpr rfl⟩ ⟨z₂, hz₂, List.mem_singleton.mpr rfl⟩
                                            (fun k₁ x₁ k₂ x₂ h1 h2 _ => by
                                              simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
                                              obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
                                              exact hcached _ _ _ _ hm₁ hm₂ hdivNe)
                                            addr₁ addr₂ he1 he2)
                                    | pureTidMod m =>
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdiff
                                      obtain ⟨hm3, hdiff⟩ := hdiff
                                      cases hf₁ : row₁.mods.find? (·.1 == m) with
                                      | none => rw [hf₁] at hdiff; cases hdiff
                                      | some p₁m =>
                                        cases hf₂ : row₂.mods.find? (·.1 == m) with
                                        | none => rw [hf₁, hf₂] at hdiff; cases hdiff
                                        | some p₂m =>
                                          rw [hf₁, hf₂] at hdiff
                                          have hm₁Mem := List.mem_of_find?_eq_some hf₁
                                          have hm₂Mem := List.mem_of_find?_eq_some hf₂
                                          have hm₁Eq : p₁m.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf₁)
                                          have hm₂Eq : p₂m.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf₂)
                                          rcases p₁m with ⟨m₁, idx₁⟩; rcases p₂m with ⟨m₂, idx₂⟩
                                          simp only at hm₁Eq hm₂Eq; subst hm₁Eq; subst hm₂Eq
                                          obtain ⟨off₁, core₁, vs₁, hm1Pos, hdvd, hsp₁, hpool₁, hev₁⟩ := precompModAddrs_get hmod ha₁ hm₁g hm₁Mem
                                          obtain ⟨off₂, core₂, vs₂, _, _, hsp₂, hpool₂, hev₂⟩ := precompModAddrs_get hmod ha₂ hm₂g hm₂Mem
                                          simp only [hacc₁, hacc₂] at hdiff
                                          have hcached := hdisjSpec.2.2.2 hm3 (List.contains_iff_mem.mp hdiff) hpool₁ hpool₂
                                          right; intro addr₁ addr₂ he1 he2
                                          exact Or.inl (disj_of_pureTidModSplit_sem hocc₁ hocc₂ (fun _ => hteq) hm1Pos hdvd
                                            hsp₁ hsp₂ hev₁ hev₂ hcached addr₁ addr₂ he1 he2)
                                -- Helper for `pureTidAll`
                                have handlePureTidAll :
                                    checkPureTidMode2 (pool.map fun vs => poolMinMaxN (poolToNat vs)) disjTable row₁ row₂ 0 = true →
                                    ∀ addr₁ addr₂,
                                      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
                                      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
                                      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
                                      BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
                                        (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
                                  intro hp0 addr₁ addr₂ he1 he2
                                  unfold checkPureTidMode2 at hp0
                                  cases ho₁ : row₁.pureRef? with
                                  | none => rw [ho₁] at hp0; cases hp0
                                  | some pr₁ =>
                                    cases ho₂ : row₂.pureRef? with
                                    | none => rw [ho₁, ho₂] at hp0; cases hp0
                                    | some pr₂ =>
                                      rcases pr₁ with ⟨o₁, idx₁⟩; rcases pr₂ with ⟨o₂, idx₂⟩
                                      rw [ho₁, ho₂] at hp0; rw [ho₁] at hp₁g; rw [ho₂] at hp₂g
                                      obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpureSpec.2 ha₁ hp₁g
                                      obtain ⟨core₂, vs₂, hsp₂, hpool₂, hev₂⟩ := hpureSpec.2 ha₂ hp₂g
                                      have hcached : ∀ k₁ x₁ k₂ x₂, (k₁, x₁) ∈ vs₁ → (k₂, x₂) ∈ vs₂ → (false = true → k₁ ≠ k₂) →
                                          DisjointMod 4294967296 x₁ a₁.bytes
                                            (if ((o₂ - o₁) % 4294967296) == 0 then x₂ else (x₂ + (o₂ - o₁) % 4294967296) % 4294967296) a₂.bytes := by
                                        simp only [Bool.or_eq_true, Bool.and_eq_true, hacc₁, hacc₂,
                                          List.getElem?_map, hpool₁, hpool₂, Option.map_some] at hp0
                                        rcases hp0 with ⟨_, hbb⟩ | hmem
                                        · intro k₁ x₁ k₂ x₂ hm₁ hm₂ _; exact checkBoundsDisj32N_sound hbb k₁ x₁ k₂ x₂ hm₁ hm₂
                                        · exact hdisjSpec.1 (List.contains_iff_mem.mp hmem) hpool₁ hpool₂
                                      exact Or.inl (disj_of_pureTidSplit (diffOnly := false) hocc₁ hocc₂ (fun h => by cases h)
                                        hsp₁ hsp₂ (hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁) (hev₂ L cid M₀ cuts t₂ p₂ it₂ hocc₂) hcached addr₁ addr₂ he1 he2)
                                -- Helper for `pureTidSelf` when `i = j` and `it₁ = it₂`
                                have handlePureTidSelf :
                                    i = j → it₁ = it₂ →
                                    checkPureTidMode2 (pool.map fun vs => poolMinMaxN (poolToNat vs)) disjTable row₁ row₁ 1 = true →
                                    ∀ addr₁ addr₂,
                                      evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
                                      evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
                                      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
                                      BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
                                        (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
                                  intro hij hitE hp1 addr₁ addr₂ he1 he2
                                  have haeq : a₁ = a₂ := hsame hij
                                  subst hij; subst haeq; subst hitE
                                  unfold checkPureTidMode2 at hp1
                                  cases ho₁ : row₁.pureRef? with
                                  | none => rw [ho₁] at hp1; cases hp1
                                  | some pr₁ =>
                                    rcases pr₁ with ⟨o₁, idx₁⟩
                                    rw [ho₁] at hp1 hp₁g
                                    simp only [bne_self_eq_false, Bool.false_and, Bool.false_or, hacc₁] at hp1
                                    obtain ⟨core₁, vs₁, hsp₁, hpool₁, hev₁⟩ := hpureSpec.2 ha₁ hp₁g
                                    have hcached := hdisjSpec.2.1 (List.contains_iff_mem.mp hp1) hpool₁ hpool₁
                                    have hdelta0 : (o₁ - o₁) % 4294967296 = 0 := by simp
                                    have hkeyNe : t₁ * a₁.parts + p₁ ≠ t₂ * a₁.parts + p₂ := by
                                      intro heq
                                      have hp1Lt := hocc₁.2.1; have hp2Lt := hocc₂.2.1; have hpos : 0 < a₁.parts := by omega
                                      have htEq : t₁ = t₂ := by
                                        have h1 : (t₁ * a₁.parts + p₁) / a₁.parts = t₁ := by
                                          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp1Lt, Nat.zero_add]
                                        have h2 : (t₂ * a₁.parts + p₂) / a₁.parts = t₂ := by
                                          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp2Lt, Nat.zero_add]
                                        rw [← h1, ← h2, heq]
                                      have hpEq : p₁ = p₂ := by subst htEq; omega
                                      exact hne (by simp [htEq, hpEq])
                                    exact Or.inl (disj_of_pureTidSplit (diffOnly := true) hocc₁ hocc₂ (fun _ => hkeyNe)
                                      hsp₁ hsp₁ (hev₁ L cid M₀ cuts t₁ p₁ it₁ hocc₁) (hev₁ L cid M₀ cuts t₂ p₂ it₁ hocc₂)
                                      hcached addr₁ addr₂ he1 he2)
                                -- Main case analysis on `rule`
                                cases rule with
                                | readOnly =>
                                  simp only [checkNestedPairRowRule, hacc₁, hacc₂, Bool.not_eq_true', Bool.or_eq_false_iff] at hrule
                                  rcases hw with h | h <;> simp [h] at hrule
                                | benignSameAddr =>
                                  simp only [checkNestedPairRowRule, hacc₁, hacc₂] at hrule
                                  right; intro addr₁ addr₂ he1 he2
                                  exact Or.inr (benign_of_checkBenignSameAddr hrule addr₁ addr₂ he1 he2)
                                | intervalDisj =>
                                  simp only [checkNestedPairRowRule, hacc₁, hacc₂] at hrule
                                  cases ho₁ : row₁.iv? with
                                  | none => rw [ho₁] at hrule; cases hrule
                                  | some iv₁ =>
                                    cases ho₂ : row₂.iv? with
                                    | none => rw [ho₁, ho₂] at hrule; cases hrule
                                    | some iv₂ =>
                                      rw [ho₁, ho₂] at hrule; rw [ho₁] at hiv₁g; rw [ho₂] at hiv₂g
                                      right; intro addr₁ addr₂ he1 he2
                                      exact Or.inl (disj_of_intervalsSpec hivSpec ha₁ ha₂ hiv₁g hiv₂g hrule hntid hcid hcuts hocc₁ hocc₂ addr₁ addr₂ he1 he2)
                                | pureTidAll =>
                                  simp only [checkNestedPairRowRule] at hrule
                                  right; exact handlePureTidAll hrule
                                | pureTidModAll m =>
                                  simp only [checkNestedPairRowRule, Bool.and_eq_true, decide_eq_true_eq] at hrule
                                  obtain ⟨hm3, hrule⟩ := hrule
                                  cases hf₁ : row₁.mods.find? (·.1 == m) with
                                  | none => rw [hf₁] at hrule; cases hrule
                                  | some p₁m =>
                                    cases hf₂ : row₂.mods.find? (·.1 == m) with
                                    | none => rw [hf₁, hf₂] at hrule; cases hrule
                                    | some p₂m =>
                                      rw [hf₁, hf₂] at hrule
                                      have hm₁Mem := List.mem_of_find?_eq_some hf₁
                                      have hm₂Mem := List.mem_of_find?_eq_some hf₂
                                      have hm₁Eq : p₁m.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf₁)
                                      have hm₂Eq : p₂m.1 = m := beq_iff_eq.mp (by simpa using List.find?_some hf₂)
                                      rcases p₁m with ⟨m₁, idx₁⟩; rcases p₂m with ⟨m₂, idx₂⟩
                                      simp only at hm₁Eq hm₂Eq; subst hm₁Eq; subst hm₂Eq
                                      obtain ⟨off₁, core₁, vs₁, hm1Pos, hdvd, hsp₁, hpool₁, hev₁⟩ := precompModAddrs_get hmod ha₁ hm₁g hm₁Mem
                                      obtain ⟨off₂, core₂, vs₂, _, _, hsp₂, hpool₂, hev₂⟩ := precompModAddrs_get hmod ha₂ hm₂g hm₂Mem
                                      simp only [hacc₁, hacc₂] at hrule
                                      have hcached := precompDisjMode_modAll_get hdisj hm3 (List.contains_iff_mem.mp hrule) hpool₁ hpool₂
                                      right; intro addr₁ addr₂ he1 he2
                                      exact Or.inl (disj_of_pureTidModSplit_sem hocc₁ hocc₂ (fun h => by cases h) hm1Pos hdvd
                                        hsp₁ hsp₂ hev₁ hev₂ hcached addr₁ addr₂ he1 he2)
                                | pureTidSelf =>
                                  simp only [checkNestedPairRowRule, hacc₁, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hrule
                                  obtain ⟨⟨hij, hnil⟩, hp1⟩ := hrule
                                  have haeq : a₁ = a₂ := hsame hij
                                  have hit1 : it₁ = [] := validIters_nil_eq_n (by have hv := hocc₁.2.2.1; rwa [hnil] at hv)
                                  have hit2 : it₂ = [] := validIters_nil_eq_n (by have hv := hocc₂.2.2.1; rwa [← haeq, hnil] at hv)
                                  right; exact handlePureTidSelf hij (by rw [hit1, hit2]) hp1
                                | splitTid diff sm =>
                                  simp only [checkNestedPairRowRule] at hrule
                                  exact handleSplit false diff sm (fun h => by cases h) hrule
                                | sameOuter fwd bwd same =>
                                  simp only [checkNestedPairRowRule, hacc₁, hacc₂, Bool.and_eq_true, beq_iff_eq] at hrule
                                  obtain ⟨⟨⟨⟨hproxyEq, hlg0Or⟩, hfwd⟩, hbwd⟩, hsameOut⟩ := hrule
                                  have hproxy12 : (a₁.async || !a₂.async) = true := by cases h : a₁.async <;> simp [← hproxyEq, h]
                                  have hproxy21 : (a₂.async || !a₁.async) = true := by cases h : a₁.async <;> simp [← hproxyEq, h]
                                  obtain ⟨grp₁, sk₁, lp0₁, bSkel0₁, body0₁, f0₁, lp1₁, bSkel1₁, body1₁, f1₁,
                                      ht₁, hg₁, hfind₁, hsk₁, hskEq₁, hout₁, hb0Eq₁, hinn₁, hb1Eq₁, hnd₁⟩ :=
                                    getGrpSkel ha₁ hd₁ hocc₁
                                  obtain ⟨grp₂, sk₂, lp0₂, bSkel0₂, body0₂, f0₂, lp1₂, bSkel1₂, body1₂, f1₂,
                                      ht₂, hg₂, hfind₂, hsk₂, hskEq₂, hout₂, hb0Eq₂, hinn₂, hb1Eq₂, hnd₂⟩ :=
                                    getGrpSkel ha₂ hd₂ hocc₂
                                  -- Unpack `checkNestedAccData` into outer/inner structural shape for any active access
                                  have unpackAcc : ∀ {a : SharedAccessSummary} {d : NestedAccData} {t p : Nat} {it : List (Nat × Nat)}
                                      {sk bSkel0 bSkel1 : List NestedSkelItem} {body0 body1 : List SyncItemSummary} {lp0 lp1 f0 f1 : Nat},
                                      sk[cfg.outerIdx]? = some (.loop 0 lp0 lg0_0 tr0_0 bSkel0 body0) →
                                      nestedSkelEqGo f0 bSkel0 bSkel0_0 = true →
                                      bSkel0[cfg.innerSubIdx]? = some (.loop 1 lp1 lg1_0 tr1_0 bSkel1 body1) →
                                      nestedSkelEqGo f1 bSkel1 bSkel1_0 = true →
                                      checkNestedAccData cfg sk a d = true →
                                      S.ActiveSharedOcc L cid M₀ cuts a t p it →
                                      ∃ leadBp k₀,
                                        bSkel0[cfg.leadBarIdx]? = some (.bar leadBp gLead0) ∧
                                        k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat ∧
                                        (d.impLg0 = true → evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1) ∧
                                        (d.impLg1 = true → evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ lg1_0 = some 1) ∧
                                        (d.impBody = true → evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ cfg.gBody = some 1) ∧
                                        (it = [(0, k₀)] ∨ ∃ k₁, it = [(1, k₁), (0, k₀)]) ∧
                                        (it.lookup 0 = some k₀) ∧
                                        (∃ px rx, a.syncPath = lp0 :: px :: rx) ∧
                                        (d.afterLead = true → ProgramPosLt [lp0, leadBp] [(0, k₀)] a.syncPath it) ∧
                                        (∀ oIdx, d.befOuterBars.any (fun (o, imp) => o == oIdx && imp) = true →
                                          ∃ obp ogb, bSkel0[oIdx]? = some (.bar obp ogb) ∧
                                            evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ ogb = some 1 ∧
                                            ((a.engine = false ∧ ProgramPosLe a.syncPath it [lp0, obp] [(0, k₀)]) ∨
                                             (∃ p', a.syncPath = [lp0, p'] ∧ it = [(0, k₀)] ∧ checkAccOuterCpBeforeBar body0 a p' oIdx = true))) ∧
                                        (∀ oIdx, d.aftOuterBars.any (fun (o, imp) => o == oIdx && imp) = true →
                                          ∃ obp ogb, bSkel0[oIdx]? = some (.bar obp ogb) ∧
                                            evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ ogb = some 1 ∧
                                            ProgramPosLt [lp0, obp] [(0, k₀)] a.syncPath it) ∧
                                        (d.isInner = false → ∃ p', a.syncPath = [lp0, p'] ∧ it = [(0, k₀)] ∧
                                          (d.befInnerLoop = true → a.engine = false ∧ p' < lp1) ∧
                                          (∀ iIdx, d.cp0InnerBars.any (fun (ii, imp) => ii == iIdx && imp) = true →
                                            ∃ ibp igb, bSkel1[iIdx]? = some (.bar ibp igb) ∧
                                              0 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat ∧
                                              evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, 0), (0, k₀)]) M₀ igb = some 1 ∧
                                              checkAccOuterCpToInner0 body0 body1 a p' iIdx = true)) ∧
                                        (d.isInner = true → ∃ p' k₁, a.syncPath = [lp0, lp1, p'] ∧ it = [(1, k₁), (0, k₀)] ∧
                                          k₁ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat ∧
                                          (d.notLast1 = true →
                                            k₁ + 1 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat ∧
                                            ∃ zb : ℤ, base0.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int zb) ∧
                                              0 ≤ zb ∧ zb < 2147483648) ∧
                                          (∀ iIdx, d.befInnerBars.any (fun (ii, imp) => ii == iIdx && imp) = true →
                                            ∃ ibp igb, bSkel1[iIdx]? = some (.bar ibp igb) ∧
                                              a.engine = false ∧ p' ≤ ibp ∧
                                              evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁), (0, k₀)]) M₀ igb = some 1) ∧
                                          (∀ iIdx, d.cp1InnerBars.any (fun (ii, imp) => ii == iIdx && imp) = true →
                                            ∃ ibp igb, bSkel1[iIdx]? = some (.bar ibp igb) ∧
                                              evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁ + 1), (0, k₀)]) M₀ igb = some 1 ∧
                                              checkAccInnerCpD1BeforeBar body1 a p' iIdx = true) ∧
                                          (∀ iIdx, d.aftInnerBars.any (fun (ii, imp) => ii == iIdx && imp) = true →
                                            ∃ ibp igb, bSkel1[iIdx]? = some (.bar ibp igb) ∧
                                              ibp < p' ∧
                                              evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁), (0, k₀)]) M₀ igb = some 1)) := by
                                    intro a d t p it sk bSkel0 bSkel1 body0 body1 lp0 lp1 f0 f1 hout hb0Eq hinn hb1Eq hnd hocc
                                    obtain ⟨leadBp, hlead⟩ := nestedSkelEqGo_getElem_bar_rev hb0Eq hlead0
                                    simp only [checkNestedAccData, hout, hlead, hinn] at hnd
                                    simp only [Bool.and_eq_true] at hnd
                                    obtain ⟨⟨⟨himp0, himp1⟩, himpB⟩, hbr⟩ := hnd
                                    have haG : evalInt (accessValEnv cuts L cid t p it) M₀ a.guard = some 1 := by
                                      unfold evalInt; rw [hocc.2.2.2]
                                    -- Helper for `ogb` uniformity & `noIter1Var`
                                    have hogbProps : ∀ {oIdx obp : Nat} {ogb : SymTerm},
                                        bSkel0[oIdx]? = some (.bar obp ogb) →
                                        isCtaUniformTerm ogb = true ∧ noIter1Var ogb = true := by
                                      intro oIdx obp ogb hb
                                      obtain ⟨obp0, hb0⟩ := nestedSkelEqGo_getElem_bar hb0Eq hb
                                      have hu := nestedSkelUniform_getElem_bar huniB0 hb0
                                      have hn := List.all_eq_true.mp hno1Ogb0 _ (List.mem_of_getElem? hb0)
                                      exact ⟨hu, hn⟩
                                    have higbProps : ∀ {iIdx ibp : Nat} {igb : SymTerm},
                                        bSkel1[iIdx]? = some (.bar ibp igb) →
                                        isCtaUniformTerm igb = true ∧ noIter1Var igb = true := by
                                      intro iIdx ibp igb hb
                                      obtain ⟨ibp0, hb0⟩ := nestedSkelEqGo_getElem_bar hb1Eq hb
                                      have hu := nestedSkelUniform_getElem_bar huniB1 hb0
                                      have hn := List.all_eq_true.mp hno1Igb0 _ (List.mem_of_getElem? hb0)
                                      exact ⟨hu, hn⟩
                                    -- Note: in `bSkel0`, `leadBp` vs `lp1` when `leadBarIdx < innerSubIdx`
                                    cases hdIs : d.isInner with
                                    | false =>
                                      simp only [hdIs, Bool.not_false, ↓reduceIte] at hbr
                                      cases hsp : a.syncPath with
                                      | nil => rw [hsp] at hbr; cases hbr
                                      | cons lp0' r1 =>
                                        cases r1 with
                                        | nil => rw [hsp] at hbr; cases hbr
                                        | cons p' r2 =>
                                          cases r2 with
                                          | cons _ _ => rw [hsp] at hbr; cases hbr
                                          | nil =>
                                            cases hitA : a.iters with
                                            | nil => rw [hsp, hitA] at hbr; cases hbr
                                            | cons ip0 ir0 =>
                                              rcases ip0 with ⟨d0', tr0'⟩
                                              cases d0' with
                                              | succ _ => rw [hsp, hitA] at hbr; cases hbr
                                              | zero =>
                                                cases ir0 with
                                                | cons _ _ => rw [hsp, hitA] at hbr; cases hbr
                                                | nil =>
                                                  rw [hsp, hitA] at hbr
                                                  simp only [Bool.and_eq_true, beq_iff_eq] at hbr
                                                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlpE, htrE⟩, _⟩, haLead⟩, hbefO⟩, haftO⟩, hbefI⟩, _⟩, hcp0⟩, _⟩, _⟩, _⟩ := hbr
                                                  rcases hlpE with rfl
                                                  have htrEq := (symTermEq_iff _ _).mp htrE; rw [htrEq] at hitA
                                                  have hv := hocc.2.2.1; rw [hitA] at hv
                                                  obtain ⟨k₀, rfl, hk0'⟩ := validIters_single0 hv
                                                  have hk0 : k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat := by
                                                    rwa [evalInt_noIter_iter_to_0 huniTr0 hnoTr0] at hk0'
                                                  refine ⟨leadBp, k₀, hlead, hk0, ?_, ?_, ?_, Or.inl rfl, rfl, ⟨p', [], rfl⟩, ?_, ?_, ?_, ?_, (fun h => by cases h)⟩
                                                  · intro h1; rw [h1] at himp0; simp only [Bool.not_true, Bool.false_or] at himp0
                                                    rw [← evalInt_noIter_access_to_0 (t := t) (p := p) (it := [(0, k₀)]) huniLg0 hnoLg0]
                                                    exact evalInt_guardImplies himp0 haG
                                                  · intro h1; rw [h1] at himp1; simp only [Bool.not_true, Bool.false_or] at himp1
                                                    cases hfb : cfg.impLg1FromBody with
                                                    | false =>
                                                      rw [hfb] at himp1; simp only [Bool.false_eq_true, ↓reduceIte] at himp1
                                                      rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(0, k₀)]) huniLg1 hno1Lg1 (Or.inl rfl)]
                                                      exact evalInt_guardImplies himp1 haG
                                                    | true =>
                                                      rw [hfb] at himp1; simp only [↓reduceIte] at himp1
                                                      rw [himp1] at himpB; simp only [Bool.not_true, Bool.false_or] at himpB
                                                      have hgb : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ cfg.gBody = some 1 := by
                                                        rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(0, k₀)]) huniBody hno1Body (Or.inl rfl)]
                                                        exact evalInt_guardImplies himpB haG
                                                      have hlg1E : lg1_0 = cfg.lg1 := by
                                                        rcases hlg1CfgEq with hfl | heq
                                                        · rw [hfb] at hfl; cases hfl
                                                        · exact heq
                                                      rw [hlg1E]
                                                      exact hInnerGuard hfb L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid k₀ hgb
                                                  · intro h1; rw [h1] at himpB; simp only [Bool.not_true, Bool.false_or] at himpB
                                                    rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(0, k₀)]) huniBody hno1Body (Or.inl rfl)]
                                                    exact evalInt_guardImplies himpB haG
                                                  · intro h1; rw [h1] at haLead; simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at haLead
                                                    exact progPosLt_outer_same_p rfl rfl haLead
                                                  · intro oIdx hany
                                                    obtain ⟨⟨o', imp'⟩, hmem, hok⟩ := List.any_eq_true.mp hany
                                                    simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                    obtain ⟨rfl, rfl⟩ := hok
                                                    have hall := List.all_eq_true.mp hbefO _ hmem; dsimp only at hall
                                                    cases hbo : bSkel0[o']? with
                                                    | none => rw [hbo] at hall; cases hall
                                                    | some itO =>
                                                      cases itO with
                                                      | loop _ _ _ _ _ _ => rw [hbo] at hall; cases hall
                                                      | bar obp ogb =>
                                                        rw [hbo] at hall; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                                                          decide_eq_true_eq, Bool.not_true, Bool.false_or] at hall
                                                        obtain ⟨hposOrCp, himpO⟩ := hall
                                                        obtain ⟨huO, hnO⟩ := hogbProps hbo
                                                        refine ⟨obp, ogb, rfl, ?_, ?_⟩
                                                        · rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(0, k₀)]) huO hnO (Or.inl rfl)]
                                                          exact evalInt_guardImplies himpO haG
                                                        · rcases hposOrCp with ⟨heF, hleP⟩ | hcpO
                                                          · exact Or.inl ⟨heF, progPosLe_outer_same_p rfl rfl hleP⟩
                                                          · exact Or.inr ⟨p', rfl, rfl, hcpO⟩
                                                  · intro oIdx hany
                                                    obtain ⟨⟨o', imp'⟩, hmem, hok⟩ := List.any_eq_true.mp hany
                                                    simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                    obtain ⟨rfl, rfl⟩ := hok
                                                    have hall := List.all_eq_true.mp haftO _ hmem; dsimp only at hall
                                                    cases hbo : bSkel0[o']? with
                                                    | none => rw [hbo] at hall; cases hall
                                                    | some itO =>
                                                      cases itO with
                                                      | loop _ _ _ _ _ _ => rw [hbo] at hall; cases hall
                                                      | bar obp ogb =>
                                                        rw [hbo] at hall; simp only [Bool.and_eq_true,
                                                          decide_eq_true_eq, Bool.not_true, Bool.false_or] at hall
                                                        obtain ⟨hltP, himpO⟩ := hall
                                                        obtain ⟨huO, hnO⟩ := hogbProps hbo
                                                        refine ⟨obp, ogb, rfl, ?_, ?_⟩
                                                        · rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(0, k₀)]) huO hnO (Or.inl rfl)]
                                                          exact evalInt_guardImplies himpO haG
                                                        · exact progPosLt_outer_same_p rfl rfl hltP
                                                  · intro _
                                                    refine ⟨p', rfl, rfl, ?_, ?_⟩
                                                    · intro hbI; rw [hbI] at hbefI
                                                      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbefI
                                                      exact hbefI
                                                    · intro iIdx hany
                                                      obtain ⟨⟨ii', imp'⟩, hmem, hok⟩ := List.any_eq_true.mp hany
                                                      simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                      obtain ⟨rfl, rfl⟩ := hok
                                                      have hall := List.all_eq_true.mp hcp0 _ hmem; dsimp only at hall
                                                      cases hbi : bSkel1[ii']? with
                                                      | none => rw [hbi] at hall; cases hall
                                                      | some itI =>
                                                        cases itI with
                                                        | loop _ _ _ _ _ _ => rw [hbi] at hall; cases hall
                                                        | bar ibp igb =>
                                                          rw [hbi] at hall; simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or] at hall
                                                          obtain ⟨⟨himpBodyT, himpI⟩, hcpOk⟩ := hall
                                                          obtain ⟨huI, hnI⟩ := higbProps hbi
                                                          have hgb : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ cfg.gBody = some 1 := by
                                                            rw [himpBodyT] at himpB; simp only [Bool.not_true, Bool.false_or] at himpB
                                                            rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(0, k₀)]) huniBody hno1Body (Or.inl rfl)]
                                                            exact evalInt_guardImplies himpB haG
                                                          obtain ⟨zb, hzb, _⟩ := hInnerBase L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid k₀ hgb
                                                          have h0lt : 0 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat :=
                                                            tripsPos_of_matchInnerTripsBase hmb0 hzb
                                                          refine ⟨ibp, igb, rfl, h0lt, ?_, hcpOk⟩
                                                          rw [← evalInt_noIter1_access_to_inner (t := t) (p := p) (it := [(0, k₀)]) huI hnI (Or.inl rfl)]
                                                          exact evalInt_guardImplies himpI haG
                                    | true =>
                                      simp only [hdIs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
                                      cases hsp : a.syncPath with
                                      | nil => rw [hsp] at hbr; cases hbr
                                      | cons lp0' r1 =>
                                        cases r1 with
                                        | nil => rw [hsp] at hbr; cases hbr
                                        | cons lp1' r2 =>
                                          cases r2 with
                                          | nil => rw [hsp] at hbr; cases hbr
                                          | cons p' r3 =>
                                            cases r3 with
                                            | cons _ _ => rw [hsp] at hbr; cases hbr
                                            | nil =>
                                              cases hitA : a.iters with
                                              | nil => rw [hsp, hitA] at hbr; cases hbr
                                              | cons ip1 ir1 =>
                                                rcases ip1 with ⟨d1', tr1'⟩
                                                cases d1' with
                                                | zero => rw [hsp, hitA] at hbr; cases hbr
                                                | succ d1'' =>
                                                  cases d1'' with
                                                  | succ _ => rw [hsp, hitA] at hbr; cases hbr
                                                  | zero =>
                                                    cases ir1 with
                                                    | nil => rw [hsp, hitA] at hbr; cases hbr
                                                    | cons ip0 ir0 =>
                                                      rcases ip0 with ⟨d0', tr0'⟩
                                                      cases d0' with
                                                      | succ _ => rw [hsp, hitA] at hbr; cases hbr
                                                      | zero =>
                                                        cases ir0 with
                                                        | cons _ _ => rw [hsp, hitA] at hbr; cases hbr
                                                        | nil =>
                                                          rw [hsp, hitA] at hbr
                                                          simp only [Bool.and_eq_true, beq_iff_eq] at hbr
                                                          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlp0E, hlp1E⟩, htr0E⟩, htr1E⟩, hnl1⟩, haLead⟩, hbefO⟩, haftO⟩, _⟩, _⟩, _⟩, hbefI⟩, hcp1⟩, haftI⟩ := hbr
                                                          rcases hlp0E with rfl; rcases hlp1E with rfl
                                                          have htr0Eq := (symTermEq_iff _ _).mp htr0E; rw [htr0Eq] at hitA
                                                          have htr1Eq := (symTermEq_iff _ _).mp htr1E; rw [htr1Eq] at hitA
                                                          have hv := hocc.2.2.1; rw [hitA] at hv
                                                          obtain ⟨k₀, k₁, rfl, hk0', hk1'⟩ := validIters_pair10 hv
                                                          have hk0 : k₀ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr0_0).getD (0 : ℤ)).toNat := by
                                                            rwa [evalInt_noIter_iter_to_0 huniTr0 hnoTr0] at hk0'
                                                          have hk1 : k₁ < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat := by
                                                            rwa [evalInt_noIter_iter_to_0 huniTr1 hnoTr1] at hk1'
                                                          refine ⟨leadBp, k₀, hlead, hk0, ?_, ?_, ?_, Or.inr ⟨k₁, rfl⟩, (by simp [List.lookup]), ⟨lp1, [p'], rfl⟩, ?_, ?_, ?_, (fun h => by cases h), ?_⟩
                                                          · intro h1; rw [h1] at himp0; simp only [Bool.not_true, Bool.false_or] at himp0
                                                            rw [← evalInt_noIter_access_to_0 (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huniLg0 hnoLg0]
                                                            exact evalInt_guardImplies himp0 haG
                                                          · intro h1; rw [h1] at himp1; simp only [Bool.not_true, Bool.false_or] at himp1
                                                            cases hfb : cfg.impLg1FromBody with
                                                            | false =>
                                                              rw [hfb] at himp1; simp only [Bool.false_eq_true, ↓reduceIte] at himp1
                                                              rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huniLg1 hno1Lg1 (Or.inr ⟨k₁, rfl⟩)]
                                                              exact evalInt_guardImplies himp1 haG
                                                            | true =>
                                                              rw [hfb] at himp1; simp only [↓reduceIte] at himp1
                                                              rw [himp1] at himpB; simp only [Bool.not_true, Bool.false_or] at himpB
                                                              have hgb : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ cfg.gBody = some 1 := by
                                                                rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huniBody hno1Body (Or.inr ⟨k₁, rfl⟩)]
                                                                exact evalInt_guardImplies himpB haG
                                                              have hlg1E : lg1_0 = cfg.lg1 := by
                                                                rcases hlg1CfgEq with hfl | heq
                                                                · rw [hfb] at hfl; cases hfl
                                                                · exact heq
                                                              rw [hlg1E]
                                                              exact hInnerGuard hfb L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid k₀ hgb
                                                          · intro h1; rw [h1] at himpB; simp only [Bool.not_true, Bool.false_or] at himpB
                                                            rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huniBody hno1Body (Or.inr ⟨k₁, rfl⟩)]
                                                            exact evalInt_guardImplies himpB haG
                                                          · intro h1; rw [h1] at haLead; simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at haLead
                                                            exact progPosLt_outer_same_p rfl (by simp [List.lookup]) haLead
                                                          · intro oIdx hany
                                                            obtain ⟨⟨o', imp'⟩, hmem, hok⟩ := List.any_eq_true.mp hany
                                                            simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                            obtain ⟨rfl, rfl⟩ := hok
                                                            have hall := List.all_eq_true.mp hbefO _ hmem; dsimp only at hall
                                                            cases hbo : bSkel0[o']? with
                                                            | none => rw [hbo] at hall; cases hall
                                                            | some itO =>
                                                              cases itO with
                                                              | loop _ _ _ _ _ _ => rw [hbo] at hall; cases hall
                                                              | bar obp ogb =>
                                                                rw [hbo] at hall; simp only [Bool.and_eq_true, Bool.not_eq_true',
                                                                  decide_eq_true_eq, Bool.not_true, Bool.false_or] at hall
                                                                obtain ⟨⟨heF, hltP⟩, himpO⟩ := hall
                                                                obtain ⟨huO, hnO⟩ := hogbProps hbo
                                                                refine ⟨obp, ogb, rfl, ?_, ?_⟩
                                                                · rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huO hnO (Or.inr ⟨k₁, rfl⟩)]
                                                                  exact evalInt_guardImplies himpO haG
                                                                · exact Or.inl ⟨heF, Or.inl (progPosLt_outer_same_p (by simp [List.lookup]) rfl hltP)⟩
                                                          · intro oIdx hany
                                                            obtain ⟨⟨o', imp'⟩, hmem, hok⟩ := List.any_eq_true.mp hany
                                                            simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                            obtain ⟨rfl, rfl⟩ := hok
                                                            have hall := List.all_eq_true.mp haftO _ hmem; dsimp only at hall
                                                            cases hbo : bSkel0[o']? with
                                                            | none => rw [hbo] at hall; cases hall
                                                            | some itO =>
                                                              cases itO with
                                                              | loop _ _ _ _ _ _ => rw [hbo] at hall; cases hall
                                                              | bar obp ogb =>
                                                                rw [hbo] at hall; simp only [Bool.and_eq_true,
                                                                  decide_eq_true_eq, Bool.not_true, Bool.false_or] at hall
                                                                obtain ⟨hltP, himpO⟩ := hall
                                                                obtain ⟨huO, hnO⟩ := hogbProps hbo
                                                                refine ⟨obp, ogb, rfl, ?_, ?_⟩
                                                                · rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huO hnO (Or.inr ⟨k₁, rfl⟩)]
                                                                  exact evalInt_guardImplies himpO haG
                                                                · exact progPosLt_outer_same_p rfl (by simp [List.lookup]) hltP
                                                          · intro _
                                                            refine ⟨p', k₁, rfl, rfl, hk1, ?_, ?_, ?_, ?_⟩
                                                            · intro hnlT; rw [hnlT] at hnl1; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hnl1
                                                              obtain ⟨himpBReq, hnlChk⟩ := hnl1
                                                              have hk1t : k₁ < ((evalInt (cutThreadEnv cuts L cid t) M₀ tr1_0).getD (0 : ℤ)).toNat := by
                                                                rw [← iterListEnv_nil (cutThreadEnv cuts L cid t), evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniTr1, iterListEnv_nil]; exact hk1
                                                              have hnnBase : cfg.allowNotEq0 = true → ∀ z : ℤ, base0.evalVal (cutThreadEnv cuts L cid t) M₀ = some (.int z) → 0 ≤ toSigned .w32 z := by
                                                                intro hallow z hzt
                                                                rw [hallow] at himpBReq; simp only [Bool.not_true, Bool.false_or] at himpBReq
                                                                rw [himpBReq] at himpB; simp only [Bool.not_true, Bool.false_or] at himpB
                                                                have hgb : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀)]) M₀ cfg.gBody = some 1 := by
                                                                  rw [← evalInt_noIter1_to_outer (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huniBody hno1Body (Or.inr ⟨k₁, rfl⟩)]
                                                                  exact evalInt_guardImplies himpB haG
                                                                obtain ⟨z0, hz0, hnn0⟩ := hInnerBase L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid k₀ hgb
                                                                have heq := evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniBase
                                                                rw [iterListEnv_nil, iterListEnv_nil] at heq
                                                                unfold evalInt at heq; rw [hzt, hz0] at heq
                                                                have hzEq : z = z0 := Option.some.inj heq
                                                                subst hzEq; exact hnn0 hallow
                                                              obtain ⟨hk1s, zb, hzb, hzb0, hzb4, hzbPos⟩ :=
                                                                iter1SuccLt_and_basePos_of_checkInnerNotLastIter haG hmb0 hnlChk hnnBase hk1t
                                                              have hk1s0 : k₁ + 1 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat := by
                                                                rw [← iterListEnv_nil (cutThreadEnv cuts L cid 0), ← evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniTr1, iterListEnv_nil]; exact hk1s
                                                              have hzb0' : base0.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int zb) := by
                                                                have heq := evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniBase
                                                                rw [iterListEnv_nil, iterListEnv_nil] at heq
                                                                unfold evalInt at heq
                                                                rw [hzb] at heq
                                                                cases hv0 : base0.evalVal (cutThreadEnv cuts L cid 0) M₀ with
                                                                | none => rw [hv0] at heq; cases heq
                                                                | some v0 =>
                                                                  rw [hv0] at heq; cases v0 with
                                                                  | int z0 => simp only [Option.some.injEq] at heq; subst heq; rfl
                                                                  | _ => simp at heq
                                                              have hzbLt : zb < 2147483648 := by
                                                                unfold toSigned at hzbPos; simp only [Width.bits] at hzbPos; split_ifs at hzbPos <;> omega
                                                              exact ⟨hk1s0, zb, hzb0', hzb0, hzbLt⟩
                                                            · intro iIdx hany
                                                              obtain ⟨⟨ii', imp'⟩, hmem, hok⟩ := List.any_eq_true.mp hany
                                                              simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                              obtain ⟨rfl, rfl⟩ := hok
                                                              have hall := List.all_eq_true.mp hbefI _ hmem; dsimp only at hall
                                                              cases hbi : bSkel1[ii']? with
                                                              | none => rw [hbi] at hall; cases hall
                                                              | some itI =>
                                                                cases itI with
                                                                | loop _ _ _ _ _ _ => rw [hbi] at hall; cases hall
                                                                | bar ibp igb =>
                                                                  rw [hbi] at hall; simp only [Bool.and_eq_true, Bool.not_eq_true',
                                                                    decide_eq_true_eq, Bool.not_true, Bool.false_or] at hall
                                                                  obtain ⟨⟨heF, hleP⟩, himpI⟩ := hall
                                                                  obtain ⟨huI, hnI⟩ := higbProps hbi
                                                                  refine ⟨ibp, igb, rfl, heF, hleP, ?_⟩
                                                                  rw [← evalInt_noIter1_access_to_inner (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huI hnI (Or.inr ⟨k₁, rfl⟩)]
                                                                  exact evalInt_guardImplies himpI haG
                                                            · intro iIdx hany
                                                              obtain ⟨⟨ii', imp'⟩, hmem, hok⟩ := List.any_eq_true.mp hany
                                                              simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                              obtain ⟨rfl, rfl⟩ := hok
                                                              have hall := List.all_eq_true.mp hcp1 _ hmem; dsimp only at hall
                                                              cases hbi : bSkel1[ii']? with
                                                              | none => rw [hbi] at hall; cases hall
                                                              | some itI =>
                                                                cases itI with
                                                                | loop _ _ _ _ _ _ => rw [hbi] at hall; cases hall
                                                                | bar ibp igb =>
                                                                  rw [hbi] at hall; simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or] at hall
                                                                  obtain ⟨himpI, hcpOk⟩ := hall
                                                                  obtain ⟨huI, hnI⟩ := higbProps hbi
                                                                  refine ⟨ibp, igb, rfl, ?_, hcpOk⟩
                                                                  rw [← evalInt_noIter1_access_to_inner (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huI hnI (Or.inr ⟨k₁, rfl⟩)]
                                                                  exact evalInt_guardImplies himpI haG
                                                            · intro iIdx hany
                                                              obtain ⟨⟨ii', imp'⟩, hmem, hok⟩ := List.any_eq_true.mp hany
                                                              simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                              obtain ⟨rfl, rfl⟩ := hok
                                                              have hall := List.all_eq_true.mp haftI _ hmem; dsimp only at hall
                                                              cases hbi : bSkel1[ii']? with
                                                              | none => rw [hbi] at hall; cases hall
                                                              | some itI =>
                                                                cases itI with
                                                                | loop _ _ _ _ _ _ => rw [hbi] at hall; cases hall
                                                                | bar ibp igb =>
                                                                  rw [hbi] at hall; simp only [Bool.and_eq_true,
                                                                    decide_eq_true_eq, Bool.not_true, Bool.false_or] at hall
                                                                  obtain ⟨hltP, himpI⟩ := hall
                                                                  obtain ⟨huI, hnI⟩ := higbProps hbi
                                                                  refine ⟨ibp, igb, rfl, hltP, ?_⟩
                                                                  rw [← evalInt_noIter1_access_to_inner (t := t) (p := p) (it := [(1, k₁), (0, k₀)]) huI hnI (Or.inr ⟨k₁, rfl⟩)]
                                                                  exact evalInt_guardImplies himpI haG
                                  -- Unpack both accesses
                                  obtain ⟨leadBp₁, k₀₁, hlead₁, hk₀₁, himpLg0₁, himpLg1₁, himpB₁, hitShape₁, hl0₁, hspShape₁, haLead₁, hbefO₁, haftO₁, houtS₁, hinnS₁⟩ :=
                                    unpackAcc hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hnd₁ hocc₁
                                  obtain ⟨leadBp₂, k₀₂, hlead₂, hk₀₂, himpLg0₂, himpLg1₂, himpB₂, hitShape₂, hl0₂, hspShape₂, haLead₂, hbefO₂, haftO₂, houtS₂, hinnS₂⟩ :=
                                    unpackAcc hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hnd₂ hocc₂
                                  have hlg0 : evalInt (cutThreadEnv cuts L cid 0) M₀ lg0_0 = some 1 := by
                                    rcases Bool.or_eq_true_iff.mp hlg0Or with h1 | h2
                                    · exact himpLg0₁ h1
                                    · exact himpLg0₂ h2
                                  -- Helper to discharge `k₀a < k₀b` via `OuterCrossRule`
                                  have dischargeOuterCross :
                                      ∀ {xa xb : SharedAccessSummary} {da db : NestedAccData}
                                        {ta pa tb pb k₀a k₀b : Nat} {ita itb : List (Nat × Nat)}
                                        {grpa grpb : SyncGroupSummary} {ska skb bSkel0a bSkel0b bSkel1a bSkel1b : List NestedSkelItem}
                                        {body0a body0b body1a body1b : List SyncItemSummary} {lp0a lp0b lp1a lp1b f0a f0b f1a f1b : Nat}
                                        {ocr : OuterCrossRule},
                                        ta < S.sync.ntid → tb < S.sync.ntid →
                                        S.sync.groups.find? (fun g => g.threads.contains ta) = some grpa →
                                        S.sync.groups.find? (fun g => g.threads.contains tb) = some grpb →
                                        extractNestedSkel S.sync.ntid grpa.items = some ska →
                                        extractNestedSkel S.sync.ntid grpb.items = some skb →
                                        nestedSkelEq ska sk0 = true → nestedSkelEq skb sk0 = true →
                                        ska[cfg.outerIdx]? = some (.loop 0 lp0a lg0_0 tr0_0 bSkel0a body0a) →
                                        skb[cfg.outerIdx]? = some (.loop 0 lp0b lg0_0 tr0_0 bSkel0b body0b) →
                                        nestedSkelEqGo f0a bSkel0a bSkel0_0 = true → nestedSkelEqGo f0b bSkel0b bSkel0_0 = true →
                                        bSkel0a[cfg.innerSubIdx]? = some (.loop 1 lp1a lg1_0 tr1_0 bSkel1a body1a) →
                                        bSkel0b[cfg.innerSubIdx]? = some (.loop 1 lp1b lg1_0 tr1_0 bSkel1b body1b) →
                                        nestedSkelEqGo f1a bSkel1a bSkel1_0 = true → nestedSkelEqGo f1b bSkel1b bSkel1_0 = true →
                                        checkNestedAccData cfg ska xa da = true → checkNestedAccData cfg skb xb db = true →
                                        S.ActiveSharedOcc L cid M₀ cuts xa ta pa ita →
                                        S.ActiveSharedOcc L cid M₀ cuts xb tb pb itb →
                                        ita.lookup 0 = some k₀a → itb.lookup 0 = some k₀b →
                                        k₀a < k₀b →
                                        (xa.async || !xb.async) = true →
                                        checkOuterCrossOne cfg xa xb da db ocr = true →
                                        S.SyncBefore L cid M₀ cuts xa ta ita xb tb itb := by
                                    intro xa xb da db ta pa tb pb k₀a k₀b ita itb grpa grpb ska skb bSkel0a bSkel0b bSkel1a bSkel1b
                                      body0a body0b body1a body1b lp0a lp0b lp1a lp1b f0a f0b f1a f1b ocr
                                      hta htb hfa hfb hska hskb hskeqa hskeqb houta houtb hb0a hb0b hinna hinnb hb1a hb1b hnda hndb hocca hoccb
                                      hla hlb hlt0 hproxyab hocr
                                    obtain ⟨leadBpa, k₀a', hleada, hk₀a', _, himpLg1a, _, _, hla', hspSa, _, hbefOa, _, houtSa, hinnSa⟩ :=
                                      unpackAcc houta hb0a hinna hb1a hnda hocca
                                    obtain ⟨leadBpb, k₀b', hleadb, hk₀b', _, himpLg1b, himpBb, _, hlb', _, haLeadb, _, haftOb, _, hinnSb⟩ :=
                                      unpackAcc houtb hb0b hinnb hb1b hndb hoccb
                                    have hkaE : k₀a' = k₀a := Option.some.inj (hla'.symm.trans hla); subst hkaE
                                    have hkbE : k₀b' = k₀b := Option.some.inj (hlb'.symm.trans hlb); subst hkbE
                                    have hleadGuard : db.impBody = true → evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀b')]) M₀ gLead0 = some 1 := by
                                      intro hbT
                                      rcases hOL with hle1 | hgb2l
                                      · omega
                                      · exact hgb2l k₀b' (himpBb hbT)
                                    obtain ⟨pxa, rxa, hspa⟩ := hspSa
                                    cases ocr with
                                    | viaOuterToLead oIdx =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true] at hocr
                                      obtain ⟨⟨haLb, hbTb⟩, hbef⟩ := hocr
                                      obtain ⟨obpa, ogba, hba, hogba, hposOrCp⟩ := hbefOa oIdx hbef
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ := mkOuterBar htb hfb hskb hskeqb houtb hb0b hleadb hlg0 hk₀b' (hleadGuard hbTb)
                                      rcases hposOrCp with ⟨heaF, hposa⟩ | ⟨pa', hspaE, hitaE, hcpOk⟩
                                      · obtain ⟨xsa, idxa, hctaa, hca, _⟩ := mkOuterBar hta hfa hska hskeqa houta hb0a hba hlg0 hk₀a' hogba
                                        exact DrfSummary.syncBefore_of_tagged_one_hop hctaa hca rfl
                                          ⟨rfl, by simp [heaF]; exact hposa⟩
                                          hctab hwb (Or.inr rfl) ⟨rfl, rfl, haLeadb haLb⟩
                                          (by exact_mod_cast hR_out_le_out_lt k₀a' k₀b' oIdx cfg.leadBarIdx hlt0) hE
                                          (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                          (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                      · subst hitaE
                                        obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, heaT, hleWB, htidC, hc1, ht1, hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                          mkCp0OuterMid hta hfa hska hskeqa houta hb0a hba hspaE hocca hcpOk hlg0 hk₀a' hogba
                                        exact DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                          ⟨ht1, by simp [heaT, hcT, hp1, hit1]⟩
                                          hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                          hctab hwb (Or.inr rfl) ⟨rfl, rfl, haLeadb haLb⟩
                                          (le_refl _) (by exact_mod_cast hR_out_le_out_lt k₀a' k₀b' oIdx cfg.leadBarIdx hlt0) hE
                                          (Or.inl rfl)
                                          (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                          (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaLeadOnly =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true, Bool.not_eq_true'] at hocr
                                      obtain ⟨⟨heaF, haLb⟩, hbTb⟩ := hocr
                                      have hlgd := hleadGuard hbTb
                                      obtain ⟨xsa, idxa, hctaa, hca, _⟩ := mkOuterBar hta hfa hska hskeqa houta hb0a hleada hlg0 hk₀b' hlgd
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ := mkOuterBar htb hfb hskb hskeqb houtb hb0b hleadb hlg0 hk₀b' hlgd
                                      exact DrfSummary.syncBefore_of_tagged_one_hop hctaa hca rfl
                                        ⟨rfl, by simp [heaF, hspa]; exact progPosLe_outer_lt hla rfl hlt0⟩
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, haLeadb haLb⟩
                                        (le_refl _) hE (Or.inl rfl)
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaOuterBar oIdx =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true, Bool.not_eq_true'] at hocr
                                      obtain ⟨heaF, haft⟩ := hocr
                                      obtain ⟨obpb, ogbb, hbb, hogbb, hposb⟩ := haftOb oIdx haft
                                      obtain ⟨obp0, hb0⟩ := nestedSkelEqGo_getElem_bar hb0b hbb
                                      obtain ⟨obpa, hba⟩ := nestedSkelEqGo_getElem_bar_rev hb0a hb0
                                      obtain ⟨xsa, idxa, hctaa, hca, _⟩ := mkOuterBar hta hfa hska hskeqa houta hb0a hba hlg0 hk₀b' hogbb
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ := mkOuterBar htb hfb hskb hskeqb houtb hb0b hbb hlg0 hk₀b' hogbb
                                      exact DrfSummary.syncBefore_of_tagged_one_hop hctaa hca rfl
                                        ⟨rfl, by simp [heaF, hspa]; exact progPosLe_outer_lt hla rfl hlt0⟩
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, hposb⟩
                                        (le_refl _) hE (Or.inl rfl)
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaInnerBar iIdx =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true, Bool.not_eq_true'] at hocr
                                      obtain ⟨⟨⟨heaF, hisIb⟩, himp1b⟩, haft⟩ := hocr
                                      obtain ⟨pb', k₁b, hspb, hitbE, hk₁b, _, _, _, haftIb⟩ := hinnSb hisIb
                                      obtain ⟨ibpb, igbb, hbb, hltPb, higbb⟩ := haftIb iIdx haft
                                      obtain ⟨ibp0, hb0⟩ := nestedSkelEqGo_getElem_bar hb1b hbb
                                      obtain ⟨ibpa, hba⟩ := nestedSkelEqGo_getElem_bar_rev hb1a hb0
                                      have hlg1b := himpLg1b himp1b
                                      obtain ⟨xsa, idxa, hctaa, hca, _⟩ :=
                                        mkInnerBar hta hfa hska hskeqa houta hb0a hinna hb1a hba hlg0 hk₀b' hlg1b hk₁b higbb
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ :=
                                        mkInnerBar htb hfb hskb hskeqb houtb hb0b hinnb hb1b hbb hlg0 hk₀b' hlg1b hk₁b higbb
                                      exact DrfSummary.syncBefore_of_tagged_one_hop hctaa hca rfl
                                        ⟨rfl, by simp [heaF, hspa]; exact progPosLe_outer_lt hla rfl hlt0⟩
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, by rw [hspb, hitbE]; exact progPosLt_inner_same_p hltPb⟩
                                        (le_refl _) hE (Or.inl rfl)
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaCp0ToLead iIdx =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true, Bool.not_eq_true'] at hocr
                                      obtain ⟨⟨⟨⟨hnotIa, himp1a⟩, haLb⟩, hbTb⟩, hcp0⟩ := hocr
                                      obtain ⟨pa', hspaE, hitaE, _, hcp0a⟩ := houtSa hnotIa
                                      obtain ⟨ibpa, igba, hba, h0lt, higba, hcpOk⟩ := hcp0a iIdx hcp0
                                      have hlg1a := himpLg1a himp1a
                                      subst hitaE
                                      obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, heaT, hleWB, htidC, hc1, ht1, hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                        mkCp0Mid hta hfa hska hskeqa houta hb0a hinna hb1a hba hspaE hocca hcpOk hlg0 hk₀a' hlg1a h0lt higba
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ := mkOuterBar htb hfb hskb hskeqb houtb hb0b hleadb hlg0 hk₀b' (hleadGuard hbTb)
                                      exact DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                        ⟨ht1, by simp [heaT, hcT, hp1, hit1]⟩
                                        hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, haLeadb haLb⟩
                                        (le_refl _) (by exact_mod_cast hR_in_le_out_lt k₀a' 0 iIdx k₀b' cfg.leadBarIdx hlt0 hlg1a h0lt) hE
                                        (Or.inl rfl)
                                        (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaCp0ToOuter iIdx oIdx =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true, Bool.not_eq_true'] at hocr
                                      obtain ⟨⟨⟨hnotIa, himp1a⟩, hcp0⟩, haft⟩ := hocr
                                      obtain ⟨pa', hspaE, hitaE, _, hcp0a⟩ := houtSa hnotIa
                                      obtain ⟨ibpa, igba, hba, h0lt, higba, hcpOk⟩ := hcp0a iIdx hcp0
                                      obtain ⟨obpb, ogbb, hbb, hogbb, hposb⟩ := haftOb oIdx haft
                                      have hlg1a := himpLg1a himp1a
                                      subst hitaE
                                      obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, heaT, hleWB, htidC, hc1, ht1, hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                        mkCp0Mid hta hfa hska hskeqa houta hb0a hinna hb1a hba hspaE hocca hcpOk hlg0 hk₀a' hlg1a h0lt higba
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ := mkOuterBar htb hfb hskb hskeqb houtb hb0b hbb hlg0 hk₀b' hogbb
                                      exact DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                        ⟨ht1, by simp [heaT, hcT, hp1, hit1]⟩
                                        hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, hposb⟩
                                        (le_refl _) (by exact_mod_cast hR_in_le_out_lt k₀a' 0 iIdx k₀b' oIdx hlt0 hlg1a h0lt) hE
                                        (Or.inl rfl)
                                        (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaCp0ToInner iIdx₁ iIdx₂ =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true, Bool.not_eq_true'] at hocr
                                      obtain ⟨⟨⟨⟨⟨hnotIa, himp1a⟩, hisIb⟩, himp1b⟩, hcp0⟩, haft⟩ := hocr
                                      obtain ⟨pa', hspaE, hitaE, _, hcp0a⟩ := houtSa hnotIa
                                      obtain ⟨ibpa, igba, hba, h0lt, higba, hcpOk⟩ := hcp0a iIdx₁ hcp0
                                      obtain ⟨pb', k₁b, hspb, hitbE, hk₁b, _, _, _, haftIb⟩ := hinnSb hisIb
                                      obtain ⟨ibpb, igbb, hbb, hltPb, higbb⟩ := haftIb iIdx₂ haft
                                      have hlg1a := himpLg1a himp1a
                                      have hlg1b := himpLg1b himp1b
                                      subst hitaE
                                      obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, heaT, hleWB, htidC, hc1, ht1, hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                        mkCp0Mid hta hfa hska hskeqa houta hb0a hinna hb1a hba hspaE hocca hcpOk hlg0 hk₀a' hlg1a h0lt higba
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ :=
                                        mkInnerBar htb hfb hskb hskeqb houtb hb0b hinnb hb1b hbb hlg0 hk₀b' hlg1b hk₁b higbb
                                      have hleR : R_in k₀a' 0 iIdx₁ ≤ R_in k₀b' k₁b iIdx₂ := by
                                        have h1 := hR_in_le_out_lt k₀a' 0 iIdx₁ k₀b' cfg.innerSubIdx hlt0 hlg1a h0lt
                                        have h2 : R_out k₀b' cfg.innerSubIdx ≤ R_in k₀b' k₁b iIdx₂ := by
                                          dsimp only [R_in, R_out]; omega
                                        exact le_trans h1 h2
                                      exact DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                        ⟨ht1, by simp [heaT, hcT, hp1, hit1]⟩
                                        hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, by rw [hspb, hitbE]; exact progPosLt_inner_same_p hltPb⟩
                                        (le_refl _) (by exact_mod_cast hleR) hE
                                        (Or.inl rfl)
                                        (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaCp1ToLead iIdx =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true] at hocr
                                      obtain ⟨⟨⟨⟨⟨hisIa, himp1a⟩, hnl1a⟩, haLb⟩, hbTb⟩, hcp1⟩ := hocr
                                      obtain ⟨pa', k₁a, hspaE, hitaE, _, hnlFn, _, hcp1a, _⟩ := hinnSa hisIa
                                      obtain ⟨hk₁as, _⟩ := hnlFn hnl1a
                                      obtain ⟨ibpa, igba, hba, higba, hcpOk⟩ := hcp1a iIdx hcp1
                                      have hlg1a := himpLg1a himp1a
                                      subst hitaE
                                      obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, heaT, hleWB, htidC, hc1, ht1, hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                        mkCp1Mid hta hfa hska hskeqa houta hb0a hinna hb1a hba hspaE hocca hcpOk hlg0 hk₀a' hlg1a hk₁as higba
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ := mkOuterBar htb hfb hskb hskeqb houtb hb0b hleadb hlg0 hk₀b' (hleadGuard hbTb)
                                      exact DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                        ⟨ht1, by simp [heaT, hcT, hp1, hit1]⟩
                                        hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, haLeadb haLb⟩
                                        (le_refl _) (by exact_mod_cast hR_in_le_out_lt k₀a' (k₁a + 1) iIdx k₀b' cfg.leadBarIdx hlt0 hlg1a hk₁as) hE
                                        (Or.inl rfl)
                                        (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaCp1ToOuter iIdx oIdx =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true] at hocr
                                      obtain ⟨⟨⟨⟨hisIa, himp1a⟩, hnl1a⟩, hcp1⟩, haft⟩ := hocr
                                      obtain ⟨pa', k₁a, hspaE, hitaE, _, hnlFn, _, hcp1a, _⟩ := hinnSa hisIa
                                      obtain ⟨hk₁as, _⟩ := hnlFn hnl1a
                                      obtain ⟨ibpa, igba, hba, higba, hcpOk⟩ := hcp1a iIdx hcp1
                                      obtain ⟨obpb, ogbb, hbb, hogbb, hposb⟩ := haftOb oIdx haft
                                      have hlg1a := himpLg1a himp1a
                                      subst hitaE
                                      obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, heaT, hleWB, htidC, hc1, ht1, hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                        mkCp1Mid hta hfa hska hskeqa houta hb0a hinna hb1a hba hspaE hocca hcpOk hlg0 hk₀a' hlg1a hk₁as higba
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ := mkOuterBar htb hfb hskb hskeqb houtb hb0b hbb hlg0 hk₀b' hogbb
                                      exact DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                        ⟨ht1, by simp [heaT, hcT, hp1, hit1]⟩
                                        hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, hposb⟩
                                        (le_refl _) (by exact_mod_cast hR_in_le_out_lt k₀a' (k₁a + 1) iIdx k₀b' oIdx hlt0 hlg1a hk₁as) hE
                                        (Or.inl rfl)
                                        (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                    | viaCp1ToInner iIdx₁ iIdx₂ =>
                                      simp only [checkOuterCrossOne, Bool.and_eq_true] at hocr
                                      obtain ⟨⟨⟨⟨⟨⟨hisIa, himp1a⟩, hnl1a⟩, hisIb⟩, himp1b⟩, hcp1⟩, haft⟩ := hocr
                                      obtain ⟨pa', k₁a, hspaE, hitaE, _, hnlFn, _, hcp1a, _⟩ := hinnSa hisIa
                                      obtain ⟨hk₁as, _⟩ := hnlFn hnl1a
                                      obtain ⟨ibpa, igba, hba, higba, hcpOk⟩ := hcp1a iIdx₁ hcp1
                                      obtain ⟨pb', k₁b, hspb, hitbE, hk₁b, _, _, _, haftIb⟩ := hinnSb hisIb
                                      obtain ⟨ibpb, igbb, hbb, hltPb, higbb⟩ := haftIb iIdx₂ haft
                                      have hlg1a := himpLg1a himp1a
                                      have hlg1b := himpLg1b himp1b
                                      subst hitaE
                                      obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, heaT, hleWB, htidC, hc1, ht1, hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                        mkCp1Mid hta hfa hska hskeqa houta hb0a hinna hb1a hba hspaE hocca hcpOk hlg0 hk₀a' hlg1a hk₁as higba
                                      obtain ⟨xsb, idxb, hctab, _, hwb⟩ :=
                                        mkInnerBar htb hfb hskb hskeqb houtb hb0b hinnb hb1b hbb hlg0 hk₀b' hlg1b hk₁b higbb
                                      have hleR : R_in k₀a' (k₁a + 1) iIdx₁ ≤ R_in k₀b' k₁b iIdx₂ := by
                                        have h1 := hR_in_le_out_lt k₀a' (k₁a + 1) iIdx₁ k₀b' cfg.innerSubIdx hlt0 hlg1a hk₁as
                                        have h2 : R_out k₀b' cfg.innerSubIdx ≤ R_in k₀b' k₁b iIdx₂ := by
                                          dsimp only [R_in, R_out]; omega
                                        exact le_trans h1 h2
                                      exact DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                        ⟨ht1, by simp [heaT, hcT, hp1, hit1]⟩
                                        hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                        hctab hwb (Or.inr rfl) ⟨rfl, rfl, by rw [hspb, hitbE]; exact progPosLt_inner_same_p hltPb⟩
                                        (le_refl _) (by exact_mod_cast hleR) hE
                                        (Or.inl rfl)
                                        (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                        (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                  -- Trichotomy on `k₀₁` vs `k₀₂`
                                  rcases Nat.lt_trichotomy k₀₁ k₀₂ with hlt0 | rfl | hgt0
                                  · exact Or.inl (Or.inl (dischargeOuterCross ht₁ ht₂ hfind₁ hfind₂ hsk₁ hsk₂ hskEq₁ hskEq₂
                                      hout₁ hout₂ hb0Eq₁ hb0Eq₂ hinn₁ hinn₂ hb1Eq₁ hb1Eq₂ hnd₁ hnd₂ hocc₁ hocc₂ hl0₁ hl0₂ hlt0 hproxy12 hfwd))
                                  · -- Same outer iteration `k₀₁ = k₀₂`!
                                    cases same with
                                    | outerBar dir oIdx =>
                                      cases dir
                                      · simp only [Bool.and_eq_true] at hsameOut
                                        obtain ⟨obp2, ogb2, hb2, hogb2, hposOrCp2⟩ := hbefO₂ oIdx hsameOut.1
                                        obtain ⟨obp1, ogb1, hb1, hogb1, hpos1⟩ := haftO₁ oIdx hsameOut.2
                                        obtain ⟨xs1, idx1, hcta1, _, hw1⟩ := mkOuterBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hb1 hlg0 hk₀₁ hogb1
                                        rcases hposOrCp2 with ⟨he2F, hpos2⟩ | ⟨p2', hsp2, hit2E, hcpOk⟩
                                        · obtain ⟨xs2, idx2, hcta2, hc2, _⟩ := mkOuterBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hb2 hlg0 hk₀₁ hogb2
                                          exact Or.inl (Or.inr (DrfSummary.syncBefore_of_tagged_one_hop hcta2 hc2 rfl
                                            ⟨rfl, by simp [he2F]; exact hpos2⟩ hcta1 hw1 (Or.inr rfl) ⟨rfl, rfl, hpos1⟩
                                            (le_refl _) hE (Or.inl rfl)
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy21)))
                                        · subst hit2E
                                          obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, he2T, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                            mkCp0OuterMid ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hb2 hsp2 hocc₂ hcpOk hlg0 hk₀₁ hogb2
                                          exact Or.inl (Or.inr (DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                            ⟨ht1', by simp [he2T, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                            hcta1 hw1 (Or.inr rfl) ⟨rfl, rfl, hpos1⟩ (le_refl _) (le_refl _) hE (Or.inl rfl) (Or.inl rfl)
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy21)))
                                      · simp only [Bool.and_eq_true] at hsameOut
                                        obtain ⟨obp1, ogb1, hb1, hogb1, hposOrCp1⟩ := hbefO₁ oIdx hsameOut.1
                                        obtain ⟨obp2, ogb2, hb2, hogb2, hpos2⟩ := haftO₂ oIdx hsameOut.2
                                        obtain ⟨xs2, idx2, hcta2, _, hw2⟩ := mkOuterBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hb2 hlg0 hk₀₁ hogb2
                                        rcases hposOrCp1 with ⟨he1F, hpos1⟩ | ⟨p1', hsp1, hit1E, hcpOk⟩
                                        · obtain ⟨xs1, idx1, hcta1, hc1, _⟩ := mkOuterBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hb1 hlg0 hk₀₁ hogb1
                                          exact Or.inl (Or.inl (DrfSummary.syncBefore_of_tagged_one_hop hcta1 hc1 rfl
                                            ⟨rfl, by simp [he1F]; exact hpos1⟩ hcta2 hw2 (Or.inr rfl) ⟨rfl, rfl, hpos2⟩
                                            (le_refl _) hE (Or.inl rfl)
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy12)))
                                        · subst hit1E
                                          obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, he1T, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                            mkCp0OuterMid ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hb1 hsp1 hocc₁ hcpOk hlg0 hk₀₁ hogb1
                                          exact Or.inl (Or.inl (DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                            ⟨ht1', by simp [he1T, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                            hcta2 hw2 (Or.inr rfl) ⟨rfl, rfl, hpos2⟩ (le_refl _) (le_refl _) hE (Or.inl rfl) (Or.inl rfl)
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy12)))
                                    | cp0ToOuterBar dir iIdx oIdx =>
                                      cases dir
                                      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsameOut
                                        obtain ⟨⟨⟨⟨hnotI2, himp12⟩, hltO⟩, hcp0⟩, haft⟩ := hsameOut
                                        obtain ⟨p2', hsp2, hit2E, _, hcp02⟩ := houtS₂ hnotI2
                                        obtain ⟨ibp2, igb2, hb2, h0lt, higb2, hcpOk⟩ := hcp02 iIdx hcp0
                                        obtain ⟨obp1, ogb1, hb1, hogb1, hpos1⟩ := haftO₁ oIdx haft
                                        have hlg1 := himpLg1₂ himp12
                                        subst hit2E
                                        obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, he2T, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                          mkCp0Mid ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hb2 hsp2 hocc₂ hcpOk hlg0 hk₀₁ hlg1 h0lt higb2
                                        obtain ⟨xs1, idx1, hcta1, _, hw1⟩ := mkOuterBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hb1 hlg0 hk₀₁ hogb1
                                        exact Or.inl (Or.inr (DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                          ⟨ht1', by simp [he2T, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                          hcta1 hw1 (Or.inr rfl) ⟨rfl, rfl, hpos1⟩
                                          (le_refl _) (by exact_mod_cast hR_in_le_out_same k₀₁ 0 iIdx oIdx hltO hlg1 h0lt) hE
                                          (Or.inl rfl)
                                          (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₁, htLt⟩⟩))
                                          (fun h₁ h₂ => by simp [h₁, h₂] at hproxy21)))
                                      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsameOut
                                        obtain ⟨⟨⟨⟨hnotI1, himp11⟩, hltO⟩, hcp0⟩, haft⟩ := hsameOut
                                        obtain ⟨p1', hsp1, hit1E, _, hcp01⟩ := houtS₁ hnotI1
                                        obtain ⟨ibp1, igb1, hb1, h0lt, higb1, hcpOk⟩ := hcp01 iIdx hcp0
                                        obtain ⟨obp2, ogb2, hb2, hogb2, hpos2⟩ := haftO₂ oIdx haft
                                        have hlg1 := himpLg1₁ himp11
                                        subst hit1E
                                        obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, he1T, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                          mkCp0Mid ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hb1 hsp1 hocc₁ hcpOk hlg0 hk₀₁ hlg1 h0lt higb1
                                        obtain ⟨xs2, idx2, hcta2, _, hw2⟩ := mkOuterBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hb2 hlg0 hk₀₁ hogb2
                                        exact Or.inl (Or.inl (DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                          ⟨ht1', by simp [he1T, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                          hcta2 hw2 (Or.inr rfl) ⟨rfl, rfl, hpos2⟩
                                          (le_refl _) (by exact_mod_cast hR_in_le_out_same k₀₁ 0 iIdx oIdx hltO hlg1 h0lt) hE
                                          (Or.inl rfl)
                                          (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₂, htLt⟩⟩))
                                          (fun h₁ h₂ => by simp [h₁, h₂] at hproxy12)))
                                    | cp1ToOuterBar dir iIdx oIdx =>
                                      cases dir
                                      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsameOut
                                        obtain ⟨⟨⟨⟨⟨hisI2, himp12⟩, hnl2⟩, hltO⟩, hcp1⟩, haft⟩ := hsameOut
                                        obtain ⟨p2', k₁₂, hsp2, hit2E, _, hnlFn, _, hcp12, _⟩ := hinnS₂ hisI2
                                        obtain ⟨hk₁₂s, _⟩ := hnlFn hnl2
                                        obtain ⟨ibp2, igb2, hb2, higb2, hcpOk⟩ := hcp12 iIdx hcp1
                                        obtain ⟨obp1, ogb1, hb1, hogb1, hpos1⟩ := haftO₁ oIdx haft
                                        have hlg1 := himpLg1₂ himp12
                                        subst hit2E
                                        obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, he2T, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                          mkCp1Mid ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hb2 hsp2 hocc₂ hcpOk hlg0 hk₀₁ hlg1 hk₁₂s higb2
                                        obtain ⟨xs1, idx1, hcta1, _, hw1⟩ := mkOuterBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hb1 hlg0 hk₀₁ hogb1
                                        exact Or.inl (Or.inr (DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                          ⟨ht1', by simp [he2T, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                          hcta1 hw1 (Or.inr rfl) ⟨rfl, rfl, hpos1⟩
                                          (le_refl _) (by exact_mod_cast hR_in_le_out_same k₀₁ (k₁₂ + 1) iIdx oIdx hltO hlg1 hk₁₂s) hE
                                          (Or.inl rfl)
                                          (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₁, htLt⟩⟩))
                                          (fun h₁ h₂ => by simp [h₁, h₂] at hproxy21)))
                                      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsameOut
                                        obtain ⟨⟨⟨⟨⟨hisI1, himp11⟩, hnl1⟩, hltO⟩, hcp1⟩, haft⟩ := hsameOut
                                        obtain ⟨p1', k₁₁, hsp1, hit1E, _, hnlFn, _, hcp11, _⟩ := hinnS₁ hisI1
                                        obtain ⟨hk₁₁s, _⟩ := hnlFn hnl1
                                        obtain ⟨ibp1, igb1, hb1, higb1, hcpOk⟩ := hcp11 iIdx hcp1
                                        obtain ⟨obp2, ogb2, hb2, hogb2, hpos2⟩ := haftO₂ oIdx haft
                                        have hlg1 := himpLg1₁ himp11
                                        subst hit1E
                                        obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, he1T, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                          mkCp1Mid ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hb1 hsp1 hocc₁ hcpOk hlg0 hk₀₁ hlg1 hk₁₁s higb1
                                        obtain ⟨xs2, idx2, hcta2, _, hw2⟩ := mkOuterBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hb2 hlg0 hk₀₁ hogb2
                                        exact Or.inl (Or.inl (DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                          ⟨ht1', by simp [he1T, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                          hcta2 hw2 (Or.inr rfl) ⟨rfl, rfl, hpos2⟩
                                          (le_refl _) (by exact_mod_cast hR_in_le_out_same k₀₁ (k₁₁ + 1) iIdx oIdx hltO hlg1 hk₁₁s) hE
                                          (Or.inl rfl)
                                          (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₂, htLt⟩⟩))
                                          (fun h₁ h₂ => by simp [h₁, h₂] at hproxy12)))
                                    | outerToInnerBar dir isCp iIdx =>
                                      cases dir
                                      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsameOut
                                        obtain ⟨⟨⟨⟨hnotI2, hisI1⟩, himp11⟩, haft1⟩, hsrc⟩ := hsameOut
                                        obtain ⟨p2', hsp2, hit2E, hbefI2, hcp02⟩ := houtS₂ hnotI2
                                        obtain ⟨p1', k₁₁, hsp1, hit1E, hk₁₁, _, _, _, haftI1⟩ := hinnS₁ hisI1
                                        obtain ⟨ibp1, igb1, hb1, hltP1, higb1⟩ := haftI1 iIdx haft1
                                        have hlg1 := himpLg1₁ himp11
                                        cases isCp with
                                        | false =>
                                          simp only [Bool.false_eq_true, ↓reduceIte] at hsrc
                                          obtain ⟨he2F, hltL2⟩ := hbefI2 hsrc
                                          obtain ⟨ibp0, hb0⟩ := nestedSkelEqGo_getElem_bar hb1Eq₁ hb1
                                          obtain ⟨ibp2, hb2⟩ := nestedSkelEqGo_getElem_bar_rev hb1Eq₂ hb0
                                          obtain ⟨xs2, idx2, hcta2, hc2, _⟩ :=
                                            mkInnerBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hb2 hlg0 hk₀₁ hlg1 hk₁₁ higb1
                                          obtain ⟨xs1, idx1, hcta1, _, hw1⟩ :=
                                            mkInnerBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hb1 hlg0 hk₀₁ hlg1 hk₁₁ higb1
                                          exact Or.inl (Or.inr (DrfSummary.syncBefore_of_tagged_one_hop hcta2 hc2 rfl
                                            ⟨rfl, by simp [he2F, hsp2, hit2E]; exact Or.inl (progPosLt_outer_same_p rfl (by simp [List.lookup]) hltL2)⟩
                                            hcta1 hw1 (Or.inr rfl) ⟨rfl, rfl, by rw [hsp1, hit1E]; exact progPosLt_inner_same_p hltP1⟩
                                            (le_refl _) hE (Or.inl rfl)
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy21)))
                                        | true =>
                                          simp only [↓reduceIte] at hsrc
                                          obtain ⟨ibp2, igb2, hb2, h0lt, higb2, hcpOk⟩ := hcp02 iIdx hsrc
                                          subst hit2E
                                          obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, he2T, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                            mkCp0Mid ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hb2 hsp2 hocc₂ hcpOk hlg0 hk₀₁ hlg1 h0lt higb2
                                          obtain ⟨xs1, idx1, hcta1, _, hw1⟩ :=
                                            mkInnerBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hb1 hlg0 hk₀₁ hlg1 hk₁₁ higb1
                                          exact Or.inl (Or.inr (DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                            ⟨ht1', by simp [he2T, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                            hcta1 hw1 (Or.inr rfl) ⟨rfl, rfl, by rw [hsp1, hit1E]; exact progPosLt_inner_same_p hltP1⟩
                                            (le_refl _) (by exact_mod_cast hR_in_le_in_le k₀₁ 0 iIdx k₁₁ iIdx (Nat.zero_le _) (fun _ => le_refl _)) hE
                                            (Or.inl rfl)
                                            (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₁, htLt⟩⟩))
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy21)))
                                      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsameOut
                                        obtain ⟨⟨⟨⟨hnotI1, hisI2⟩, himp12⟩, haft2⟩, hsrc⟩ := hsameOut
                                        obtain ⟨p1', hsp1, hit1E, hbefI1, hcp01⟩ := houtS₁ hnotI1
                                        obtain ⟨p2', k₁₂, hsp2, hit2E, hk₁₂, _, _, _, haftI2⟩ := hinnS₂ hisI2
                                        obtain ⟨ibp2, igb2, hb2, hltP2, higb2⟩ := haftI2 iIdx haft2
                                        have hlg1 := himpLg1₂ himp12
                                        cases isCp with
                                        | false =>
                                          simp only [Bool.false_eq_true, ↓reduceIte] at hsrc
                                          obtain ⟨he1F, hltL1⟩ := hbefI1 hsrc
                                          obtain ⟨ibp0, hb0⟩ := nestedSkelEqGo_getElem_bar hb1Eq₂ hb2
                                          obtain ⟨ibp1, hb1⟩ := nestedSkelEqGo_getElem_bar_rev hb1Eq₁ hb0
                                          obtain ⟨xs1, idx1, hcta1, hc1, _⟩ :=
                                            mkInnerBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hb1 hlg0 hk₀₁ hlg1 hk₁₂ higb2
                                          obtain ⟨xs2, idx2, hcta2, _, hw2⟩ :=
                                            mkInnerBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hb2 hlg0 hk₀₁ hlg1 hk₁₂ higb2
                                          exact Or.inl (Or.inl (DrfSummary.syncBefore_of_tagged_one_hop hcta1 hc1 rfl
                                            ⟨rfl, by simp [he1F, hsp1, hit1E]; exact Or.inl (progPosLt_outer_same_p rfl (by simp [List.lookup]) hltL1)⟩
                                            hcta2 hw2 (Or.inr rfl) ⟨rfl, rfl, by rw [hsp2, hit2E]; exact progPosLt_inner_same_p hltP2⟩
                                            (le_refl _) hE (Or.inl rfl)
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy12)))
                                        | true =>
                                          simp only [↓reduceIte] at hsrc
                                          obtain ⟨ibp1, igb1, hb1, h0lt, higb1, hcpOk⟩ := hcp01 iIdx hsrc
                                          subst hit1E
                                          obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, he1T, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                            mkCp0Mid ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hb1 hsp1 hocc₁ hcpOk hlg0 hk₀₁ hlg1 h0lt higb1
                                          obtain ⟨xs2, idx2, hcta2, _, hw2⟩ :=
                                            mkInnerBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hb2 hlg0 hk₀₁ hlg1 hk₁₂ higb2
                                          exact Or.inl (Or.inl (DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                            ⟨ht1', by simp [he1T, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                            hcta2 hw2 (Or.inr rfl) ⟨rfl, rfl, by rw [hsp2, hit2E]; exact progPosLt_inner_same_p hltP2⟩
                                            (le_refl _) (by exact_mod_cast hR_in_le_in_le k₀₁ 0 iIdx k₁₂ iIdx (Nat.zero_le _) (fun _ => le_refl _)) hE
                                            (Or.inl rfl)
                                            (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨t₂, htLt⟩⟩))
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxy12)))
                                    | sameInner fwdIn bwdIn smIn =>
                                      simp only [Bool.and_eq_true, Bool.or_eq_true] at hsameOut
                                      obtain ⟨⟨⟨⟨⟨hisI1, hisI2⟩, hlg1Or⟩, hfwdIn⟩, hbwdIn⟩, hsmIn⟩ := hsameOut
                                      obtain ⟨p1', k₁₁, hsp1, hit1E, hk₁₁, hnl1Fn, hbefI1, hcp11, haftI1⟩ := hinnS₁ hisI1
                                      obtain ⟨p2', k₁₂, hsp2, hit2E, hk₁₂, hnl2Fn, hbefI2, hcp12, haftI2⟩ := hinnS₂ hisI2
                                      have hlg1 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k₀₁)]) M₀ lg1_0 = some 1 := by
                                        rcases hlg1Or with h1 | h2
                                        · exact himpLg1₁ h1
                                        · exact himpLg1₂ h2
                                      -- Helper to discharge `k₁a < k₁b` via `InnerCrossRule`
                                      have dischargeInnerCross :
                                          ∀ {xa xb : SharedAccessSummary} {da db : NestedAccData}
                                            {ta pa tb pb k₁a k₁b pa' pb' : Nat}
                                            {grpa grpb : SyncGroupSummary} {ska skb bSkel0a bSkel0b bSkel1a bSkel1b : List NestedSkelItem}
                                            {body0a body0b body1a body1b : List SyncItemSummary} {lp0a lp0b lp1a lp1b f0a f0b f1a f1b : Nat}
                                            {icr : InnerCrossRule},
                                            ta < S.sync.ntid → tb < S.sync.ntid →
                                            S.sync.groups.find? (fun g => g.threads.contains ta) = some grpa →
                                            S.sync.groups.find? (fun g => g.threads.contains tb) = some grpb →
                                            extractNestedSkel S.sync.ntid grpa.items = some ska →
                                            extractNestedSkel S.sync.ntid grpb.items = some skb →
                                            nestedSkelEq ska sk0 = true → nestedSkelEq skb sk0 = true →
                                            ska[cfg.outerIdx]? = some (.loop 0 lp0a lg0_0 tr0_0 bSkel0a body0a) →
                                            skb[cfg.outerIdx]? = some (.loop 0 lp0b lg0_0 tr0_0 bSkel0b body0b) →
                                            nestedSkelEqGo f0a bSkel0a bSkel0_0 = true → nestedSkelEqGo f0b bSkel0b bSkel0_0 = true →
                                            bSkel0a[cfg.innerSubIdx]? = some (.loop 1 lp1a lg1_0 tr1_0 bSkel1a body1a) →
                                            bSkel0b[cfg.innerSubIdx]? = some (.loop 1 lp1b lg1_0 tr1_0 bSkel1b body1b) →
                                            nestedSkelEqGo f1a bSkel1a bSkel1_0 = true → nestedSkelEqGo f1b bSkel1b bSkel1_0 = true →
                                            xa.syncPath = [lp0a, lp1a, pa'] → xb.syncPath = [lp0b, lp1b, pb'] →
                                            S.ActiveSharedOcc L cid M₀ cuts xa ta pa [(1, k₁a), (0, k₀₁)] →
                                            S.ActiveSharedOcc L cid M₀ cuts xb tb pb [(1, k₁b), (0, k₀₁)] →
                                            k₁b < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat →
                                            (da.notLast1 = true → k₁a + 1 < ((evalInt (cutThreadEnv cuts L cid 0) M₀ tr1_0).getD (0 : ℤ)).toNat) →
                                            (∀ iIdx, da.cp1InnerBars.any (fun (ii, imp) => ii == iIdx && imp) = true →
                                              ∃ ibp igb, bSkel1a[iIdx]? = some (.bar ibp igb) ∧
                                                evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁a + 1), (0, k₀₁)]) M₀ igb = some 1 ∧
                                                checkAccInnerCpD1BeforeBar body1a xa pa' iIdx = true) →
                                            (∀ iIdx, db.aftInnerBars.any (fun (ii, imp) => ii == iIdx && imp) = true →
                                              ∃ ibp igb, bSkel1b[iIdx]? = some (.bar ibp igb) ∧ pb' > ibp ∧
                                                evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(1, k₁b), (0, k₀₁)]) M₀ igb = some 1) →
                                            k₁a < k₁b →
                                            (xa.async || !xb.async) = true →
                                            checkInnerCrossOne xa xb da db icr = true →
                                            S.SyncBefore L cid M₀ cuts xa ta [(1, k₁a), (0, k₀₁)] xb tb [(1, k₁b), (0, k₀₁)] := by
                                        intro xa xb da db ta pa tb pb k₁a k₁b pa' pb' grpa grpb ska skb bSkel0a bSkel0b bSkel1a bSkel1b
                                          body0a body0b body1a body1b lp0a lp0b lp1a lp1b f0a f0b f1a f1b icr
                                          hta htb hfa hfb hska hskb hskeqa hskeqb houta houtb hb0a hb0b hinna hinnb hb1a hb1b
                                          hspa hspb hocca hoccb hk₁b hnla hcp1a haftb hlt1 hproxyab hicr
                                        cases icr with
                                        | syncViaBar iIdx =>
                                          simp only [checkInnerCrossOne, Bool.and_eq_true, Bool.not_eq_true'] at hicr
                                          obtain ⟨heaF, haft⟩ := hicr
                                          obtain ⟨ibpb, igbb, hbb, hltPb, higbb⟩ := haftb iIdx haft
                                          obtain ⟨ibp0, hb0⟩ := nestedSkelEqGo_getElem_bar hb1b hbb
                                          obtain ⟨ibpa, hba⟩ := nestedSkelEqGo_getElem_bar_rev hb1a hb0
                                          obtain ⟨xsa, idxa, hctaa, hca, _⟩ :=
                                            mkInnerBar hta hfa hska hskeqa houta hb0a hinna hb1a hba hlg0 hk₀₁ hlg1 hk₁b higbb
                                          obtain ⟨xsb, idxb, hctab, _, hwb⟩ :=
                                            mkInnerBar htb hfb hskb hskeqb houtb hb0b hinnb hb1b hbb hlg0 hk₀₁ hlg1 hk₁b higbb
                                          exact DrfSummary.syncBefore_of_tagged_one_hop hctaa hca rfl
                                            ⟨rfl, by simp [heaF, hspa]; exact progPosLe_inner_lt hlt1⟩
                                            hctab hwb (Or.inr rfl) ⟨rfl, rfl, by rw [hspb]; exact progPosLt_inner_same_p hltPb⟩
                                            (le_refl _) hE (Or.inl rfl)
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                        | cpD1ViaBar iIdx₁ iIdx₂ =>
                                          simp only [checkInnerCrossOne, Bool.and_eq_true, decide_eq_true_eq] at hicr
                                          obtain ⟨⟨⟨hnlT, hidxLe⟩, hcp1⟩, haft⟩ := hicr
                                          have hk₁as := hnla hnlT
                                          obtain ⟨ibpa, igba, hba, higba, hcpOk⟩ := hcp1a iIdx₁ hcp1
                                          obtain ⟨ibpb, igbb, hbb, hltPb, higbb⟩ := haftb iIdx₂ haft
                                          obtain ⟨tidC, xsC, tagC, xsM, idxW, idxB, o₁, heaT, hleWB, htidC, hc1, ht1', hcT, hrelC, hp1, hit1, hctaM, ⟨_, hcpW, hW⟩, ⟨_, hrelB, hB⟩⟩ :=
                                            mkCp1Mid hta hfa hska hskeqa houta hb0a hinna hb1a hba hspa hocca hcpOk hlg0 hk₀₁ hlg1 hk₁as higba
                                          obtain ⟨xsb, idxb, hctab, _, hwb⟩ :=
                                            mkInnerBar htb hfb hskb hskeqb houtb hb0b hinnb hb1b hbb hlg0 hk₀₁ hlg1 hk₁b higbb
                                          exact DrfSummary.syncBefore_of_tagged_two_hops htidC hc1 hrelC
                                            ⟨ht1', by simp [heaT, hcT, hp1, hit1]⟩ hctaM hW hcpW (Or.inl ⟨0, rfl⟩) hB hrelB hleWB
                                            hctab hwb (Or.inr rfl) ⟨rfl, rfl, by rw [hspb]; exact progPosLt_inner_same_p hltPb⟩
                                            (le_refl _) (by exact_mod_cast hR_in_le_in_le k₀₁ (k₁a + 1) iIdx₁ k₁b iIdx₂ (Nat.succ_le_of_lt hlt1) (fun _ => hidxLe)) hE
                                            (Or.inl rfl)
                                            (Or.inr (Or.inr ⟨rfl, fun htLt => S.sync.roundPrev_of_noExplicitWaitRound L cid M₀ cuts hdyn.1 hno ⟨tb, htLt⟩⟩))
                                            (fun h₁ h₂ => by simp [h₁, h₂] at hproxyab)
                                      subst hit1E; subst hit2E
                                      rcases Nat.lt_trichotomy k₁₁ k₁₂ with hlt1 | rfl | hgt1
                                      · exact Or.inl (Or.inl (dischargeInnerCross ht₁ ht₂ hfind₁ hfind₂ hsk₁ hsk₂ hskEq₁ hskEq₂
                                          hout₁ hout₂ hb0Eq₁ hb0Eq₂ hinn₁ hinn₂ hb1Eq₁ hb1Eq₂ hsp1 hsp2 hocc₁ hocc₂ hk₁₂
                                          (fun h => (hnl1Fn h).1) hcp11 haftI2 hlt1 hproxy12 hfwdIn))
                                      · -- Same inner iteration `(k₀₁, k₁₁)`!
                                        cases smIn with
                                        | bar dir iIdx =>
                                          cases dir
                                          · simp only [Bool.and_eq_true] at hsmIn
                                            obtain ⟨ibp2, igb2, hb2, he2F, hle2, higb2⟩ := hbefI2 iIdx hsmIn.1
                                            obtain ⟨ibp1, igb1, hb1, hlt1', higb1⟩ := haftI1 iIdx hsmIn.2
                                            obtain ⟨xs2, idx2, hcta2, hc2, _⟩ :=
                                              mkInnerBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hb2 hlg0 hk₀₁ hlg1 hk₁₁ higb2
                                            obtain ⟨xs1, idx1, hcta1, _, hw1⟩ :=
                                              mkInnerBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hb1 hlg0 hk₀₁ hlg1 hk₁₁ higb1
                                            exact Or.inl (Or.inr (DrfSummary.syncBefore_of_tagged_one_hop hcta2 hc2 rfl
                                              ⟨rfl, by simp [he2F, hsp2]; exact progPosLe_inner_same_p hle2⟩
                                              hcta1 hw1 (Or.inr rfl) ⟨rfl, rfl, by rw [hsp1]; exact progPosLt_inner_same_p hlt1'⟩
                                              (le_refl _) hE (Or.inl rfl)
                                              (fun h₁ h₂ => by simp [h₁, h₂] at hproxy21)))
                                          · simp only [Bool.and_eq_true] at hsmIn
                                            obtain ⟨ibp1, igb1, hb1, he1F, hle1, higb1⟩ := hbefI1 iIdx hsmIn.1
                                            obtain ⟨ibp2, igb2, hb2, hlt2', higb2⟩ := haftI2 iIdx hsmIn.2
                                            obtain ⟨xs1, idx1, hcta1, hc1, _⟩ :=
                                              mkInnerBar ht₁ hfind₁ hsk₁ hskEq₁ hout₁ hb0Eq₁ hinn₁ hb1Eq₁ hb1 hlg0 hk₀₁ hlg1 hk₁₁ higb1
                                            obtain ⟨xs2, idx2, hcta2, _, hw2⟩ :=
                                              mkInnerBar ht₂ hfind₂ hsk₂ hskEq₂ hout₂ hb0Eq₂ hinn₂ hb1Eq₂ hb2 hlg0 hk₀₁ hlg1 hk₁₁ higb2
                                            exact Or.inl (Or.inl (DrfSummary.syncBefore_of_tagged_one_hop hcta1 hc1 rfl
                                              ⟨rfl, by simp [he1F, hsp1]; exact progPosLe_inner_same_p hle1⟩
                                              hcta2 hw2 (Or.inr rfl) ⟨rfl, rfl, by rw [hsp2]; exact progPosLt_inner_same_p hlt2'⟩
                                              (le_refl _) hE (Or.inl rfl)
                                              (fun h₁ h₂ => by simp [h₁, h₂] at hproxy12)))
                                        | intervalDisj =>
                                          cases ho₁ : row₁.iv? with
                                          | none => rw [ho₁] at hsmIn; cases hsmIn
                                          | some iv₁ =>
                                            cases ho₂ : row₂.iv? with
                                            | none => rw [ho₁, ho₂] at hsmIn; cases hsmIn
                                            | some iv₂ =>
                                              rw [ho₁, ho₂] at hsmIn; rw [ho₁] at hiv₁g; rw [ho₂] at hiv₂g
                                              right; intro addr₁ addr₂ he1 he2
                                              exact Or.inl (disj_of_intervalsSpec hivSpec ha₁ ha₂ hiv₁g hiv₂g hsmIn hntid hcid hcuts hocc₁ hocc₂ addr₁ addr₂ he1 he2)
                                        | parityIvDisj =>
                                          simp only [Bool.and_eq_true, Bool.or_eq_true] at hsmIn
                                          obtain ⟨hnlOr, hpMatch⟩ := hsmIn
                                          cases ho₁ : row₁.piv? with
                                          | none => rw [ho₁] at hpMatch; cases hpMatch
                                          | some pv₁ =>
                                            cases ho₂ : row₂.piv? with
                                            | none => rw [ho₁, ho₂] at hpMatch; cases hpMatch
                                            | some pv₂ =>
                                              rcases pv₁ with ⟨p0a, p1a⟩; rcases pv₂ with ⟨p0b, p1b⟩
                                              rw [ho₁, ho₂] at hpMatch; rw [ho₁] at hpiv₁g; rw [ho₂] at hpiv₂g
                                              simp only [Bool.and_eq_true] at hpMatch
                                              obtain ⟨hd0, hd1⟩ := hpMatch
                                              obtain ⟨zb, hzb0, hzbLo, hzbHi⟩ :
                                                  ∃ zb : ℤ, base0.evalVal (cutThreadEnv cuts L cid 0) M₀ = some (.int zb) ∧
                                                    0 ≤ zb ∧ zb < 2147483648 := by
                                                rcases hnlOr with h1 | h2
                                                · exact (hnl1Fn h1).2
                                                · exact (hnl2Fn h2).2
                                              have hbaseAt : ∀ (t p : Nat),
                                                  base0.evalVal (accessValEnv cuts L cid t p [(1, k₁₁), (0, k₀₁)]) M₀ = some (.int zb) := by
                                                intro t p
                                                have heq : evalInt (accessValEnv cuts L cid t p [(1, k₁₁), (0, k₀₁)]) M₀ base0 =
                                                    evalInt (cutThreadEnv cuts L cid 0) M₀ base0 := by
                                                  rw [evalInt_ctaUniform_access_to_thread (t₂ := 0) huniBase]
                                                  unfold evalInt
                                                  rw [evalVal_noIterOrPartVar (env₂ := cutThreadEnv cuts L cid 0) (fun v h1 h2 => by
                                                    cases v with | iter d => exact absurd rfl (h1 d) | accessPart => exact absurd rfl h2 | _ => rfl) hnoBase]
                                                unfold evalInt at heq; rw [hzb0] at heq
                                                cases hv : base0.evalVal (accessValEnv cuts L cid t p [(1, k₁₁), (0, k₀₁)]) M₀ with
                                                | none => rw [hv] at heq; cases heq
                                                | some vv =>
                                                  rw [hv] at heq; cases vv with
                                                  | int zz => simp only [Option.bind_some, Option.some.injEq] at heq; subst heq; rfl
                                                  | _ => simp at heq
                                              right; intro addr₁ addr₂ he1 he2
                                              have hb1 := checkPrecompParityIntervals_sound hpiv ha₁ hpiv₁g hocc₁.1 (hbaseAt t₁ p₁) rfl hzbLo hzbHi he1
                                              have hb2 := checkPrecompParityIntervals_sound hpiv ha₂ hpiv₂g hocc₂.1 (hbaseAt t₂ p₂) rfl hzbLo hzbHi he2
                                              left
                                              by_cases hp : (zb - (k₁₁ : ℤ)) % 2 = 1
                                              · simp only [hp, ↓reduceIte] at hb1 hb2
                                                exact disjointMod_of_intervalDisjCached_n hd1 hb1.1 hb1.2 hb2.1 hb2.2
                                              · simp only [hp, ↓reduceIte] at hb1 hb2
                                                exact disjointMod_of_intervalDisjCached_n hd0 hb1.1 hb1.2 hb2.1 hb2.2
                                        | pureTidAll =>
                                          right; exact handlePureTidAll hsmIn
                                        | pureTidSelf =>
                                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsmIn
                                          right; exact handlePureTidSelf hsmIn.1 rfl hsmIn.2
                                        | splitTid diff sm =>
                                          exact handleSplit true diff sm (fun _ => rfl) hsmIn
                                      · exact Or.inl (Or.inr (dischargeInnerCross ht₂ ht₁ hfind₂ hfind₁ hsk₂ hsk₁ hskEq₂ hskEq₁
                                          hout₂ hout₁ hb0Eq₂ hb0Eq₁ hinn₂ hinn₁ hb1Eq₂ hb1Eq₁ hsp2 hsp1 hocc₂ hocc₁ hk₁₁
                                          (fun h => (hnl2Fn h).1) hcp12 haftI1 hgt1 hproxy21 hbwdIn))
                                    | intervalDisj =>
                                      cases ho₁ : row₁.iv? with
                                      | none => rw [ho₁] at hsameOut; cases hsameOut
                                      | some iv₁ =>
                                        cases ho₂ : row₂.iv? with
                                        | none => rw [ho₁, ho₂] at hsameOut; cases hsameOut
                                        | some iv₂ =>
                                          rw [ho₁, ho₂] at hsameOut; rw [ho₁] at hiv₁g; rw [ho₂] at hiv₂g
                                          right; intro addr₁ addr₂ he1 he2
                                          exact Or.inl (disj_of_intervalsSpec hivSpec ha₁ ha₂ hiv₁g hiv₂g hsameOut hntid hcid hcuts hocc₁ hocc₂ addr₁ addr₂ he1 he2)
                                    | pureTidAll =>
                                      right; exact handlePureTidAll hsameOut
                                    | pureTidSelf =>
                                      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsameOut
                                      obtain ⟨⟨hij, hnotI1⟩, hp1⟩ := hsameOut
                                      have haeq : a₁ = a₂ := hsame hij
                                      obtain ⟨_, _, hit1E, _, _⟩ := houtS₁ hnotI1
                                      have hnotI2 : row₂.nd.isInner = false := by
                                        subst hij; rw [hd₁] at hd₂; exact (Option.some.inj hd₂) ▸ hnotI1
                                      obtain ⟨_, _, hit2E, _, _⟩ := houtS₂ hnotI2
                                      right; exact handlePureTidSelf hij (by rw [hit1E, hit2E]) hp1
                                    | splitTid diff sm =>
                                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsameOut
                                      obtain ⟨⟨hnotI1, hnotI2⟩, hspOk⟩ := hsameOut
                                      obtain ⟨_, _, hit1E, _, _⟩ := houtS₁ hnotI1
                                      obtain ⟨_, _, hit2E, _, _⟩ := houtS₂ hnotI2
                                      exact handleSplit true diff sm (fun _ => by rw [hit1E, hit2E]) hspOk
                                  · exact Or.inl (Or.inr (dischargeOuterCross ht₂ ht₁ hfind₂ hfind₁ hsk₂ hsk₁ hskEq₂ hskEq₁
                                      hout₂ hout₁ hb0Eq₂ hb0Eq₁ hinn₂ hinn₁ hb1Eq₂ hb1Eq₁ hnd₂ hnd₁ hocc₂ hocc₁ hl0₂ hl0₁ hgt0 hproxy21 hbwd))

/-! ## 6. General `SyncModel.Before` Disproof Helper for Unwaited Async Copies -/

/-- General topological-reachability disproof of `SyncModel.Before`: under `M.NoCircularWait P`,
if a boolean predicate `Q` is forward-closed along every `M.Edge P`, and `Q c = true`, `Q w = false`,
then `¬ M.Before P c w`. -/
theorem not_before_of_closed {T : Nat} {M : SyncModel T} {P : SyncPlan T}
    (hncw : M.NoCircularWait P) (Q : SyncEv T → Bool)
    (hclosed : ∀ x y, M.Edge P x y → Q x = true → Q y = true)
    {c w : SyncEv T} (hc : Q c = true) (hw : Q w = false) :
    ¬ M.Before P c w := by
  obtain ⟨ts₀, hts₀⟩ := hncw
  intro hbef
  let K : ℤ := (ts₀ w : ℤ) + 1
  let ts : SyncEv T → ℤ := fun e => if Q e then (ts₀ e : ℤ) + K else (ts₀ e : ℤ)
  have hts : ∀ x y, M.Edge P x y → ts x < ts y := by
    intro x y hedge
    have hlt := hts₀ x y hedge
    cases hqx : Q x <;> cases hqy : Q y <;> simp only [ts, hqx, hqy, ↓reduceIte, Bool.false_eq_true]
    · exact_mod_cast hlt
    · omega
    · exact absurd (hclosed x y hedge hqx) (by simp [hqy])
    · omega
  have hcw := hbef ts hts
  simp only [ts, hc, hw, ↓reduceIte, Bool.false_eq_true] at hcw
  omega

/-- Match outer-loop `cp.async` slot/group ID `((iter 0 * stride + k) * 1024 + tid)` and return `k`. -/
def matchOuterCpSlotK : SymTerm → Option Nat
  | .app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int)
        (.app2 (.zbin .add .int)
          (.app2 (.zbin .mul .int) (.var (.iter 0)) (.const _))
          (.const k))
        (.const 1024))
      (.var .tid) =>
    if 0 ≤ k then some k.toNat else none
  | _ => none

/-- Check that `body0` (single-iteration outer loop body with skipped inner loops) has non-decreasing
places, no waited `cpIssue` at or after `p₁` (`k ≥ cutK`), and no `cpWait` before `p₁` (`k < cutK`). -/
def checkBodyUnwaitedCopyGo (p₁ cutK prevP : Nat) : List SyncItemSummary → Bool
  | [] => true
  | .op _ p g op _ :: rest =>
    decide (prevP ≤ p) &&
    (match op with
     | .barSync 0 _ => (p₁ ≤ p) || isCtaUniformTerm g
     | .warpCollective _ _ => true
     | .cpIssue sl gr =>
       match matchOuterCpSlotK sl, matchOuterCpSlotK gr with
       | some k1, some k2 =>
         (k1 == k2) && (if p < p₁ then k1 < cutK else cutK ≤ k1)
       | _, _ => false
     | .cpWait gr =>
       (p₁ ≤ p) &&
       match matchOuterCpSlotK gr with
       | some k => k < cutK
       | none => false
     | _ => false) &&
    checkBodyUnwaitedCopyGo p₁ cutK p rest
  | .loop _ _ _ lg _ _ _ :: rest =>
    isCtaUniformTerm lg && checkBodyUnwaitedCopyGo p₁ cutK prevP rest

def checkBodyUnwaitedCopy (ntid p₁ cutK : Nat) (body0 : List SyncItemSummary) : Bool :=
  decide (ntid ≤ 1024) && checkBodyUnwaitedCopyGo p₁ cutK 0 body0

private theorem evalInt_matchOuterCpSlotK {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜}
    {blk : Dim3} {t k : Nat} {s : SymTerm}
    (hm : matchOuterCpSlotK s = some k)
    (hLntid : L.ntid = some blk) (ht : t < blk.size) :
    ((evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ s).getD (0 : ℤ)).toNat = k * 1024 + t := by
  unfold matchOuterCpSlotK at hm
  split at hm <;> try cases hm
  rename_i st kz
  split_ifs at hm with hnn
  injection hm with hk; subst hk
  have htid : cutThreadEnv cuts L cid t .tid = some (.int t) := by
    simp [cutThreadEnv, withCutVal, threadEnv, Launch.sreg, Launch.localTid, Launch.clustered,
      hLntid, Nat.mod_eq_of_lt ht]
  unfold evalInt
  simp [SymTerm.evalVal, iterListEnv, htid, Fn2.evalVal, Fn2.isData, Fn2.eval, ZBin.evalInt, ZTy.holds]
  omega

private def RawActInv (lp0 p₁ cutK t prevP : Nat) (x : SyncActTag × SyncAct × ℤ × Bool) : Prop :=
  x.1.issuerTid = t ∧ x.1.isCopy = false ∧ x.1.iters = [(0, 0)] ∧
  (x.2.2.2 = true → x.2.1 = .contrib (barObjId 0) 1) ∧
  ∃ q, x.1.path = [lp0, q] ∧ prevP ≤ q ∧
    match x.2.1 with
    | .contrib o 1 =>
      (o = barObjId 0 ∧ p₁ ≤ q) ∨
      (∃ sl, o = copyObjId (2 * sl) ∧ (q < p₁ → sl < cutK * 1024) ∧ (p₁ ≤ q → cutK * 1024 ≤ sl))
    | .waitRound o => o = barObjId 0 ∧ p₁ ≤ q
    | .waitParity o 0 => ∃ gr, o = copyObjId (2 * gr + 1) ∧ p₁ ≤ q ∧ gr < cutK * 1024
    | _ => False

private def NumActInv (lp0 p₁ cutK t prevP : Nat) (x : SyncActTag × SyncAct × ℤ) : Prop :=
  x.1.issuerTid = t ∧ x.1.isCopy = false ∧ x.1.iters = [(0, 0)] ∧
  ∃ q, x.1.path = [lp0, q] ∧ prevP ≤ q ∧
    match x.2.1 with
    | .contrib o 1 =>
      (o = barObjId 0 ∧ p₁ ≤ q) ∨
      (∃ sl, o = copyObjId (2 * sl) ∧ (q < p₁ → sl < cutK * 1024) ∧ (p₁ ≤ q → cutK * 1024 ≤ sl))
    | .waitRound o => o = barObjId 0 ∧ p₁ ≤ q
    | .waitParity o 0 => ∃ gr, o = copyObjId (2 * gr + 1) ∧ p₁ ≤ q ∧ gr < cutK * 1024
    | _ => False

private def CopyThreadInv (lp0 p₁ cutK : Nat) (cp : List (SyncActTag × SyncAct × ℤ)) : Prop :=
  ∃ t q sl,
    let ctag : SyncActTag := { issuerTid := t, path := [lp0, q], iters := [(0, 0)], isCopy := true }
    cp = [(ctag, .waitParity (copyObjId (2 * sl)) 0, 0), (ctag, .contrib (copyObjId (2 * sl + 1)) 1, 0)] ∧
    (q < p₁ → sl < cutK * 1024) ∧ (p₁ ≤ q → cutK * 1024 ≤ sl)

private def PlacesNonDec (lp0 : Nat) (xs : List (SyncActTag × SyncAct × ℤ)) : Prop :=
  ∀ (i j : Nat) (t₁ t₂ : SyncActTag) a₁ a₂ n₁ n₂ (q₁ q₂ : Nat),
    i ≤ j → xs[i]? = some (t₁, a₁, n₁) → xs[j]? = some (t₂, a₂, n₂) →
    t₁.path = [lp0, q₁] → t₂.path = [lp0, q₂] → q₁ ≤ q₂

private def RawPlacesNonDec (lp0 : Nat) (xs : List (SyncActTag × SyncAct × ℤ × Bool)) : Prop :=
  ∀ (i j : Nat) (t₁ t₂ : SyncActTag) a₁ a₂ n₁ n₂ s₁ s₂ (q₁ q₂ : Nat),
    i ≤ j → xs[i]? = some (t₁, a₁, n₁, s₁) → xs[j]? = some (t₂, a₂, n₂, s₂) →
    t₁.path = [lp0, q₁] → t₂.path = [lp0, q₂] → q₁ ≤ q₂

private theorem evalItemsTagged_body0_unwaited
    (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜)
    {blk : Dim3} {ntid lp0 p₁ cutK t : Nat}
    (hLntid : L.ntid = some blk) (hntidSize : ntid = blk.size) (ht : t < ntid) (hntidLe : ntid ≤ 1024) :
    ∀ (prevP : Nat) (items : List SyncItemSummary),
      checkBodyUnwaitedCopyGo p₁ cutK prevP items = true →
      (∀ d s p lg tr th b, SyncItemSummary.loop d s p lg tr th b ∈ items →
        evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, 0)]) M₀ lg = some 0) →
      (∀ s bp gb cnt? num, SyncItemSummary.op s bp gb (.barSync 0 cnt?) num ∈ items →
        bp < p₁ → evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, 0)]) M₀ gb = some 0) →
      let res := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] items
      (∀ x ∈ res.1, RawActInv lp0 p₁ cutK t prevP x) ∧
      RawPlacesNonDec lp0 res.1 ∧
      (∀ cp ∈ res.2, CopyThreadInv lp0 p₁ cutK cp) := by
  intro prevP items
  induction items generalizing prevP with
  | nil =>
    intro _ _ _
    exact ⟨(fun _ h => by simp [DlfSummary.evalItemsTagged] at h),
      (fun i j _ _ _ _ _ _ _ _ _ _ _ hi _ _ _ => by simp [DlfSummary.evalItemsTagged] at hi),
      (fun _ h => by simp [DlfSummary.evalItemsTagged] at h)⟩
  | cons hd tl ih =>
    intro hchk hloops hbars
    cases hd with
    | loop d s p lg tr th b =>
      simp only [checkBodyUnwaitedCopyGo, Bool.and_eq_true] at hchk
      obtain ⟨huniLg, hrest⟩ := hchk
      have hlg0 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, 0)]) M₀ lg = some 0 :=
        hloops d s p lg tr th b (List.mem_cons_self ..)
      have hlgT : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ lg = some 0 := by
        rw [evalInt_ctaUniform_eq cuts L cid M₀ t 0 [(0, 0)] huniLg]; exact hlg0
      have hne : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ lg != some 1) = true := by
        rw [hlgT]; decide
      have hstep : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] (.loop d s p lg tr th b :: tl) =
          DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl := by
        simp [DlfSummary.evalItemsTagged, hne]
      rw [hstep]
      exact ih prevP hrest
        (fun d' s' p' lg' tr' th' b' hm => hloops d' s' p' lg' tr' th' b' (List.mem_cons_of_mem _ hm))
        (fun s' bp' gb' c' n' hm hlt => hbars s' bp' gb' c' n' (List.mem_cons_of_mem _ hm) hlt)
    | op s p g op num =>
      simp only [checkBodyUnwaitedCopyGo, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hprevLe, hopOk⟩, hrest⟩ := hchk
      obtain ⟨ihA, ihND, ihC⟩ := ih p hrest
        (fun d' s' p' lg' tr' th' b' hm => hloops d' s' p' lg' tr' th' b' (List.mem_cons_of_mem _ hm))
        (fun s' bp' gb' c' n' hm hlt => hbars s' bp' gb' c' n' (List.mem_cons_of_mem _ hm) hlt)
      have hmonoTail : ∀ x ∈ (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl).1,
          RawActInv lp0 p₁ cutK t prevP x := fun x hx => by
        obtain ⟨h1, h2, h3, h4, q, hq, hple, hact⟩ := ihA x hx
        exact ⟨h1, h2, h3, h4, q, hq, le_trans hprevLe hple, hact⟩
      have hconsND : ∀ (hdItem : SyncActTag × SyncAct × ℤ × Bool),
          hdItem.1.path = [lp0, p] →
          RawPlacesNonDec lp0 (hdItem :: (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl).1) := by
        intro hdItem hhdP i j t₁ t₂ a₁ a₂ n₁ n₂ s₁ s₂ q₁ q₂ hij hi hj hp1 hp2
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, _, _, _⟩ := hi
          have hq1 : q₁ = p := by rw [hhdP] at hp1; cases hp1; rfl
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, _, _, _⟩ := hj
            have hq2 : q₂ = p := by rw [hhdP] at hp2; cases hp2; rfl
            omega
          | succ j' =>
            simp only [List.getElem?_cons_succ] at hj
            obtain ⟨_, _, _, _, q₂', hq2', hle2, _⟩ := ihA _ (List.mem_of_getElem? hj)
            rw [hq2'] at hp2; cases hp2; omega
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem?_cons_succ] at hi hj
            exact ihND i' j' t₁ t₂ a₁ a₂ n₁ n₂ s₁ s₂ q₁ q₂ (Nat.le_of_succ_le_succ hij) hi hj hp1 hp2
      cases op with
      | barSync id cnt? =>
        cases id with
        | succ _ => simp at hopOk
        | zero =>
          by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g != some 1) = true
          · have hstep : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] (.op s p g (.barSync 0 cnt?) num :: tl) =
                DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl := by
              simp [DlfSummary.evalItemsTagged, hgd]
            rw [hstep]; exact ⟨hmonoTail, ihND, ihC⟩
          · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g != some 1) = false :=
              Bool.eq_false_iff.mpr hgd
            have hgeP1 : p₁ ≤ p := by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hopOk
              rcases hopOk with hge | huni
              · exact hge
              · by_contra hlt; push_neg at hlt
                have hg0 := hbars s p g cnt? num (List.mem_cons_self ..) hlt
                have hgT : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g = some 0 := by
                  rw [evalInt_ctaUniform_eq cuts L cid M₀ t 0 [(0, 0)] huni]; exact hg0
                rw [hgT] at hgd'; cases hgd'
            have hstep : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] (.op s p g (.barSync 0 cnt?) num :: tl) =
                (({ issuerTid := t, path := [lp0, p], iters := [(0, 0)], isCopy := false }, .contrib (barObjId 0) 1, 0, true) ::
                  (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl).1,
                 (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl).2) := by
              simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd']
            rw [hstep]
            refine ⟨fun x hx => ?_, hconsND _ rfl, ihC⟩
            rcases List.mem_cons.mp hx with rfl | htl
            · exact ⟨rfl, rfl, rfl, fun _ => rfl, p, rfl, hprevLe, Or.inl ⟨rfl, hgeP1⟩⟩
            · exact hmonoTail x htl
      | warpCollective kind mask =>
        have hstep : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] (.op s p g (.warpCollective kind mask) num :: tl) =
            DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl := by
          simp only [DlfSummary.evalItemsTagged]; split_ifs <;> simp
        rw [hstep]; exact ⟨hmonoTail, ihND, ihC⟩
      | cpIssue sl gr =>
        dsimp only at hopOk
        cases hsl : matchOuterCpSlotK sl with
        | none => rw [hsl] at hopOk; cases hopOk
        | some k1 =>
          cases hgr : matchOuterCpSlotK gr with
          | none => rw [hsl, hgr] at hopOk; cases hopOk
          | some k2 =>
            rw [hsl, hgr] at hopOk
            simp only [Bool.and_eq_true, beq_iff_eq] at hopOk
            obtain ⟨rfl, hkBnd⟩ := hopOk
            by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g != some 1) = true
            · have hstep : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] (.op s p g (.cpIssue sl gr) num :: tl) =
                  DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl := by
                simp [DlfSummary.evalItemsTagged, hgd]
              rw [hstep]; exact ⟨hmonoTail, ihND, ihC⟩
            · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g != some 1) = false :=
                Bool.eq_false_iff.mpr hgd
              have hslEq := evalInt_matchOuterCpSlotK (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hsl hLntid (by rw [← hntidSize]; exact ht)
              have hgrEq := evalInt_matchOuterCpSlotK (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hgr hLntid (by rw [← hntidSize]; exact ht)
              have hltB : p < p₁ → k1 * 1024 + t < cutK * 1024 := fun hlt => by
                simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hkBnd; omega
              have hgeB : p₁ ≤ p → cutK * 1024 ≤ k1 * 1024 + t := fun hge => by
                have hnf : ¬ (p < p₁) := by omega
                simp only [hnf, ↓reduceIte, decide_eq_true_eq] at hkBnd; omega
              have hstep : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] (.op s p g (.cpIssue sl gr) num :: tl) =
                  (({ issuerTid := t, path := [lp0, p], iters := [(0, 0)], isCopy := false, releasing := false }, .contrib (copyObjId (2 * (k1 * 1024 + t))) 1, 0, false) ::
                    (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl).1,
                   [({ issuerTid := t, path := [lp0, p], iters := [(0, 0)], isCopy := true }, .waitParity (copyObjId (2 * (k1 * 1024 + t))) 0, 0),
                    ({ issuerTid := t, path := [lp0, p], iters := [(0, 0)], isCopy := true }, .contrib (copyObjId (2 * (k1 * 1024 + t) + 1)) 1, 0)] ::
                    (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl).2) := by
                simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', hslEq, hgrEq]
              rw [hstep]
              refine ⟨fun x hx => ?_, hconsND _ rfl, fun cp hcp => ?_⟩
              · rcases List.mem_cons.mp hx with rfl | htl
                · exact ⟨rfl, rfl, rfl, (fun h => by cases h), p, rfl, hprevLe, Or.inr ⟨k1 * 1024 + t, rfl, hltB, hgeB⟩⟩
                · exact hmonoTail x htl
              · rcases List.mem_cons.mp hcp with rfl | htl
                · exact ⟨t, p, k1 * 1024 + t, rfl, hltB, hgeB⟩
                · exact ihC cp htl
      | cpWait gr =>
        dsimp only at hopOk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hopOk
        obtain ⟨hgeP1, hgrOk⟩ := hopOk
        cases hgr : matchOuterCpSlotK gr with
        | none => rw [hgr] at hgrOk; cases hgrOk
        | some k =>
          rw [hgr] at hgrOk
          have hkLt : k < cutK := decide_eq_true_eq.mp hgrOk
          by_cases hgd : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g != some 1) = true
          · have hstep : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] (.op s p g (.cpWait gr) num :: tl) =
                DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl := by
              simp [DlfSummary.evalItemsTagged, hgd]
            rw [hstep]; exact ⟨hmonoTail, ihND, ihC⟩
          · have hgd' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, 0)]) M₀ g != some 1) = false :=
              Bool.eq_false_iff.mpr hgd
            have hgrEq := evalInt_matchOuterCpSlotK (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) hgr hLntid (by rw [← hntidSize]; exact ht)
            have hstep : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] (.op s p g (.cpWait gr) num :: tl) =
                (({ issuerTid := t, path := [lp0, p], iters := [(0, 0)], isCopy := false }, .waitParity (copyObjId (2 * (k * 1024 + t) + 1)) 0, 0, false) ::
                  (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl).1,
                 (DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] tl).2) := by
              simp [DlfSummary.evalItemsTagged, SyncOpSym.ctaReleasing, hgd', hgrEq]
            rw [hstep]
            refine ⟨fun x hx => ?_, hconsND _ rfl, ihC⟩
            rcases List.mem_cons.mp hx with rfl | htl
            · exact ⟨rfl, rfl, rfl, (fun h => by cases h), p, rfl, hprevLe, ⟨k * 1024 + t, rfl, hgeP1, by omega⟩⟩
            · exact hmonoTail x htl
      | _ => simp at hopOk

private theorem numberRawActsTagged_preserves_unwaited
    {lp0 p₁ cutK t : Nat} :
    ∀ (raw : List (SyncActTag × SyncAct × ℤ × Bool))
      (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
      (∀ x ∈ raw, RawActInv lp0 p₁ cutK t 0 x) →
      RawPlacesNonDec lp0 raw →
      (∀ x ∈ acc, NumActInv lp0 p₁ cutK t 0 x) →
      PlacesNonDec lp0 acc →
      (∀ x ∈ acc, ∀ y ∈ raw, ∀ q₁ q₂, x.1.path = [lp0, q₁] → y.1.path = [lp0, q₂] → q₁ ≤ q₂) →
      let res := (raw.foldl numRawStep (acc, cnts)).1
      (∀ x ∈ res, NumActInv lp0 p₁ cutK t 0 x) ∧ PlacesNonDec lp0 res := by
  intro raw
  induction raw with
  | nil =>
    intro acc cnts _ _ hacc hnd _
    exact ⟨hacc, hnd⟩
  | cons hd tl ih =>
    intro acc cnts hraw hrawND hacc haccND hcross
    rcases hd with ⟨tag, act, fixedNum, isSym⟩
    have hhdInv := hraw _ (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3, hsymBar, q0, hq0, _, hact0⟩ := hhdInv
    have htlInv : ∀ x ∈ tl, RawActInv lp0 p₁ cutK t 0 x := fun x hx => hraw x (List.mem_cons_of_mem _ hx)
    have htlND : RawPlacesNonDec lp0 tl := fun i j t₁ t₂ a₁ a₂ n₁ n₂ s₁ s₂ q₁ q₂ hij hi hj =>
      hrawND (i + 1) (j + 1) t₁ t₂ a₁ a₂ n₁ n₂ s₁ s₂ q₁ q₂ (Nat.succ_le_succ hij) hi hj
    have hq0LeTl : ∀ y ∈ tl, ∀ q₂, y.1.path = [lp0, q₂] → q0 ≤ q₂ := by
      intro y hy q₂ hq2
      obtain ⟨j, hjLt, rfl⟩ := List.getElem_of_mem hy
      exact hrawND 0 (j + 1) tag (tl[j]'hjLt).1 act (tl[j]'hjLt).2.1 fixedNum (tl[j]'hjLt).2.2.1
        isSym (tl[j]'hjLt).2.2.2 q0 q₂ (Nat.zero_le _)
        rfl (by simpa using List.getElem?_eq_getElem hjLt) hq0 hq2
    have haccLeQ0 : ∀ x ∈ acc, ∀ q₁, x.1.path = [lp0, q₁] → q₁ ≤ q0 := fun x hx q₁ hq1 =>
      hcross x hx _ (List.mem_cons_self ..) q₁ q0 hq1 hq0
    have happendND : ∀ (extra : List (SyncActTag × SyncAct × ℤ)),
        (∀ e ∈ extra, e.1.path = [lp0, q0]) →
        PlacesNonDec lp0 (acc ++ extra) := by
      intro extra hextra i j t₁ t₂ a₁ a₂ n₁ n₂ q₁ q₂ hij hi hj hp1 hp2
      by_cases hiA : i < acc.length
      · rw [List.getElem?_append_left hiA] at hi
        by_cases hjA : j < acc.length
        · rw [List.getElem?_append_left hjA] at hj
          exact haccND i j t₁ t₂ a₁ a₂ n₁ n₂ q₁ q₂ hij hi hj hp1 hp2
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hjA)] at hj
          have hq2 := hextra _ (List.mem_of_getElem? hj)
          rw [hq2] at hp2; cases hp2
          exact haccLeQ0 _ (List.mem_of_getElem? hi) q₁ hp1
      · have hjA : ¬ (j < acc.length) := by omega
        rw [List.getElem?_append_right (Nat.le_of_not_lt hiA)] at hi
        rw [List.getElem?_append_right (Nat.le_of_not_lt hjA)] at hj
        have hq1 := hextra _ (List.mem_of_getElem? hi)
        have hq2 := hextra _ (List.mem_of_getElem? hj)
        rw [hq1] at hp1; rw [hq2] at hp2; cases hp1; cases hp2; omega
    simp only [List.foldl_cons, numRawStep]
    by_cases hsym : !isSym
    · simp only [hsym, ↓reduceIte]
      apply ih _ cnts htlInv htlND
      · intro x hx; rcases List.mem_append.mp hx with ha | he
        · exact hacc x ha
        · simp only [List.mem_singleton] at he; subst he
          exact ⟨h1, h2, h3, q0, hq0, Nat.zero_le _, hact0⟩
      · exact happendND _ (fun e he => by simp only [List.mem_singleton] at he; subst he; exact hq0)
      · intro x hx y hy q₁ q₂ hq1 hq2
        rcases List.mem_append.mp hx with ha | he
        · exact hcross x ha y (List.mem_cons_of_mem _ hy) q₁ q₂ hq1 hq2
        · simp only [List.mem_singleton] at he; subst he
          rw [hq0] at hq1; cases hq1
          exact hq0LeTl y hy q₂ hq2
    · simp only [hsym, Bool.false_eq_true, ↓reduceIte]
      have hisSymT : isSym = true := by cases isSym <;> simp at hsym ⊢
      have hactEq : act = .contrib (barObjId 0) 1 := hsymBar hisSymT
      subst hactEq
      have hgeP1 : p₁ ≤ q0 := by
        rcases hact0 with ⟨_, hge⟩ | ⟨sl, heq, _, _⟩
        · exact hge
        · simp [barObjId, copyObjId] at heq
      apply ih _ _ htlInv htlND
      · intro x hx; rcases List.mem_append.mp hx with ha | he
        · exact hacc x ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨h1, h2, h3, q0, hq0, Nat.zero_le _, Or.inl ⟨rfl, hgeP1⟩⟩
          · exact ⟨h1, h2, h3, q0, hq0, Nat.zero_le _, ⟨rfl, hgeP1⟩⟩
      · exact happendND _ (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> exact hq0)
      · intro x hx y hy q₁ q₂ hq1 hq2
        rcases List.mem_append.mp hx with ha | he
        · exact hcross x ha y (List.mem_cons_of_mem _ hy) q₁ q₂ hq1 hq2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · rw [hq0] at hq1; cases hq1; exact hq0LeTl y hy q₂ hq2
          · rw [hq0] at hq1; cases hq1; exact hq0LeTl y hy q₂ hq2

private theorem programPosLt_pair0_iff {lp0 q₁ q₂ : Nat} :
    ProgramPosLt [lp0, q₁] [(0, 0)] [lp0, q₂] [(0, 0)] ↔ q₁ < q₂ := by
  unfold ProgramPosLt programPosCmp
  simp only [Nat.lt_irrefl, ↓reduceIte, List.lookup, beq_self_eq_true, Option.getD_some]
  unfold programPosCmp
  by_cases h1 : q₁ < q₂ <;> by_cases h2 : q₂ < q₁ <;> simp [h1, h2, programPosCmp] <;> omega

private theorem programPosEq_pair0_iff {lp0 q₁ q₂ : Nat} :
    programPosCmp 0 [lp0, q₁] [(0, 0)] [lp0, q₂] [(0, 0)] = .eq ↔ q₁ = q₂ := by
  unfold programPosCmp
  simp only [Nat.lt_irrefl, ↓reduceIte, List.lookup, beq_self_eq_true, Option.getD_some]
  unfold programPosCmp
  by_cases h1 : q₁ < q₂ <;> by_cases h2 : q₂ < q₁ <;> simp [h1, h2, programPosCmp] <;> omega

/-- General disproof of `SyncHbOrdered` when a single-iteration outer loop skips its inner loop
and leaves an outer async copy (`a₁.engine = true`) unwaited before epilogue access `a₂`. -/
theorem not_syncHbOrdered_of_unwaited_outer_copy
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {blk : Dim3} {g0 : SyncGroupSummary} {lsite lp0 p₁ p₂ cutK t₁ t₂ : Nat}
    {lg0 tr0 th : SymTerm} {body0 : List SyncItemSummary}
    {a₁ a₂ : SharedAccessSummary}
    (hncw : (S.sync.syncModel L cid M₀ cuts).NoCircularWait (S.sync.syncPlan L cid M₀ cuts))
    (hLntid : L.ntid = some blk) (hntidSize : S.sync.ntid = blk.size)
    (hdyn : S.sync.dynamicCopyWg = false)
    (hgrps : S.sync.groups = [g0])
    (hgrpTh : g0.threads = List.range S.sync.ntid)
    (hitems : g0.items = [.loop 0 lsite lp0 lg0 tr0 th body0])
    (huniTr0 : isCtaUniformTerm tr0 = true)
    (htr0 : evalInt (cutThreadEnv cuts L cid 0) M₀ tr0 = some 1)
    (hchkBody : checkBodyUnwaitedCopy S.sync.ntid p₁ cutK body0 = true)
    (hloops : ∀ d s p lg tr th' b, SyncItemSummary.loop d s p lg tr th' b ∈ body0 →
      evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, 0)]) M₀ lg = some 0)
    (hbars : ∀ s bp gb cnt? num, SyncItemSummary.op s bp gb (.barSync 0 cnt?) num ∈ body0 →
      bp < p₁ → evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, 0)]) M₀ gb = some 0)
    (he1 : a₁.engine = true) (he2 : a₂.engine = false)
    (hsp1 : a₁.syncPath = [lp0, p₁]) (hsp2 : a₂.syncPath = [lp0, p₂])
    (hnoExt : S.sync.usesExtEval = false := by rfl)
    (hlt12 : p₁ < p₂)
    (hhb : S.SyncHbOrdered L cid M₀ cuts a₁ t₁ [(0, 0)] a₂ t₂ [(0, 0)])
    (hcp1 : S.sync.hasCopyOpAt a₁.group a₁.syncPath = true := by decide)
    (hnoEw : S.sync.explicitWarpSync = false := by rfl) :
    False := by
  unfold checkBodyUnwaitedCopy at hchkBody
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkBody
  obtain ⟨hntidLe, hchkGo⟩ := hchkBody
  set M := S.sync.syncModel L cid M₀ cuts
  set P := S.sync.syncPlan L cid M₀ cuts
  set arr := S.sync.allEvaluatedThreadsTagged L cid M₀ cuts
  have hperTid : ∀ t < S.sync.ntid,
      let (raw, cps) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g0.items
      let num := (DlfSummary.numberRawActsTagged raw).1
      (∀ x ∈ num, NumActInv lp0 p₁ cutK t 0 x) ∧ PlacesNonDec lp0 num ∧
      (∀ cp ∈ cps, CopyThreadInv lp0 p₁ cutK cp) := by
    intro t ht
    rw [hitems]
    have htr0T : evalInt (cutThreadEnv cuts L cid t) M₀ tr0 = some 1 := by
      have h := evalInt_ctaUniform_eq cuts L cid M₀ t 0 [] huniTr0
      simp only [iterListEnv_nil] at h
      rw [h]; exact htr0
    by_cases hlg : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg0 != some 1) = true
    · have hnil : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] [.loop 0 lsite lp0 lg0 tr0 th body0] = ([], []) := by
        simp [DlfSummary.evalItemsTagged, hlg]
      rw [hnil]
      refine ⟨fun _ h => by simp [DlfSummary.numberRawActsTagged] at h,
        fun i j _ _ _ _ _ _ _ _ _ hi _ _ _ => by simp [DlfSummary.numberRawActsTagged] at hi,
        fun _ h => by cases h⟩
    · have hlg' : (evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ lg0 != some 1) = false :=
        Bool.eq_false_iff.mpr hlg
      have htr0I : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ tr0 = some 1 := by
        simpa [iterListEnv_nil] using htr0T
      have hbodyEq : DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] [.loop 0 lsite lp0 lg0 tr0 th body0] =
          DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [lp0] [(0, 0)] body0 := by
        simp [DlfSummary.evalItemsTagged, hlg', htr0I, List.range_succ]
      rw [hbodyEq]
      obtain ⟨hA, hND, hC⟩ := evalItemsTagged_body0_unwaited cuts L cid M₀ hLntid hntidSize ht hntidLe 0 body0 hchkGo hloops hbars
      obtain ⟨hNA, hNND⟩ := numberRawActsTagged_preserves_unwaited _ [] [] hA hND
        (fun _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => by cases h) (fun _ h => by cases h)
      exact ⟨hNA, hNND, hC⟩
  have harrShape : ∀ (tid : Nat) (xs : List (SyncActTag × SyncAct × ℤ)),
      arr[tid]? = some xs →
      (tid < S.sync.ntid ∧ (∀ x ∈ xs, NumActInv lp0 p₁ cutK tid 0 x) ∧ PlacesNonDec lp0 xs) ∨
      (S.sync.ntid ≤ tid ∧ CopyThreadInv lp0 p₁ cutK xs) := by
    intro tid xs hget
    let perTid := (List.range S.sync.ntid).map fun t =>
      match S.sync.groups.find? (fun g => g.threads.contains t) with
      | none => (([], []), [])
      | some g =>
        let (raw, copies) := DlfSummary.evalItemsTagged t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
        (DlfSummary.numberRawActsTagged raw, copies)
    have hdef : arr = (perTid.map (·.1.1) ++ perTid.flatMap (·.2)).toArray := by
      simp only [arr, DlfSummary.allEvaluatedThreadsTagged, hdyn, hnoExt, hnoEw, Bool.false_eq_true, ↓reduceIte, perTid]; rfl
    have hgetL : (perTid.map (·.1.1) ++ perTid.flatMap (·.2))[tid]? = some xs := by
      rw [hdef] at hget; simpa using hget
    have hlen1 : (perTid.map (·.1.1)).length = S.sync.ntid := by simp [perTid]
    by_cases hlt : tid < S.sync.ntid
    · left
      rw [List.getElem?_append_left (by omega)] at hgetL
      simp only [perTid, List.getElem?_map, List.getElem?_range hlt, Option.map_some, hgrps, List.find?,
        hgrpTh, List.contains_eq_mem, List.mem_range, hlt, decide_true, Option.some.injEq] at hgetL
      subst hgetL
      obtain ⟨hNA, hNND, _⟩ := hperTid tid hlt
      exact ⟨hlt, hNA, hNND⟩
    · right
      have hge : S.sync.ntid ≤ tid := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right (by omega)] at hgetL
      have hmem := List.mem_of_getElem? hgetL
      simp only [perTid, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
      obtain ⟨_, ⟨t, htLt, rfl⟩, hcpMem⟩ := hmem
      simp only [hgrps, List.find?, hgrpTh, List.contains_eq_mem, List.mem_range, htLt, decide_true] at hcpMem
      exact ⟨hge, (hperTid t htLt).2.2 xs hcpMem⟩
  have hactLink : ∀ (e : SyncEv (S.sync.numSyncThreads L cid M₀ cuts)) (act : SyncAct),
      M.act e.1 e.2 = some act →
      ∃ xs tag n, arr[e.1.1]? = some xs ∧ xs[e.2]? = some (tag, act, n) ∧
        S.sync.eventTag? L cid M₀ cuts e = some tag := by
    intro e act hact
    have hstrip := DlfSummary.allEvaluatedThreadsTagged_strip S.sync L cid M₀ cuts
    have hsz : arr.size = S.sync.numSyncThreads L cid M₀ cuts := by
      unfold DlfSummary.numSyncThreads; rw [← hstrip, Array.size_map]
    have htLt : e.1.1 < arr.size := by rw [hsz]; exact e.1.2
    have hget : arr[e.1.1]? = some arr[e.1.1] := Array.getElem?_eq_getElem htLt
    have hgetU : (S.sync.allEvaluatedThreads L cid M₀ cuts)[e.1.1]'e.1.2 = arr[e.1.1].map (·.2) := by
      have h1 : (S.sync.allEvaluatedThreads L cid M₀ cuts)[e.1.1]? = some (arr[e.1.1].map (·.2)) := by
        rw [← hstrip, Array.getElem?_map, hget]; rfl
      have h2 : (S.sync.allEvaluatedThreads L cid M₀ cuts)[e.1.1]? =
          some ((S.sync.allEvaluatedThreads L cid M₀ cuts)[e.1.1]'e.1.2) :=
        Array.getElem?_eq_getElem e.1.2
      rw [h1] at h2; exact Option.some.inj h2.symm
    unfold M DlfSummary.syncModel SyncModel.act at hact
    dsimp only at hact
    rw [hgetU, List.getElem?_map, List.getElem?_map] at hact
    cases hx : arr[e.1.1][e.2]? with
    | none => rw [hx] at hact; cases hact
    | some trip =>
      rcases trip with ⟨tag, act', n⟩
      rw [hx] at hact; simp only [Option.map_some, Option.some.injEq] at hact; subst hact
      refine ⟨arr[e.1.1], tag, n, hget, hx, ?_⟩
      unfold DlfSummary.eventTag?
      change (arr[e.1.1]?.bind (·[e.2]?)).map (·.1) = some tag
      rw [hget, Option.bind_some, hx]; rfl
  have htagLink : ∀ (e : SyncEv (S.sync.numSyncThreads L cid M₀ cuts)) (tag : SyncActTag),
      S.sync.eventTag? L cid M₀ cuts e = some tag →
      ∃ xs act n, arr[e.1.1]? = some xs ∧ xs[e.2]? = some (tag, act, n) := by
    intro e tag ht
    unfold DlfSummary.eventTag? at ht
    change (arr[e.1.1]?.bind (·[e.2]?)).map (·.1) = some tag at ht
    cases h1 : arr[e.1.1]? with
    | none => rw [h1] at ht; cases ht
    | some xs =>
      rw [h1] at ht; simp only [Option.bind_some] at ht
      cases h2 : xs[e.2]? with
      | none => rw [h2] at ht; cases ht
      | some trip =>
        rcases trip with ⟨tag', act, n⟩
        rw [h2] at ht; simp only [Option.map_some, Option.some.injEq] at ht; subst ht
        exact ⟨xs, act, n, rfl, h2⟩
  rcases hhb with h12 | h21
  · -- Direction 1: `¬ SyncBefore a₁ t₁ [(0,0)] a₂ t₂ [(0,0)]`
    rcases h12 with ⟨he1F, _⟩ | ⟨c, w, hdoneC, ⟨tagW, htw, _, hctaW, _⟩, hbef, _⟩
    · rw [he1] at he1F; cases he1F
    · have hcopyTag : ∃ tagC, S.sync.eventTag? L cid M₀ cuts c = some tagC ∧
          tagC.isCopy = true ∧ tagC.path = [lp0, p₁] := by
        rcases hdoneC with ⟨tagC, htc, _, hcopyC⟩ | ⟨_, _, hnoCp, _⟩ | ⟨_, ⟨tagC, htc, _, hc1, hc2, _⟩ | ⟨hnoCp, _⟩⟩
        · rw [he1] at hcopyC; simp only [↓reduceIte] at hcopyC
          rcases hcopyC with h1 | ⟨_, hnoCp, _⟩
          · rw [hsp1] at h1; exact ⟨tagC, htc, h1.1, h1.2.1⟩
          · rw [hcp1] at hnoCp; cases hnoCp
        · rw [hcp1] at hnoCp; cases hnoCp
        · rcases hc2 with hc2 | ⟨_, hnoCp, _⟩
          · rw [hsp1] at hc2; exact ⟨tagC, htc, hc1, hc2⟩
          · rw [hcp1] at hnoCp; cases hnoCp
        · rw [hcp1] at hnoCp; cases hnoCp
      obtain ⟨tagC, htc, hcopyC1, hcopyC2⟩ := hcopyTag
      let Q₁ : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) → Bool := fun e =>
        match S.sync.eventTag? L cid M₀ cuts e with
        | some tag => tag.isCopy && (tag.path == [lp0, p₁])
        | none => false
      have hQ1c : Q₁ c = true := by simp [Q₁, htc, hcopyC1, hcopyC2]
      have hQ1w : Q₁ w = false := by simp [Q₁, htw, hctaW]
      have hclosed1 : ∀ x y, M.Edge P x y → Q₁ x = true → Q₁ y = true := by
        intro x y hedge hqx
        cases htx : S.sync.eventTag? L cid M₀ cuts x with
        | none => simp [Q₁, htx] at hqx
        | some tagX =>
          simp only [Q₁, htx, Bool.and_eq_true, beq_iff_eq] at hqx
          obtain ⟨hcopyX, hpathX⟩ := hqx
          obtain ⟨xsX, actX, nX, hgetX, hiX⟩ := htagLink x tagX htx
          rcases harrShape x.1.1 xsX hgetX with ⟨_, hNAx, _⟩ | ⟨_, t0, q0, sl0, hcpEq, _, hgeSL⟩
          · have hfc := (hNAx _ (List.mem_of_getElem? hiX)).2.1
            rw [hcopyX] at hfc; cases hfc
          · cases hedge with
            | @prog th ix hltY =>
              have hlenY : ix + 1 < xsX.length := by
                have hstrip := DlfSummary.allEvaluatedThreadsTagged_strip S.sync L cid M₀ cuts
                have h1 : (S.sync.allEvaluatedThreads L cid M₀ cuts)[th.1]? = some (xsX.map (·.2)) := by
                  rw [← hstrip, Array.getElem?_map, hgetX]; rfl
                have h2 : (S.sync.allEvaluatedThreads L cid M₀ cuts)[th.1]? =
                    some ((S.sync.allEvaluatedThreads L cid M₀ cuts)[th.1]'th.2) :=
                  Array.getElem?_eq_getElem th.2
                rw [h1] at h2
                have h3 : (S.sync.allEvaluatedThreads L cid M₀ cuts)[th.1]'th.2 = xsX.map (·.2) := Option.some.inj h2.symm
                have hlenM : (M.prog th).length = xsX.length := by simp [M, DlfSummary.syncModel, h3]
                omega
              rw [hcpEq] at hiX hlenY
              simp only [List.length_cons, List.length_nil] at hlenY
              have hx0 : ix = 0 := by omega
              subst hx0
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hiX
              obtain ⟨rfl, _, _⟩ := hiX
              have hty : S.sync.eventTag? L cid M₀ cuts (th, 1) = some { issuerTid := t0, path := [lp0, q0], iters := [(0, 0)], isCopy := true } := by
                unfold DlfSummary.eventTag?
                change (arr[th.1]?.bind (·[1]?)).map (·.1) = _
                rw [hgetX, Option.bind_some, hcpEq]; rfl
              simp only [List.cons.injEq, and_true, true_and] at hpathX
              simp [Q₁, hty, hpathX]
            | @phase _ _ o hcx hwy _ =>
              unfold SyncModel.contribObj? SyncModel.actAt at hcx
              cases hax : M.act x.1 x.2 with
              | none => rw [hax] at hcx; cases hcx
              | some actX' =>
                rw [hax] at hcx
                obtain ⟨xsX', tagX', nX', hgetX', hiX', _⟩ := hactLink x actX' hax
                have hxsE : xsX' = xsX := Option.some.inj (hgetX'.symm.trans hgetX); subst hxsE
                rw [hiX] at hiX'; simp only [Option.some.injEq, Prod.mk.injEq] at hiX'
                obtain ⟨_, rfl, _⟩ := hiX'
                rw [hcpEq] at hiX
                have hq0Eq : q0 = p₁ := by
                  have hm := List.mem_of_getElem? hiX
                  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
                  rcases hm with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                  · rw [h1] at hpathX; cases hpathX; rfl
                  · rw [h1] at hpathX; cases hpathX; rfl
                have hge0 : cutK * 1024 ≤ sl0 := hgeSL (by omega)
                have hoEq : o = copyObjId (2 * sl0 + 1) := by
                  have hm := List.mem_of_getElem? hiX
                  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
                  rcases hm with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
                  · cases hcx
                  · simp at hcx; exact hcx.symm
                unfold SyncModel.waitObj? SyncModel.actAt at hwy
                cases hay : M.act y.1 y.2 with
                | none => rw [hay] at hwy; cases hwy
                | some actY =>
                  rw [hay] at hwy
                  obtain ⟨xsY, tagY, nY, hgetY, hiY, _⟩ := hactLink y actY hay
                  rcases harrShape y.1.1 xsY hgetY with ⟨_, hNAy, _⟩ | ⟨_, _, _, slY, hcpY, _, _⟩
                  · obtain ⟨_, _, _, qY, _, _, hactY⟩ := hNAy _ (List.mem_of_getElem? hiY)
                    cases actY with
                    | contrib _ _ => cases hwy
                    | waitRound oY =>
                      simp only [Option.some.injEq] at hwy; subst hwy
                      rcases hactY with ⟨rfl, _⟩
                      simp [barObjId, copyObjId] at hoEq
                    | waitParity oY pY =>
                      simp only [Option.some.injEq] at hwy; subst hwy
                      cases pY with
                      | succ _ => exact False.elim hactY
                      | zero =>
                        obtain ⟨grY, rfl, _, hgrLt⟩ := hactY
                        simp [copyObjId] at hoEq; omega
                  · rw [hcpY] at hiY
                    have hmY := List.mem_of_getElem? hiY
                    simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hmY
                    rcases hmY with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
                    · simp only [Option.some.injEq] at hwy
                      rw [hoEq] at hwy; simp [copyObjId] at hwy; omega
                    · cases hwy
      exact not_before_of_closed hncw Q₁ hclosed1 hQ1c hQ1w hbef.to_before
  · -- Direction 2: `¬ SyncBefore a₂ t₂ [(0,0)] a₁ t₁ [(0,0)]`
    rcases h21 with ⟨_, _, _, hpo, _⟩ | ⟨c, w, ⟨tagC, htc, _, hctaC⟩ | ⟨he2T, _⟩ | ⟨he2T, _⟩, ⟨tagW, htw, _, hctaW, hltW⟩, hbef, _⟩
    · rw [hsp1, hsp2] at hpo
      unfold ProgramOrderLt at hpo
      rcases hpo with h1 | ⟨h1, _⟩
      · have := programPosLt_pair0_iff.mp h1; omega
      · have := programPosEq_pair0_iff.mp h1; omega
    swap
    · rw [he2] at he2T; cases he2T
    swap
    · rw [he2] at he2T; cases he2T
    · rw [he2, hsp2] at hctaC; simp only [Bool.false_eq_true, ↓reduceIte] at hctaC
      rw [hsp1] at hltW
      have htagQ : ∀ (e : SyncEv (S.sync.numSyncThreads L cid M₀ cuts)) (tag : SyncActTag),
          S.sync.eventTag? L cid M₀ cuts e = some tag →
          tag.iters = [(0, 0)] ∧ ∃ q, tag.path = [lp0, q] := by
        intro e tag ht
        obtain ⟨xs, act, n, hget, hi⟩ := htagLink e tag ht
        rcases harrShape e.1.1 xs hget with ⟨_, hNA, _⟩ | ⟨_, t0, q0, sl0, hcpEq, _, _⟩
        · obtain ⟨_, _, hit, q, hq, _, _⟩ := hNA _ (List.mem_of_getElem? hi)
          exact ⟨hit, q, hq⟩
        · rw [hcpEq] at hi
          have hm := List.mem_of_getElem? hi
          simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hm
          rcases hm with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
          · rw [h1]; exact ⟨rfl, q0, rfl⟩
          · rw [h1]; exact ⟨rfl, q0, rfl⟩
      obtain ⟨hitC, qC, hqC⟩ := htagQ c tagC htc
      obtain ⟨hitW, qW, hqW⟩ := htagQ w tagW htw
      have hqCge : p₁ ≤ qC := by
        have hle := hctaC.2.2
        rw [hitC, hqC] at hle
        rcases hle with hlt | hEq
        · have := programPosLt_pair0_iff.mp hlt; omega
        · have := programPosEq_pair0_iff.mp hEq; omega
      have hqWlt : qW < p₁ := by
        rw [hitW, hqW] at hltW
        exact programPosLt_pair0_iff.mp hltW
      let Q₂ : SyncEv (S.sync.numSyncThreads L cid M₀ cuts) → Bool := fun e =>
        match S.sync.eventTag? L cid M₀ cuts e with
        | some tag => match tag.path with | [_, q] => decide (p₁ ≤ q) | _ => false
        | none => false
      have hQ2c : Q₂ c = true := by simp [Q₂, htc, hqC, hqCge]
      have hQ2w : Q₂ w = false := by simp [Q₂, htw, hqW]; omega
      have hclosed2 : ∀ x y, M.Edge P x y → Q₂ x = true → Q₂ y = true := by
        intro x y hedge hqx
        cases htx : S.sync.eventTag? L cid M₀ cuts x with
        | none => simp [Q₂, htx] at hqx
        | some tagX =>
          obtain ⟨_, qX, hqX⟩ := htagQ x tagX htx
          simp only [Q₂, htx, hqX, decide_eq_true_eq] at hqx
          cases hedge with
          | @prog th ix hltY =>
            obtain ⟨xsX, actX, nX, hgetX, hiX⟩ := htagLink (th, ix) tagX htx
            have hlenY : ix + 1 < xsX.length := by
              have hstrip := DlfSummary.allEvaluatedThreadsTagged_strip S.sync L cid M₀ cuts
              have h1 : (S.sync.allEvaluatedThreads L cid M₀ cuts)[th.1]? = some (xsX.map (·.2)) := by
                rw [← hstrip, Array.getElem?_map, hgetX]; rfl
              have h2 : (S.sync.allEvaluatedThreads L cid M₀ cuts)[th.1]? =
                  some ((S.sync.allEvaluatedThreads L cid M₀ cuts)[th.1]'th.2) :=
                Array.getElem?_eq_getElem th.2
              rw [h1] at h2
              have h3 : (S.sync.allEvaluatedThreads L cid M₀ cuts)[th.1]'th.2 = xsX.map (·.2) := Option.some.inj h2.symm
              have hlenM : (M.prog th).length = xsX.length := by simp [M, DlfSummary.syncModel, h3]
              omega
            obtain ⟨⟨tagY, actY, nY⟩, hiY⟩ : ∃ trip, xsX[ix + 1]? = some trip :=
              ⟨xsX[ix + 1]'hlenY, List.getElem?_eq_getElem hlenY⟩
            have hty : S.sync.eventTag? L cid M₀ cuts (th, ix + 1) = some tagY := by
              unfold DlfSummary.eventTag?
              change (arr[th.1]?.bind (·[ix + 1]?)).map (·.1) = some tagY
              rw [hgetX, Option.bind_some, hiY]; rfl
            obtain ⟨_, qY, hqY⟩ := htagQ (th, ix + 1) tagY hty
            rcases harrShape th.1 xsX hgetX with ⟨_, _, hND⟩ | ⟨_, _, q0, _, hcpEq, _, _⟩
            · have hleQ := hND ix (ix + 1) tagX tagY actX actY nX nY qX qY (Nat.le_succ _) hiX hiY hqX hqY
              simp only [Q₂, hty, hqY, decide_eq_true_eq]; omega
            · rw [hcpEq] at hiX hiY
              have hmX := List.mem_of_getElem? hiX
              have hmY := List.mem_of_getElem? hiY
              simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hmX hmY
              have h1 : qX = q0 := by rcases hmX with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> (rw [h] at hqX; cases hqX; rfl)
              have h2 : qY = q0 := by rcases hmY with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> (rw [h] at hqY; cases hqY; rfl)
              simp only [Q₂, hty, hqY, decide_eq_true_eq]; omega
          | @phase _ _ o hcx hwy _ =>
            unfold SyncModel.waitObj? SyncModel.actAt at hwy
            cases hay : M.act y.1 y.2 with
            | none => rw [hay] at hwy; cases hwy
            | some actY =>
              rw [hay] at hwy
              obtain ⟨xsY, tagY, nY, hgetY, hiY, hty⟩ := hactLink y actY hay
              rcases harrShape y.1.1 xsY hgetY with ⟨_, hNAy, _⟩ | ⟨_, _, qY, slY, hcpY, hltSLy, _⟩
              · obtain ⟨_, _, _, qY, hqY, _, hactY⟩ := hNAy _ (List.mem_of_getElem? hiY)
                dsimp only at hqY
                cases actY with
                | contrib _ _ => cases hwy
                | waitRound oY =>
                  simp only [Q₂, hty, hqY, decide_eq_true_eq]; exact hactY.2
                | waitParity oY pY =>
                  cases pY with
                  | succ _ => exact False.elim hactY
                  | zero =>
                    obtain ⟨_, _, hgeY, _⟩ := hactY
                    simp only [Q₂, hty, hqY, decide_eq_true_eq]; exact hgeY
              · rw [hcpY] at hiY
                have hmY := List.mem_of_getElem? hiY
                simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hmY
                rcases hmY with ⟨htagYeq, rfl, _⟩ | ⟨_, rfl, _⟩
                · simp only [Option.some.injEq] at hwy; subst hwy
                  unfold SyncModel.contribObj? SyncModel.actAt at hcx
                  cases hax : M.act x.1 x.2 with
                  | none => rw [hax] at hcx; cases hcx
                  | some actX =>
                    rw [hax] at hcx
                    obtain ⟨xsX, tagX', nX, hgetX, hiX, htx'⟩ := hactLink x actX hax
                    rw [htx] at htx'; injection htx' with hteq; subst hteq
                    rcases harrShape x.1.1 xsX hgetX with ⟨_, hNAx, _⟩ | ⟨_, _, _, slX, hcpX, _, _⟩
                    · obtain ⟨_, _, _, qX', hqX', _, hactX⟩ := hNAx _ (List.mem_of_getElem? hiX)
                      rw [hqX] at hqX'; cases hqX'
                      cases actX with
                      | waitRound _ | waitParity _ _ => cases hcx
                      | contrib oX amtX =>
                        simp only [Option.some.injEq] at hcx; subst hcx
                        cases amtX with
                        | zero => exact False.elim hactX
                        | succ amt' =>
                          cases amt' with
                          | succ _ => exact False.elim hactX
                          | zero =>
                            rcases hactX with ⟨heq0, _⟩ | ⟨slX, heqSL, _, hgeSLx⟩
                            · simp [barObjId, copyObjId] at heq0
                            · simp [copyObjId] at heqSL
                              have hgeY : cutK * 1024 ≤ slY := by have := hgeSLx hqx; omega
                              have hqYge : p₁ ≤ qY := by
                                by_contra hlt; push_neg at hlt
                                have := hltSLy hlt; omega
                              have hpathY : tagY.path = [lp0, qY] := by rw [htagYeq]
                              simp only [Q₂, hty, hpathY, decide_eq_true_eq]; exact hqYge
                    · rw [hcpX] at hiX
                      have hmX := List.mem_of_getElem? hiX
                      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hmX
                      rcases hmX with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
                      · cases hcx
                      · simp only [Option.some.injEq] at hcx
                        simp [copyObjId] at hcx; omega
                · cases hwy
      exact not_before_of_closed hncw Q₂ hclosed2 hQ2c hQ2w hbef.to_before

end NestedBarLoopDrfCore

end PtxSem.Symbolic.Reconstruct.DlfDrf
